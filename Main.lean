import GearCad

/-!
# gearcad — 簡易 2D 歯車 CAD

パラメータから歯形を作図（SVG / DXF）し、諸元を診断し、
`GearMesh2D` の定理で検証する Lean ファイルを生成する。
-/

open GearCad

private def pow10' : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10' n

/-- 小数文字列を Float に変換する。 -/
def parseFloat? (s : String) : Option Float :=
  let neg := s.startsWith "-"
  let body : String := if neg then (s.drop 1).toString else s
  match body.splitOn "." with
  | [i] => do
      let n ← if i.isEmpty then some 0 else i.toNat?
      some (if neg then -(n.toFloat) else n.toFloat)
  | [i, f] => do
      let n ← if i.isEmpty then some 0 else i.toNat?
      let m ← if f.isEmpty then some 0 else f.toNat?
      let v := n.toFloat + m.toFloat / pow10' f.length
      some (if neg then -v else v)
  | _ => none

/-- `--key value` の並びを読む。 -/
def parseOpts : List String → List (String × String)
  | [] => []
  | k :: v :: rest =>
    if k.startsWith "--" then ((k.drop 2).toString, v) :: parseOpts rest else parseOpts (v :: rest)
  | [_] => []

def getStr (opts : List (String × String)) (key : String) (dflt : String) : String :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => kv.2
  | none => dflt

def getFloat (opts : List (String × String)) (key : String) (dflt : Float) : Float :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => (parseFloat? kv.2).getD dflt
  | none => dflt

def getNat (opts : List (String × String)) (key : String) (dflt : Nat) : Nat :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => kv.2.toNat!.max 1
  | none => dflt

def usage : String :=
"gearcad — 簡易 2D 歯車 CAD（GearMesh2D の Float 版モデル）

  gearcad profile --m 2 --z 20 --alpha 20 [--x 0] [--root trochoid|radial]
                  [--format svg|dxf] [--out FILE]
  gearcad pair    --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--theta 0]
                  [--a CENTER] [--root trochoid|radial] [--format svg|dxf] [--out FILE]
  gearcad check   --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--a CENTER]
                  [--format json]   -- UI 向けの JSON（諸元・証明義務・修正案）
  gearcad verify  --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--out FILE.lean]

  profile/pair : 歯形を SVG または DXF で出力（--out なしなら標準出力）
  check        : 諸元・かみあい率・切下げ・歯先の尖りなどを数値で診断
  verify       : そのパラメータが本当にかみ合うかを GearMesh2D の定理で
                 検証する Lean ファイルを生成する（コンパイルが通れば証明）"

def mkSpec (opts : List (String × String)) (zKey xKey : String) (zDflt : Nat) : GearSpec :=
  { module := getFloat opts "m" 2.0
    teeth := getNat opts zKey zDflt
    pressureAngleDeg := getFloat opts "alpha" 20.0
    profileShift := getFloat opts xKey 0.0 }

def rootStyle (opts : List (String × String)) : RootStyle :=
  if getStr opts "root" "trochoid" == "radial" then .radial else .trochoid

def emit (opts : List (String × String)) (content : String) : IO Unit := do
  match opts.find? (fun kv => kv.1 == "out") with
  | some kv => IO.FS.writeFile kv.2 content; IO.println s!"wrote {kv.2}"
  | none => IO.println content

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println usage; return 1
  | cmd :: rest =>
    let opts := parseOpts rest
    let fmtKind := getStr opts "format" "svg"
    match cmd with
    | "profile" =>
      let g := mkSpec opts "z" "x" 20
      let style := rootStyle opts
      emit opts (if fmtKind == "dxf" then dxfGear g style else svgGear g style)
      return 0
    | "pair" =>
      let g1 := mkSpec opts "z1" "x1" 20
      let g2 := mkSpec opts "z2" "x2" 40
      let a := opts.find? (fun kv => kv.1 == "a") |>.bind (fun kv => parseFloat? kv.2)
      let p : PairSpec :=
        { gear1 := g1, gear2 := g2, centerDistance := a, theta := getFloat opts "theta" 0.0 }
      let style := rootStyle opts
      emit opts (if fmtKind == "dxf" then dxfPair p style else svgPair p style)
      return 0
    | "check" =>
      let g1 := mkSpec opts "z1" "x1" 20
      let g2 := mkSpec opts "z2" "x2" 40
      let a := opts.find? (fun kv => kv.1 == "a") |>.bind (fun kv => parseFloat? kv.2)
      let p : PairSpec := { gear1 := g1, gear2 := g2, centerDistance := a }
      if (opts.find? (fun kv => kv.1 == "json")).isSome || fmtKind == "json" then
        let v : VerifySpec :=
          { module := g1.module, z1 := g1.teeth, z2 := g2.teeth
            degrees := g1.pressureAngleDeg, x1 := g1.profileShift, x2 := g2.profileShift }
        emit opts (reportJson v).pretty
      else
        IO.println (pairReport p)
      return 0
    | "verify" =>
      let v : VerifySpec :=
        { module := getFloat opts "m" 2.0
          z1 := getNat opts "z1" 20
          z2 := getNat opts "z2" 40
          degrees := getFloat opts "alpha" 20.0
          x1 := getFloat opts "x1" 0.0
          x2 := getFloat opts "x2" 0.0 }
      emit opts (verifyFile v)
      return 0
    | _ => IO.println usage; return 1
