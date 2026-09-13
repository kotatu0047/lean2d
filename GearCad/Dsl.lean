import GearCad.Json
import GearCad.Svg

/-!
# DSL のテキストパーサ（VS Code の外で使う）

`GearDsl` は同じ文法を **Lean の構文** として実装している（VS Code の Lean 拡張を
そのまま使うため）。こちらは同じ文法を **ただのテキスト** として読む実装で、
独自エディタ（`gearcad serve`）から使う。

```
gear pinion (m = 2, z = 20, α = 20, x = 0)
gear ring   (m = 2, z = 40, α = 20)

mesh pinion ring    -- かみ合いの検証
draw pinion ring    -- 図
info pinion         -- 諸元
```

* 1 文 1 行。`--` から行末まではコメント。
* `#mesh` / `#draw` / `#gearinfo` とも書ける（`GearDsl` と同じ綴り）。
* 行・列は 0 始まりで返す（エディタの診断表示に合わせる）。
-/

namespace GearCad

private def pow10'' : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10'' n

/-- 小数文字列を `Float` に読む（符号と小数点のみ）。 -/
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
      let v := n.toFloat + m.toFloat / pow10'' f.length
      some (if neg then -v else v)
  | _ => none

namespace Dsl

open Lean

/-- 1 件の診断。行・列は 0 始まり。 -/
structure Diag where
  line : Nat
  col : Nat
  severity : String
  message : String
  deriving Inhabited

instance : ToJson Diag where
  toJson d := json%
    { line: $(d.line), col: $(d.col), severity: $(d.severity), message: $(d.message) }

/-- 表示すべきもの。 -/
inductive View where
  /-- `mesh a b` — かみ合いの検証。 -/
  | mesh (line : Nat) (a b : String) (v : VerifySpec) (p : PairSpec)
  /-- `draw a` — 1 個の歯車。 -/
  | gear (line : Nat) (a : String) (g : GearSpec)
  /-- `draw a b` — かみ合う 2 歯車。 -/
  | pair (line : Nat) (a b : String) (p : PairSpec)
  /-- `info a` — 諸元。 -/
  | info (line : Nat) (a : String) (g : GearSpec)

/-- ソース 1 本の解析結果。 -/
structure Doc where
  gears : Array (String × GearSpec) := #[]
  views : Array View := #[]
  diags : Array Diag := #[]
  deriving Inhabited

instance : Inhabited View := ⟨.gear 0 "" {}⟩

/-! ## 字句 -/

private def stripComment (s : String) : String :=
  match s.splitOn "--" with
  | [] => s
  | h :: _ => h

private def tokens (s : String) : List String :=
  ((s.splitOn " ").flatMap (·.splitOn "\t")).flatMap (·.splitOn "\r")
    |>.filter (fun t => !t.isEmpty)

private def squash (s : String) : String := String.join (tokens s)

/-! ## `gear` 宣言 -/

private def applyField (spec : GearSpec) (k : String) (v : Float) :
    Except String (GearSpec × Bool) :=
  match k with
  | "m" | "module" => .ok ({ spec with module := v }, false)
  | "z" | "teeth" => .ok ({ spec with teeth := v.toUInt32.toNat }, true)
  | "α" | "alpha" => .ok ({ spec with pressureAngleDeg := v }, false)
  | "x" | "shift" => .ok ({ spec with profileShift := v }, false)
  | "Δy" | "dy" => .ok ({ spec with addendumShortening := v }, false)
  | k => .error s!"知らない項目 `{k}`（m, z, α, x, Δy のいずれか）"

private def parseGear (ln : Nat) (s : String) : Except Diag (String × GearSpec) := do
  let err (m : String) : Diag := ⟨ln, 0, "error", m⟩
  let [head, rest] := s.splitOn "("
    | throw (err "`gear 名前 (m = …, z = …, α = …)` の形で書いてください")
  let ["gear", name] := tokens head
    | throw (err "`gear` の次に歯車の名前をひとつ書いてください")
  let [body, tail] := rest.splitOn ")"
    | throw (err "括弧 `( … )` が閉じていません")
  unless (tokens tail).isEmpty do
    throw (err "`)` の後ろに余分な文字があります")
  let mut spec : GearSpec := {}
  let mut seenZ := false
  for f in body.splitOn "," do
    if (tokens f).isEmpty then continue
    let [k, vs] := f.splitOn "="
      | throw (err "項目は `名前 = 値` の形で書いてください")
    let key := squash k
    let some val := parseFloat? (squash vs)
      | throw (err s!"`{squash vs}` を数値として読めません")
    match applyField spec key val with
    | .error m => throw (err m)
    | .ok (spec', z) => spec := spec'; seenZ := seenZ || z
  unless seenZ do throw (err "歯数 `z` は必須です")
  if spec.module ≤ 0.0 then throw (err "モジュール `m` は正の数にしてください")
  if spec.teeth == 0 then throw (err "歯数 `z` は 1 以上にしてください")
  if spec.pressureAngleDeg ≤ 0.0 || spec.pressureAngleDeg ≥ 90.0 then
    throw (err "圧力角 `α` は 0°〜90° の範囲にしてください")
  return (name, spec)

/-! ## ソース全体 -/

private def findGear (doc : Doc) (n : String) : Option GearSpec :=
  (doc.gears.find? (fun kv => kv.1 == n)).map (·.2)

/-- DSL のソースを読む。宣言されていない歯車を参照したら診断にする。 -/
def parse (src : String) : Doc := Id.run do
  let mut doc : Doc := {}
  let mut ln := 0
  for raw in src.splitOn "\n" do
    let line := stripComment raw
    let err (m : String) : Diag := ⟨ln, 0, "error", m⟩
    let need (n : String) : Option GearSpec := findGear doc n
    match tokens line with
    | [] => pure ()
    | cmd :: args =>
      if cmd == "gear" then
        match parseGear ln line with
        | .error d => doc := { doc with diags := doc.diags.push d }
        | .ok (n, spec) =>
          if (findGear doc n).isSome then
            doc := { doc with diags := doc.diags.push (err s!"歯車 `{n}` は既に宣言されています") }
          else
            doc := { doc with gears := doc.gears.push (n, spec) }
      else if cmd == "mesh" || cmd == "#mesh" then
        match args with
        | [a, b] =>
          match need a, need b with
          | some g1, some g2 =>
            if g1.module != g2.module then
              let d := err s!"モジュールが違います（{fmt6 g1.module} と {fmt6 g2.module}）"
              doc := { doc with diags := doc.diags.push d }
            else if g1.pressureAngleDeg != g2.pressureAngleDeg then
              let d := err s!"圧力角が違います（{fmt6 g1.pressureAngleDeg}° と {fmt6 g2.pressureAngleDeg}°）"
              doc := { doc with diags := doc.diags.push d }
            else
              let v : VerifySpec :=
                { module := g1.module, z1 := g1.teeth, z2 := g2.teeth
                  degrees := g1.pressureAngleDeg, x1 := g1.profileShift, x2 := g2.profileShift }
              let w : View := .mesh ln a b v (PairSpec.shortened { gear1 := g1, gear2 := g2 })
              doc := { doc with views := doc.views.push w }
          | none, _ => doc := { doc with diags := doc.diags.push (err s!"歯車 `{a}` は宣言されていません") }
          | _, none => doc := { doc with diags := doc.diags.push (err s!"歯車 `{b}` は宣言されていません") }
        | _ => doc := { doc with diags := doc.diags.push (err "`mesh 歯車1 歯車2` と書いてください") }
      else if cmd == "draw" || cmd == "#draw" then
        match args with
        | [a] =>
          match need a with
          | some g => doc := { doc with views := doc.views.push (.gear ln a g) }
          | none => doc := { doc with diags := doc.diags.push (err s!"歯車 `{a}` は宣言されていません") }
        | [a, b] =>
          match need a, need b with
          | some g1, some g2 =>
            let w : View := .pair ln a b (PairSpec.shortened { gear1 := g1, gear2 := g2 })
            doc := { doc with views := doc.views.push w }
          | none, _ => doc := { doc with diags := doc.diags.push (err s!"歯車 `{a}` は宣言されていません") }
          | _, none => doc := { doc with diags := doc.diags.push (err s!"歯車 `{b}` は宣言されていません") }
        | _ => doc := { doc with diags := doc.diags.push (err "`draw 歯車 [歯車]` と書いてください") }
      else if cmd == "info" || cmd == "#gearinfo" then
        match args with
        | [a] =>
          match need a with
          | some g => doc := { doc with views := doc.views.push (.info ln a g) }
          | none => doc := { doc with diags := doc.diags.push (err s!"歯車 `{a}` は宣言されていません") }
        | _ => doc := { doc with diags := doc.diags.push (err "`info 歯車` と書いてください") }
      else
        let d := err s!"知らない文 `{cmd}`（gear / mesh / draw / info のいずれか）"
        doc := { doc with diags := doc.diags.push d }
    ln := ln + 1
  return doc

/-! ## JSON

`views` の各要素は `kind` で分岐する。`mesh` だけは Lean の検証結果
（`GoalResult`）を受け取るので、ここでは受け取った配列をそのまま入れる。 -/

/-- `mesh` 以外のビューを JSON にする。 -/
def viewJson (style : RootStyle) : View → Json
  | .mesh ln a b v p => json%
      { kind: "mesh", line: $(ln), gears: $(#[a, b]),
        svg: $(svgPair p style), report: $(reportJson v) }
  | .gear ln a g => json%
      { kind: "gear", line: $(ln), gears: $(#[a]),
        svg: $(svgGear g style), metrics: $(gearJson g), text: $(gearReport g) }
  | .pair ln a b p => json%
      { kind: "pair", line: $(ln), gears: $(#[a, b]),
        svg: $(svgPair p style), metrics: $(pairJson p), text: $(pairReport p) }
  | .info ln a g => json%
      { kind: "info", line: $(ln), gears: $(#[a]),
        metrics: $(gearJson g), text: $(gearReport g) }

/-- 検証結果つきの `mesh` ビュー。 -/
def meshViewJson (style : RootStyle) (ln : Nat) (a b : String) (v : VerifySpec) (p : PairSpec)
    (rs : Array GoalResult) : Json := json%
  { kind: "mesh", line: $(ln), gears: $(#[a, b]),
    svg: $(svgPair p style), report: $(reportJsonOf v rs) }

end Dsl

end GearCad
