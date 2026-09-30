import GearCad
import Lean

/-!
# 歯車 DSL — 宣言

`gear pinion (m = 2, z = 20, α = 20)` のように歯車を宣言する。宣言した歯車は
環境拡張に記録され、`#mesh` / `#draw` / `#gearinfo` から名前で参照できる。

`process (L_radial = 0.1, …)` は設計とは別の**工程の誤差**を宣言する。
`process (grade = 7, …)` と書けば歯形公差と累積ピッチ誤差を JIS B 1702-1 の
式から引く。
こちらはファイルにひとつだけ持ち、後に書いたものが前を上書きする。

OpenSCAD のように「パラメータを書く → 形と検証結果が出る」流れを、Lean の
ファイルそのものの上で行うための最小の構文。
-/

open Lean Elab Command

namespace GearDsl

/-- 宣言された歯車の表（名前 → 設計パラメータ）。 -/
initialize gearExt :
    SimplePersistentEnvExtension (Name × GearCad.GearSpec) (NameMap GearCad.GearSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.1 e.2
    addImportedFn := fun ass =>
      ass.foldl (fun m as => as.foldl (fun m e => m.insert e.1 e.2) m) ∅
  }

def addGear (n : Name) (s : GearCad.GearSpec) : CommandElabM Unit :=
  modifyEnv fun env => gearExt.addEntry env (n, s)

/-- 宣言された工程の誤差（ファイルにひとつ。後勝ち）。 -/
initialize processExt :
    SimplePersistentEnvExtension GearCad.ProcessSpec (Option GearCad.ProcessSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ e => some e
    addImportedFn := fun ass =>
      ass.foldl (fun m as => as.foldl (fun _ e => some e) m) none
  }

def setProcess (p : GearCad.ProcessSpec) : CommandElabM Unit :=
  modifyEnv fun env => processExt.addEntry env p

def getProcess : CommandElabM GearCad.ProcessSpec :=
  return (processExt.getState (← getEnv)).getD {}

def findGear? (n : Name) : CommandElabM (Option GearCad.GearSpec) :=
  return (gearExt.getState (← getEnv)).find? n

def getGear (stx : TSyntax `ident) : CommandElabM GearCad.GearSpec := do
  let n := stx.getId
  match ← findGear? n with
  | some s => return s
  | none => throwErrorAt stx "歯車 `{n}` は宣言されていません（`gear {n} (m = …, z = …, α = …)`）"

/-! ## 構文 -/

/-- 符号つきの数値リテラル。 -/
syntax gearNum := ("-")? (num <|> scientific)

/-- `名前 = 値` の組。 -/
syntax gearField := ident " = " gearNum

/-- 歯車の宣言。 -/
syntax (name := gearDecl) "gear " ident "(" gearField,* ")" : command

/-- 数値リテラルを `Float` に読む。 -/
def floatOfNum (stx : Syntax) : Option Float :=
  let neg := !stx[0].isNone
  let lit := stx[1]
  let v :=
    if let some n := lit.isNatLit? then some n.toFloat
    else if let some (m, s, e) := lit.isScientificLit? then some (Float.ofScientific m s e)
    else none
  v.map fun x => if neg then -x else x

@[command_elab gearDecl]
def elabGearDecl : CommandElab := fun stx => do
  let name := stx[1].getId
  let fields := stx[3].getSepArgs
  let mut spec : GearCad.GearSpec := {}
  let mut seenZ := false
  for f in fields do
    let key := f[0].getId.toString
    let some v := floatOfNum f[2]
      | throwErrorAt f[2] "数値リテラルを書いてください"
    match key with
    | "m" | "module" => spec := { spec with module := v }
    | "z" | "teeth" =>
      spec := { spec with teeth := v.toUInt32.toNat }
      seenZ := true
    | "α" | "alpha" => spec := { spec with pressureAngleDeg := v }
    | "x" | "shift" => spec := { spec with profileShift := v }
    | "Δy" | "dy" => spec := { spec with addendumShortening := v }
    | "Δs" | "ds" => spec := { spec with toothThinning := v }
    | k => throwErrorAt f[0] "知らない項目 `{k}`（m, z, α, x, Δy, Δs のいずれか）"
  unless seenZ do throwErrorAt stx "歯数 `z` は必須です"
  if spec.module ≤ 0.0 then throwErrorAt stx "モジュール m は正の数にしてください"
  if spec.teeth == 0 then throwErrorAt stx "歯数 z は 1 以上にしてください"
  if spec.pressureAngleDeg ≤ 0.0 || spec.pressureAngleDeg ≥ 90.0 then
    throwErrorAt stx "圧力角 α は 0°〜90° の範囲にしてください"
  addGear name spec

/-! ## 工程の誤差 -/

/-- 工程の誤差を宣言する。 -/
syntax (name := processDecl) "process " "(" gearField,* ")" : command

@[command_elab processDecl]
def elabProcessDecl : CommandElab := fun stx => do
  let fields := stx[2].getSepArgs
  let mut p : GearCad.ProcessSpec := {}
  for f in fields do
    let key := f[0].getId.toString
    let some v := floatOfNum f[2]
      | throwErrorAt f[2] "数値リテラルを書いてください"
    match key with
    | "L_radial" | "Lr" => p := { p with lRadial := v }
    | "L_profile" | "Lp" => p := { p with lProfile1 := v, lProfile2 := v }
    | "L_profile1" | "Lp1" => p := { p with lProfile1 := v }
    | "L_profile2" | "Lp2" => p := { p with lProfile2 := v }
    | "Δa" | "da" => p := { p with deltaAMin := v }
    | "f_p" | "fp" | "F_p" | "Fp" => p := { p with fp1 := v, fp2 := v }
    | "f_p1" | "fp1" | "F_p1" | "Fp1" => p := { p with fp1 := v }
    | "f_p2" | "fp2" | "F_p2" | "Fp2" => p := { p with fp2 := v }
    | "grade" | "JIS" => p := { p with jisGrade := v.toUInt32.toNat }
    | "Δa_max" | "daMax" => p := { p with deltaAMax := v }
    | "j_min" | "jmin" => p := { p with backlashMin := v }
    | "j_max" | "jmax" => p := { p with backlashMax := v }
    | "backlash" => p := { p with backlashTable := v.toUInt32.toNat }
    | "F_r" | "Fr" | "振れ" =>
        p := { p with eccentricity1 := v / 2.0, eccentricity2 := v / 2.0,
                      eccentricityFromGrade := false }
    | "F_r1" | "Fr1" => p := { p with eccentricity1 := v / 2.0, eccentricityFromGrade := false }
    | "F_r2" | "Fr2" => p := { p with eccentricity2 := v / 2.0, eccentricityFromGrade := false }
    | "e" | "偏心" =>
        p := { p with eccentricity1 := v, eccentricity2 := v, eccentricityFromGrade := false }
    | "e1" => p := { p with eccentricity1 := v, eccentricityFromGrade := false }
    | "e2" => p := { p with eccentricity2 := v, eccentricityFromGrade := false }
    | "thickness_controlled" | "歯厚補正" =>
        p := { p with thicknessControlled := v != 0.0 }
    | k => throwErrorAt f[0]
        "知らない項目 `{k}`（L_radial, L_profile, Δa, Δa_max, f_p, grade, \
j_min, j_max, backlash, F_r, e, thickness_controlled のいずれか）"
  if p.lRadial < 0.0 || p.lProfile1 < 0.0 || p.lProfile2 < 0.0 then
    throwErrorAt stx "公差 L は 0 以上にしてください"
  if p.fp1 < 0.0 || p.fp2 < 0.0 then
    throwErrorAt stx "単一ピッチ誤差 f_p は 0 以上にしてください"
  if p.jisGrade != 0 && (p.jisGrade < 1 || p.jisGrade > 11) then
    throwErrorAt stx "JIS の精度等級は 1〜11 級にしてください"
  if p.backlashMin < 0.0 || p.backlashMax < 0.0 then
    throwErrorAt stx "バックラッシュの範囲は 0 以上にしてください"
  if p.backlashMax != 0.0 && p.backlashMax < p.backlashMin then
    throwErrorAt stx "j_max は j_min 以上にしてください"
  if p.backlashTable != 0 && p.backlashTable != 1703 then
    throwErrorAt stx "backlash に書けるのは 1703（旧 JIS B 1703 の表）だけです"
  setProcess p

/-- 歯車の諸元を表示する。 -/
syntax (name := gearInfoCmd) "#gearinfo " ident : command

@[command_elab gearInfoCmd]
def elabGearInfoCmd : CommandElab := fun stx => do
  let g ← getGear ⟨stx[1]⟩
  logInfo (GearCad.gearReport g)

end GearDsl
