import GearCad
import Lean

/-!
# 歯車 DSL — 宣言

`gear pinion (m = 2, z = 20, α = 20)` のように歯車を宣言する。宣言した歯車は
環境拡張に記録され、`#mesh` / `#draw` / `#gearinfo` から名前で参照できる。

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
    | k => throwErrorAt f[0] "知らない項目 `{k}`（m, z, α, x, Δy のいずれか）"
  unless seenZ do throwErrorAt stx "歯数 `z` は必須です"
  if spec.module ≤ 0.0 then throwErrorAt stx "モジュール m は正の数にしてください"
  if spec.teeth == 0 then throwErrorAt stx "歯数 z は 1 以上にしてください"
  if spec.pressureAngleDeg ≤ 0.0 || spec.pressureAngleDeg ≥ 90.0 then
    throwErrorAt stx "圧力角 α は 0°〜90° の範囲にしてください"
  addGear name spec

/-- 歯車の諸元を表示する。 -/
syntax (name := gearInfoCmd) "#gearinfo " ident : command

@[command_elab gearInfoCmd]
def elabGearInfoCmd : CommandElab := fun stx => do
  let g ← getGear ⟨stx[1]⟩
  logInfo (GearCad.gearReport g)

end GearDsl
