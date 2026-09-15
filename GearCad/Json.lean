import GearCad.Verify
import Lean.Data.Json

/-!
# JSON 出力（UI との契約）

`#mesh` / `gearcad check` が出している情報を、UI 非依存の JSON にする。
VS Code の infoview でも、将来の独自 UI でも、同じこの形を読めばよい。

* `params` — 設計パラメータ
* `metrics` — 諸元と診断値（Float の計算）
* `tolerance` — 設計から決まる工程への要求（`L_radial` / `L_profile` / `Δa_min`）
* `goals` — 証明義務ごとの成否・数値・修正案・Lean ソース
* `summary` — 集計。`meshes` は **全項目が Lean で証明済み** のときだけ真。
  Float の判定しかない項目（`numeric`）が 1 件でもあれば偽になる
-/

namespace GearCad

open Lean

/-- 仮数の末尾 0 を落とす（`2.000000000` → `2`）。 -/
private def normNum : Int → Nat → Int × Nat
  | m, 0 => (m, 0)
  | m, e + 1 => if m % 10 == 0 then normNum (m / 10) e else (m, e + 1)

/-- `Float` を JSON の数値にする（小数 9 桁）。

`Lean.JsonNumber.fromFloat?` は `Float.toString`（小数 6 桁）を経由するので、
ここでは仮数を直接作って桁を落とさないようにする。 -/
def jnum (x : Float) : Json :=
  if x.isNaN || x.isInf then .str (toString x)
  else
    let neg := x < 0.0
    let a := ((if neg then -x else x) * 1000000000.0).round
    if a ≥ 9.0e18 then
      match JsonNumber.fromFloat? x with
      | .inr n => .num n
      | .inl s => .str s
    else
      let n : Int := Int.ofNat a.toUInt64.toNat
      let (m, e) := normNum (if neg then -n else n) 9
      .num ⟨m, e⟩

instance : ToJson Goal where
  toJson g := json%
    { label: $(g.label), statement: $(g.statement), ok: $(g.ok),
      detail: $(g.detail), fix: $(g.fix),
      leanCheckable: $(!g.src.isEmpty), src: $(g.src) }

instance : ToJson GoalResult where
  toJson r := json%
    { mark: $(r.mark), goal: $(toJson r.goal),
      leanOk: $(match r.leanOk with | none => Json.null | some b => Json.bool b),
      error: $(match r.err with | none => Json.null | some e => Json.str e) }

instance : ToJson ToleranceLine where
  toJson t := json%
    { label: $(t.label), rel: $(t.rel), limit: $(jnum t.limit),
      value: $(jnum t.value), ok: $(t.ok), note: $(t.note) }

/-- 1 個の歯車の諸元。 -/
def gearJson (g : GearSpec) : Json := json%
  { module: $(jnum g.module), teeth: $(g.teeth), pressureAngleDeg: $(jnum g.pressureAngleDeg),
    profileShift: $(jnum g.profileShift),
    pitchRadius: $(jnum g.pitchRadius), baseRadius: $(jnum g.baseRadius),
    addendumRadius: $(jnum g.addendumRadius), dedendumRadius: $(jnum g.dedendumRadius),
    formRadius: $(jnum (formRadius g)), basePitch: $(jnum g.basePitch),
    involuteTMax: $(jnum g.involuteTMax), tipHalfAngle: $(jnum g.tipHalfAngle),
    pitchHalfAngle: $(jnum g.pitchHalfAngle),
    pitchToothThickness: $(jnum g.pitchToothThickness),
    addendumShortening: $(jnum g.addendumShortening),
    tipThickness: $(jnum (tipThickness g)),
    undercutTeethLimit: $(jnum g.undercutTeethLimit) }

/-- ペアの諸元。 -/
def pairJson (p : PairSpec) : Json := json%
  { centerDistance: $(jnum p.a), standardCenterDistance: $(jnum p.standardCenterDistance),
    radialGap1: $(jnum p.radialGap), radialGap2: $(jnum p.radialGap'),
    lMax: $(jnum p.lMax), lengthOfAction: $(jnum p.lengthOfAction),
    contactRatio: $(jnum p.contactRatio),
    workingPressureAngleDeg: $(jnum (p.workingPressureAngle * 180.0 / pi)),
    workingCenterDistance: $(jnum p.workingCenterDistance),
    addendumShorteningFactor: $(jnum p.addendumShorteningFactor),
    gear1: $(gearJson p.gear1), gear2: $(gearJson p.gear2) }

/-- パラメータ・諸元・証明義務をまとめた JSON。 -/
def reportJson (v : VerifySpec) : Json :=
  let pl := plan v
  let goals := pl.goals
  let okCount := (goals.filter (·.ok)).size
  let leanCount := (goals.filter (fun g => !g.src.isEmpty)).size
  json%
  { params:
      { module: $(jnum v.module), z1: $(v.z1), z2: $(v.z2),
        pressureAngleDeg: $(jnum v.degrees), x1: $(jnum v.x1), x2: $(jnum v.x2),
        thinning1: $(jnum v.thinning1), thinning2: $(jnum v.thinning2) },
    metrics: $(pairJson v.pair),
    tolerance: $(toJson v.toleranceLines),
    goals: $(toJson goals),
    summary:
      { total: $(goals.size), ok: $(okCount), failed: $(goals.size - okCount),
        leanCheckable: $(leanCount) } }

/-- Lean 側の確認結果込みの JSON。 -/
def reportJsonOf (v : VerifySpec) (rs : Array GoalResult) : Json :=
  let proved := (rs.filter (fun r => r.goal.ok && r.leanOk == some true)).size
  let numeric := (rs.filter (fun r => r.goal.ok && r.leanOk.isNone)).size
  let stuck := (rs.filter (fun r => r.goal.ok && r.leanOk == some false)).size
  let failed := (rs.filter (fun r => !r.goal.ok)).size
  json%
  { params:
      { module: $(jnum v.module), z1: $(v.z1), z2: $(v.z2),
        pressureAngleDeg: $(jnum v.degrees), x1: $(jnum v.x1), x2: $(jnum v.x2),
        thinning1: $(jnum v.thinning1), thinning2: $(jnum v.thinning2) },
    metrics: $(pairJson v.pair),
    tolerance: $(toJson v.toleranceLines),
    goals: $(toJson rs),
    summary:
      { total: $(rs.size), proved: $(proved), numeric: $(numeric),
        stuck: $(stuck), failed: $(failed),
        meshes: $(failed == 0 && stuck == 0 && numeric == 0) } }

end GearCad
