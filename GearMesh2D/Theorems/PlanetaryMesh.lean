import GearMesh2D.Meshing.Planetary
import GearMesh2D.Theorems.InternalGearMesh
import GearMesh2D.Theorems.RegionMesh

/-!
# 遊星歯車機構の具体例

サン `z = 20`、プラネット `z = 20`（4 個）、リング `z = 60`、モジュール 2、
圧力角 20° の遊星歯車機構。

* 同心条件: `60 = 20 + 2 × 20` ✓
* 共通中心距離: `a = 40` mm
* 隣接条件（4 個）: 歯頂円半径 `22 < 40 sin(π/4) ≈ 28.3` ✓
* 等配条件: `4 ∣ 20 + 60 = 80` ✓
* 減速比（リング固定）: `ω_s / ω_c = 1 + 60/20 = 4`
-/

namespace GearMesh2D

open GearProfile

namespace Example

/-- リングギヤ: `m = 2`, `z = 60`, `α = 20°`。 -/
noncomputable def gear60 : GearProfile := {
  module := 2
  teeth := 60
  pressureAngle := pressureAngle20
  addendumOffset := 0
  dedendumOffset := 0
  toothCurve := involuteCurve (60 * Real.cos pressureAngle20) 0 1 (by norm_num : (0 : ℝ) ≤ 1)
  module_pos := by norm_num
  teeth_pos := by norm_num
  pressureAngle_pos := pressureAngle20_pos
  pressureAngle_lt_pi_div_two := pressureAngle20_lt
  tooth_profile_valid := by norm_num
  addendum_valid := by norm_num
}

theorem gear60_addendumOffset : gear60.addendumOffset = 0 := rfl
theorem gear60_dedendumOffset : gear60.dedendumOffset = 0 := rfl

/-! ## 同心条件 -/

/-- **具体例: 同心条件 `z_r = z_s + 2 z_p` が成り立つ（`60 = 20 + 40`）。** -/
theorem concentricCondition_planetary :
    concentricCondition gear20 gear20 gear60 := by
  rw [concentricCondition_iff gear20 gear20 gear60 rfl]
  norm_num [gear20, gear60]

/-- 具体例: 共通の中心距離は `40` mm。 -/
theorem centerDistance_planetary :
    standardCenterDistance gear20 gear20 = 40 := standard_center_distance_gear20

/-! ## かみ合い -/

/-- **具体例: サンとプラネットは外歯どうしでかみ合う。** -/
theorem sun_planet_meshes :
    NoRadialInterference gear20 gear20 (standardCenterDistance gear20 gear20) :=
  nominal_noRadialInterference_gear20

/-- **具体例: プラネットとリングは内歯でかみ合う。** -/
theorem planet_ring_meshes :
    InternalMeshes gear20 gear60 (internalCenterDistance gear20 gear60) :=
  internalMeshes_standard gear20 gear60 rfl (by norm_num [gear20, gear60]) rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear60_addendumOffset gear60_dedendumOffset

/-! ## 等配条件と隣接条件 -/

/-- **具体例: プラネット 4 個の等配条件 `4 ∣ 80` が成り立つ。** -/
theorem equalSpacingCondition_planetary : equalSpacingCondition gear20 gear60 4 := by
  unfold equalSpacingCondition
  norm_num [gear20, gear60]

/-- **具体例: プラネット 4 個の隣接条件が成り立つ**（`22 < 40 sin(π/4) ≈ 28.3`）。 -/
theorem neighborCondition_planetary : neighborCondition gear20 40 4 := by
  have hsqrt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold neighborCondition
  rw [addendumRadius_gear20]
  norm_num [Real.sin_pi_div_four]
  linarith [hsqrt]

/-- **具体例: 隣り合うプラネットの歯頂円は交わらない。** -/
theorem planet_tipEnvelope_disjoint_planetary (k : ℕ) :
    Disjoint (tipEnvelope gear20 (planetCenter 40 4 (k + 1)))
      (tipEnvelope gear20 (planetCenter 40 4 k)) := by
  refine planet_tipEnvelope_disjoint gear20 40 4 k (by norm_num) (by norm_num) ?_
    neighborCondition_planetary
  norm_num [Real.sin_pi_div_four]
  positivity

/-! ## 伝達比 -/

/-- **具体例: リング固定なら減速比は 4**（`ω_s / ω_c = 1 + 60/20`）。 -/
theorem speedRatio_planetary (ωs ωc : ℝ) (h : willisRelation gear20 gear60 ωs 0 ωc)
    (hωc : ωc ≠ 0) : ωs / ωc = 4 := by
  rw [speedRatio_of_ring_fixed gear20 gear60 ωs ωc h hωc]
  norm_num [gear20, gear60]

end Example

end GearMesh2D
