import GearMesh2D.Meshing.NoRadialInterference
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# ノミナル形状の噛み合い定理
-/

namespace GearMesh2D

/-- ノミナル形状では標準中心距離で噛み合う。 -/
theorem nominal_noRadialInterference (g₁ g₂ : GearProfile) (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    NoRadialInterference g₁ g₂ (GearProfile.standardCenterDistance g₁ g₂) := by
  exact noRadialInterference_standard g₁ g₂ h.module_eq h.profileShift_sum
    h.addendumShortening₁ h.addendumShortening₂ h₁ h₂ h₃ h₄

namespace Example

/-- テストケース: `m = 2`, `z = 20`, `α = 20° = π/9`。 -/
noncomputable def pressureAngle20 : ℝ := Real.pi / 9

theorem pressureAngle20_pos : 0 < pressureAngle20 := by
  unfold pressureAngle20
  linarith [Real.pi_pos]

theorem pressureAngle20_lt : pressureAngle20 < Real.pi / 2 := by
  unfold pressureAngle20
  linarith [Real.pi_pos]

noncomputable def gear20 : GearProfile := {
  module := 2
  teeth := 20
  pressureAngle := pressureAngle20
  addendumOffset := 0
  dedendumOffset := 0
  toothCurve := involuteCurve (20 * Real.cos pressureAngle20) 0 1 (by norm_num : (0 : ℝ) ≤ 1)
  module_pos := by norm_num
  teeth_pos := by norm_num
  pressureAngle_pos := pressureAngle20_pos
  pressureAngle_lt_pi_div_two := pressureAngle20_lt
  tooth_profile_valid := by norm_num
  addendum_valid := by norm_num
}

theorem gear20_addendumOffset : gear20.addendumOffset = 0 := rfl
theorem gear20_dedendumOffset : gear20.dedendumOffset = 0 := rfl

/-- `cos(20°) = cos(π/9)` は `√3/2 = cos(π/6)` より大きい。 -/
theorem cos_pressureAngle20_gt_sqrt3_div_two :
    Real.sqrt 3 / 2 < Real.cos pressureAngle20 := by
  have hlt : pressureAngle20 < Real.pi / 6 := by
    unfold pressureAngle20
    linarith [Real.pi_pos]
  have hcos6 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := pressureAngle20) (y := Real.pi / 6)
    (by unfold pressureAngle20; linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlt
  simpa [Real.cos_pi_div_six] using hcos6

/-- `cos(π/9) > √3/2 > 3/4`。一般定理 `involuteTMax_lt_pi_div_two_of_standard` の前提。 -/
theorem cos_pressureAngle20_ge_three_quarters :
    3 / 4 ≤ Real.cos pressureAngle20 := by
  have h3 : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [show (3 : ℝ) / 2 = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [cos_pressureAngle20_gt_sqrt3_div_two]

/-- `cos(π/9) ≥ 15/16 = 0.9375`。

`1 - x²/2 ≤ cos x`（Mathlib）と `π < 3.1416` から。歯底円が基円の内側に
あること（`r_d ≤ r_b`）を示すのに使う。 -/
theorem cos_pressureAngle20_ge_fifteen_sixteenths :
    (15 / 16 : ℝ) ≤ Real.cos pressureAngle20 := by
  have hlow := Real.one_sub_sq_div_two_le_cos (x := pressureAngle20)
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : pressureAngle20 ^ 2 ≤ 0.1225 := by
    unfold pressureAngle20
    nlinarith [Real.pi_pos, hpi]
  linarith

/-- `gear20` の involute パラメータ上限は `π/2` 未満（一般定理の具体化）。 -/
theorem gear20_involuteTMax_lt_pi_div_two :
    GearProfile.involuteTMax gear20 < Real.pi / 2 :=
  GearProfile.involuteTMax_lt_pi_div_two_of_standard gear20 gear20_addendumOffset
    (by norm_num [gear20]) cos_pressureAngle20_ge_three_quarters (by norm_num [gear20])
    (by norm_num [gear20]) (by norm_num [gear20])

theorem standard_design_gear20 : standard_design gear20 gear20 := by
  constructor <;> norm_num [gear20]

/-- 具体例: ノミナル 20 歯ペアは噛み合う。 -/
theorem nominal_noRadialInterference_gear20 :
    NoRadialInterference gear20 gear20 (GearProfile.standardCenterDistance gear20 gear20) :=
  nominal_noRadialInterference gear20 gear20 standard_design_gear20
    gear20_addendumOffset gear20_dedendumOffset
    gear20_addendumOffset gear20_dedendumOffset

/-- 具体例: 標準中心距離は `40` mm。 -/
theorem standard_center_distance_gear20 :
    GearProfile.standardCenterDistance gear20 gear20 = 40 := by
  simp [GearProfile.standardCenterDistance, gear20]
  norm_num

/-- 具体例: 臨界公差 `L_max = 0.5` mm。 -/
theorem L_max_gear20 : L_max gear20 gear20 = 0.5 := by
  rw [L_max_standard gear20 gear20 rfl (by norm_num [gear20]) rfl rfl gear20_addendumOffset
    gear20_dedendumOffset
    gear20_addendumOffset gear20_dedendumOffset]
  norm_num [gear20]

/-- テストケース: `m = 2`, `z = 40`, `α = 20°`（`gear20` と同一モジュール・圧力角）。 -/
noncomputable def gear40 : GearProfile := {
  module := 2
  teeth := 40
  pressureAngle := pressureAngle20
  addendumOffset := 0
  dedendumOffset := 0
  toothCurve := involuteCurve (40 * Real.cos pressureAngle20) 0 1 (by norm_num : (0 : ℝ) ≤ 1)
  module_pos := by norm_num
  teeth_pos := by norm_num
  pressureAngle_pos := pressureAngle20_pos
  pressureAngle_lt_pi_div_two := pressureAngle20_lt
  tooth_profile_valid := by norm_num
  addendum_valid := by norm_num
}

theorem gear40_addendumOffset : gear40.addendumOffset = 0 := rfl
theorem gear40_dedendumOffset : gear40.dedendumOffset = 0 := rfl

/-- `gear40` の involute パラメータ上限は `π/2` 未満（一般定理の具体化）。 -/
theorem gear40_involuteTMax_lt_pi_div_two :
    GearProfile.involuteTMax gear40 < Real.pi / 2 :=
  GearProfile.involuteTMax_lt_pi_div_two_of_standard gear40 gear40_addendumOffset
    (by norm_num [gear40]) cos_pressureAngle20_ge_three_quarters (by norm_num [gear40])
    (by norm_num [gear40]) (by norm_num [gear40])

theorem standard_design_gear20_gear40 : standard_design gear20 gear40 := by
  constructor <;> norm_num [gear20, gear40]

/-- 具体例: 20 歯 × 40 歯ペアは噛み合う。 -/
theorem nominal_noRadialInterference_gear20_gear40 :
    NoRadialInterference gear20 gear40 (GearProfile.standardCenterDistance gear20 gear40) :=
  nominal_noRadialInterference gear20 gear40 standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset
    gear40_addendumOffset gear40_dedendumOffset

/-- 具体例: 標準中心距離は `60` mm。 -/
theorem standard_center_distance_gear20_gear40 :
    GearProfile.standardCenterDistance gear20 gear40 = 60 := by
  simp [GearProfile.standardCenterDistance, gear20, gear40]
  norm_num

/-- 具体例: 20×40 ペアの臨界公差 `L_max = 0.5` mm。 -/
theorem L_max_gear20_gear40 : L_max gear20 gear40 = 0.5 := by
  rw [L_max_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl rfl
    gear20_addendumOffset
    gear20_dedendumOffset
    gear40_addendumOffset gear40_dedendumOffset]
  norm_num [gear20]

end Example

end GearMesh2D
