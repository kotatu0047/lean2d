import GearMesh2D.Meshing.Meshes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# ノミナル形状の噛み合い定理
-/

namespace GearMesh2D

/-- ノミナル形状では標準中心距離で噛み合う。 -/
theorem nominal_meshes (g₁ g₂ : GearProfile) (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    Meshes g₁ g₂ (GearProfile.standardCenterDistance g₁ g₂) := by
  rcases h with ⟨_, _, hm, _, _, _⟩
  constructor
  · exact standard_center_distance_in_range g₁ g₂
  · exact noTipInterference_standard g₁ g₂ hm h₁ h₂ h₃ h₄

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

/-- `gear20` の involute パラメータ上限は `π/2` 未満。 -/
theorem gear20_involuteTMax_lt_pi_div_two :
    GearProfile.involuteTMax gear20 < Real.pi / 2 := by
  have hcos := cos_pressureAngle20_gt_sqrt3_div_two
  have hcos_pos : 0 < Real.cos pressureAngle20 :=
    lt_trans (by norm_num : (0 : ℝ) < Real.sqrt 3 / 2) hcos
  have hcos15 : (11 / 15 : ℝ) < Real.cos pressureAngle20 := by
    have hhalf : (11 / 15 : ℝ) < Real.sqrt 3 / 2 := by
      have hsq : (22 / 15 : ℝ) ^ 2 < 3 := by norm_num
      have h22 : (22 / 15 : ℝ) < Real.sqrt 3 := by
        calc (22 / 15 : ℝ) = Real.sqrt ((22 / 15) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) hsq
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact lt_trans hhalf hcos
  have hratio_one : 1 < (22 : ℝ) / (20 * Real.cos pressureAngle20) := by
    refine (one_lt_div (by positivity)).mpr ?_
    nlinarith [Real.cos_le_one pressureAngle20]
  have hratio_pos : 0 < (22 : ℝ) / (20 * Real.cos pressureAngle20) :=
    lt_trans zero_lt_one hratio_one
  have hratio_ub : (22 : ℝ) / (20 * Real.cos pressureAngle20) < 3 / 2 := by
    have hnum : (44 : ℝ) < 60 * Real.cos pressureAngle20 := by nlinarith [hcos15]
    field_simp [hcos_pos.ne']
    linarith
  have hratio_sq_ub : ((22 : ℝ) / (20 * Real.cos pressureAngle20)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have hratio := 22 / (20 * Real.cos pressureAngle20)
    nlinarith [hratio_ub, hratio_pos, sq_nonneg hratio, sq_nonneg (3 / 2 : ℝ)]
  have hbound : ((22 : ℝ) / (20 * Real.cos pressureAngle20)) ^ 2 - 1 < (Real.pi / 2) ^ 2 := by
    have h125 : (1.25 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [hratio_sq_ub, show (3 / 2 : ℝ) ^ 2 - 1 = (1.25 : ℝ) by norm_num]
  have hpos : 0 < ((22 : ℝ) / (20 * Real.cos pressureAngle20)) ^ 2 - 1 := by nlinarith [hratio_one]
  dsimp [gear20, GearProfile.involuteTMax, GearProfile.addendumRadius, GearProfile.baseRadius,
    GearProfile.pitchRadius, pressureAngle20]
  have hnorm : (20 + 2 + 0 : ℝ) = 22 := by norm_num
  have hnorm₂ : (2 * (20 : ℝ) / 2) = 20 := by norm_num
  simp only [hnorm, hnorm₂]
  have hpos' : 0 < ((22 : ℝ) / (20 * Real.cos (Real.pi / 9))) ^ 2 - 1 := by
    rw [← pressureAngle20]
    exact hpos
  have hbound' : ((22 : ℝ) / (20 * Real.cos (Real.pi / 9))) ^ 2 - 1 < (Real.pi / 2) ^ 2 := by
    rw [← pressureAngle20]
    exact hbound
  rw [← Real.sqrt_sq (le_of_lt Real.pi_div_two_pos)]
  exact Real.sqrt_lt_sqrt hpos'.le hbound'

theorem standard_design_gear20 : standard_design gear20 gear20 := by
  simp [standard_design, gear20]

/-- 具体例: ノミナル 20 歯ペアは噛み合う。 -/
theorem nominal_meshes_gear20 :
    Meshes gear20 gear20 (GearProfile.standardCenterDistance gear20 gear20) :=
  nominal_meshes gear20 gear20 standard_design_gear20
    gear20_addendumOffset gear20_dedendumOffset
    gear20_addendumOffset gear20_dedendumOffset

/-- 具体例: 標準中心距離は `40` mm。 -/
theorem standard_center_distance_gear20 :
    GearProfile.standardCenterDistance gear20 gear20 = 40 := by
  simp [GearProfile.standardCenterDistance, gear20]
  norm_num

/-- 具体例: 臨界公差 `L_max = 0.5` mm。 -/
theorem L_max_gear20 : L_max gear20 gear20 = 0.5 := by
  simp [L_max, meshClearance, standardDedendumDepth, gear20,
    GearProfile.standardCenterDistance, GearProfile.addendumRadius, GearProfile.pitchRadius]
  norm_num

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
}

theorem gear40_addendumOffset : gear40.addendumOffset = 0 := rfl
theorem gear40_dedendumOffset : gear40.dedendumOffset = 0 := rfl

/-- `gear40` の involute パラメータ上限は `π/2` 未満。 -/
theorem gear40_involuteTMax_lt_pi_div_two :
    GearProfile.involuteTMax gear40 < Real.pi / 2 := by
  have hcos := cos_pressureAngle20_gt_sqrt3_div_two
  have hcos_pos : 0 < Real.cos pressureAngle20 :=
    lt_trans (by norm_num : (0 : ℝ) < Real.sqrt 3 / 2) hcos
  have hcos15 : (11 / 15 : ℝ) < Real.cos pressureAngle20 := by
    have hhalf : (11 / 15 : ℝ) < Real.sqrt 3 / 2 := by
      have hsq : (22 / 15 : ℝ) ^ 2 < 3 := by norm_num
      have h22 : (22 / 15 : ℝ) < Real.sqrt 3 := by
        calc (22 / 15 : ℝ) = Real.sqrt ((22 / 15) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) hsq
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact lt_trans hhalf hcos
  have hratio_one : 1 < (42 : ℝ) / (40 * Real.cos pressureAngle20) := by
    refine (one_lt_div (by positivity)).mpr ?_
    nlinarith [Real.cos_le_one pressureAngle20]
  have hratio_pos : 0 < (42 : ℝ) / (40 * Real.cos pressureAngle20) :=
    lt_trans zero_lt_one hratio_one
  have hratio_ub : (42 : ℝ) / (40 * Real.cos pressureAngle20) < 3 / 2 := by
    have hnum : (42 : ℝ) < 60 * Real.cos pressureAngle20 := by nlinarith [hcos15]
    field_simp [hcos_pos.ne']
    linarith
  have hratio_sq_ub : ((42 : ℝ) / (40 * Real.cos pressureAngle20)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have hratio := 42 / (40 * Real.cos pressureAngle20)
    nlinarith [hratio_ub, hratio_pos, sq_nonneg hratio, sq_nonneg (3 / 2 : ℝ)]
  have hbound : ((42 : ℝ) / (40 * Real.cos pressureAngle20)) ^ 2 - 1 < (Real.pi / 2) ^ 2 := by
    have h125 : (1.25 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [hratio_sq_ub, show (3 / 2 : ℝ) ^ 2 - 1 = (1.25 : ℝ) by norm_num]
  have hpos : 0 < ((42 : ℝ) / (40 * Real.cos pressureAngle20)) ^ 2 - 1 := by nlinarith [hratio_one]
  dsimp [gear40, GearProfile.involuteTMax, GearProfile.addendumRadius, GearProfile.baseRadius,
    GearProfile.pitchRadius, pressureAngle20]
  have hnorm : (40 + 2 + 0 : ℝ) = 42 := by norm_num
  have hnorm₂ : (2 * (40 : ℝ) / 2) = 40 := by norm_num
  simp only [hnorm, hnorm₂]
  have hpos' : 0 < ((42 : ℝ) / (40 * Real.cos (Real.pi / 9))) ^ 2 - 1 := by
    rw [← pressureAngle20]
    exact hpos
  have hbound' : ((42 : ℝ) / (40 * Real.cos (Real.pi / 9))) ^ 2 - 1 < (Real.pi / 2) ^ 2 := by
    rw [← pressureAngle20]
    exact hbound
  rw [← Real.sqrt_sq (le_of_lt Real.pi_div_two_pos)]
  exact Real.sqrt_lt_sqrt hpos'.le hbound'

theorem standard_design_gear20_gear40 : standard_design gear20 gear40 := by
  simp [standard_design, gear20, gear40]

/-- 具体例: 20 歯 × 40 歯ペアは噛み合う。 -/
theorem nominal_meshes_gear20_gear40 :
    Meshes gear20 gear40 (GearProfile.standardCenterDistance gear20 gear40) :=
  nominal_meshes gear20 gear40 standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset
    gear40_addendumOffset gear40_dedendumOffset

/-- 具体例: 標準中心距離は `60` mm。 -/
theorem standard_center_distance_gear20_gear40 :
    GearProfile.standardCenterDistance gear20 gear40 = 60 := by
  simp [GearProfile.standardCenterDistance, gear20, gear40]
  norm_num

/-- 具体例: 20×40 ペアの臨界公差 `L_max = 0.5` mm。 -/
theorem L_max_gear20_gear40 : L_max gear20 gear40 = 0.5 := by
  simp [L_max, meshClearance, standardDedendumDepth, gear20, gear40,
    GearProfile.standardCenterDistance, GearProfile.addendumRadius, GearProfile.pitchRadius]
  norm_num

end Example

end GearMesh2D
