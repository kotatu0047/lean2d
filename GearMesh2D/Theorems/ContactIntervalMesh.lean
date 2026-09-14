import GearMesh2D.Meshing.ContactInterval
import GearMesh2D.Tolerance.Backlash
import GearMesh2D.Theorems.ToothTipMesh

/-!
# 接触区間・実測歯厚の具体例

`Meshing/ContactInterval.lean` と `Tolerance/MeasuredToothThickness.lean` の
一般定理を、テストケース `gear20` / `gear40` に適用する。前提（基円が正、
基円 ≤ 歯先円、ピッチ円 ≤ 歯先円、`t_max > 0`、共通接線の条件）が具体例で
実際に満たされることの確認でもある。
-/

namespace GearMesh2D

open GearProfile RigidTransform

namespace Example

/-! ## 前提の確認 -/

theorem pitchRadius_gear20 : pitchRadius gear20 = 20 := by
  norm_num [pitchRadius, gear20]

theorem pitchRadius_gear40 : pitchRadius gear40 = 40 := by
  norm_num [pitchRadius, gear40]

theorem baseRadius_gear20_pos : 0 < baseRadius gear20 := by
  rw [baseRadius_gear20]
  linarith [cos_pressureAngle20_ge]

theorem baseRadius_gear40_pos : 0 < baseRadius gear40 := by
  rw [baseRadius_gear40]
  linarith [cos_pressureAngle20_ge]

theorem baseRadius_le_addendumRadius_gear20 : baseRadius gear20 ≤ addendumRadius gear20 := by
  rw [baseRadius_gear20, addendumRadius_gear20]
  linarith [Real.cos_le_one pressureAngle20]

theorem baseRadius_le_addendumRadius_gear40 : baseRadius gear40 ≤ addendumRadius gear40 := by
  rw [baseRadius_gear40, addendumRadius_gear40]
  linarith [Real.cos_le_one pressureAngle20]

theorem pitchRadius_le_addendumRadius_gear20 : pitchRadius gear20 ≤ addendumRadius gear20 := by
  rw [pitchRadius_gear20, addendumRadius_gear20]; norm_num

theorem pitchRadius_le_addendumRadius_gear40 : pitchRadius gear40 ≤ addendumRadius gear40 := by
  rw [pitchRadius_gear40, addendumRadius_gear40]; norm_num

theorem involuteTMax_gear20_pos : 0 < involuteTMax gear20 := by
  have hb := baseRadius_gear20_pos
  have hc := cos_pressureAngle20_ge
  unfold involuteTMax
  rw [Real.sqrt_pos, addendumRadius_gear20, baseRadius_gear20, sub_pos, div_pow,
    lt_div_iff₀ (by positivity)]
  nlinarith [hc, Real.cos_le_one pressureAngle20]

theorem involuteTMax_gear40_pos : 0 < involuteTMax gear40 := by
  have hb := baseRadius_gear40_pos
  have hc := cos_pressureAngle20_ge
  unfold involuteTMax
  rw [Real.sqrt_pos, addendumRadius_gear40, baseRadius_gear40, sub_pos, div_pow,
    lt_div_iff₀ (by positivity)]
  nlinarith [hc, Real.cos_le_one pressureAngle20]

/-- `gear20` ペアの作用線は両基円の共通接線（`a cos α = r_b1 + r_b2`）。 -/
theorem lineOfAction_cond_gear20 :
    (40 : ℝ) * Real.cos pressureAngle20 = baseRadius gear20 + baseRadius gear20 := by
  rw [baseRadius_gear20]; ring

/-- 20×40 ペアも同様（`a = 60`）。 -/
theorem lineOfAction_cond_gear20_gear40 :
    (60 : ℝ) * Real.cos pressureAngle20 = baseRadius gear20 + baseRadius gear40 := by
  rw [baseRadius_gear20, baseRadius_gear40]; ring

/-! ## かみあい区間 -/

/-- **`gear20` ペアのかみあい区間は、作用線が両歯先円で切り取られる線分。** -/
theorem contactInterval_gear20 :
    flankRange₁ gear20 ∩ flankRange₂ gear20 40 pressureAngle20 =
      {s : ℝ | 0 ≤ s ∧ s ≤ 40 * Real.sin pressureAngle20 ∧
        dist2D (lineOfActionPoint (baseRadius gear20) pressureAngle20 s) origin ≤
          addendumRadius gear20 ∧
        dist2D (lineOfActionPoint (baseRadius gear20) pressureAngle20 s) (mkPoint 40 0) ≤
          addendumRadius gear20} :=
  flankRange_inter_eq_setOf gear20 gear20 40 pressureAngle20 baseRadius_gear20_pos
    baseRadius_le_addendumRadius_gear20 baseRadius_gear20_pos
    baseRadius_le_addendumRadius_gear20 lineOfAction_cond_gear20

/-- **20×40 ペアのかみあい区間も同様。** -/
theorem contactInterval_gear20_gear40 :
    flankRange₁ gear20 ∩ flankRange₂ gear40 60 pressureAngle20 =
      {s : ℝ | 0 ≤ s ∧ s ≤ 60 * Real.sin pressureAngle20 ∧
        dist2D (lineOfActionPoint (baseRadius gear20) pressureAngle20 s) origin ≤
          addendumRadius gear20 ∧
        dist2D (lineOfActionPoint (baseRadius gear20) pressureAngle20 s) (mkPoint 60 0) ≤
          addendumRadius gear40} :=
  flankRange_inter_eq_setOf gear20 gear40 60 pressureAngle20 baseRadius_gear20_pos
    baseRadius_le_addendumRadius_gear20 baseRadius_gear40_pos
    baseRadius_le_addendumRadius_gear40 lineOfAction_cond_gear20_gear40

/-- **`gear20` の接触区間の上端は歯廓の歯先で、歯先円 `r_a = 22` と作用線の交点。** -/
theorem contactPoint_tip_gear20 (θ : ℝ)
    (htip : contactParam pressureAngle20 θ = involuteTMax gear20) :
    contactPoint (baseRadius gear20) pressureAngle20 θ =
        rotatePoint (θ - toothHalfAngle gear20) (gear20.rightFlankγ 1) ∧
      contactPos (baseRadius gear20) pressureAngle20 θ = approachLength gear20 ∧
      dist2D (contactPoint (baseRadius gear20) pressureAngle20 θ) origin = 22 := by
  have h := contactPoint_tip gear20 pressureAngle20 θ baseRadius_gear20_pos
    baseRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos htip
  rw [addendumRadius_gear20] at h
  exact h

/-! ## 実測歯厚とバックラッシュ

ノミナル歯廓そのものを「実形状」とみなせば、公差 `L = 0.1` の前提を満たす。
一般定理の結論がそのまま数値の主張になる。 -/

/-- 具体例: `gear20` のピッチ円交点は公差 `0.1` の前提を満たし、
そこから測った歯厚は公称値 `π` mm の `π · 0.1` 近傍にある。 -/
theorem measuredToothThickness_gear20_within_tolerance :
    ∃ θR θL : ℝ,
      gear20.rightFlankγ (rightFlankPitchParam gear20) =
        circularArcPoint (pitchRadius gear20) θR ∧
      gear20.leftFlankγ (leftFlankPitchParam gear20) =
        circularArcPoint (pitchRadius gear20) θL ∧
      |measuredToothThickness (pitchRadius gear20) θR θL - nominalToothThickness gear20| ≤
        curveToothThicknessBudget 0.1 :=
  measuredToothThickness_within_tolerance_of_standard gear20 0.1 rfl rfl baseRadius_gear20_pos
    pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos
    (dist_rightFlank_pitchParam gear20 baseRadius_gear20_pos
      pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos)
    (dist_leftFlank_pitchParam gear20 baseRadius_gear20_pos
      pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos)
    (by rw [dist2D_self]; norm_num)
    (by rw [dist2D_self]; norm_num)

/-- 具体例: 歯形公差が `L₁ = 0.1`（歯車 20）と `L₂ = 0.05`（歯車 40）と違っても、
バックラッシュは `π(L₁ + L₂)` 以内。 -/
theorem backlash_gear20_gear40_le :
    ∃ θR₁ θL₁ θR₂ θL₂ : ℝ,
      gear20.rightFlankγ (rightFlankPitchParam gear20) =
        circularArcPoint (pitchRadius gear20) θR₁ ∧
      gear20.leftFlankγ (leftFlankPitchParam gear20) =
        circularArcPoint (pitchRadius gear20) θL₁ ∧
      gear40.rightFlankγ (rightFlankPitchParam gear40) =
        circularArcPoint (pitchRadius gear40) θR₂ ∧
      gear40.leftFlankγ (leftFlankPitchParam gear40) =
        circularArcPoint (pitchRadius gear40) θL₂ ∧
      |circumferentialBacklash gear20
          (measuredToothThickness (pitchRadius gear20) θR₁ θL₁)
          (measuredToothThickness (pitchRadius gear40) θR₂ θL₂)| ≤
        curveToothThicknessBudget 0.1 + curveToothThicknessBudget 0.05 :=
  abs_circumferentialBacklash_le_of_pitchCrossings gear20 gear40 0.1 0.05 rfl rfl rfl rfl rfl
    baseRadius_gear20_pos pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos
    baseRadius_gear40_pos pitchRadius_le_addendumRadius_gear40 involuteTMax_gear40_pos
    (dist_rightFlank_pitchParam gear20 baseRadius_gear20_pos
      pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos)
    (dist_leftFlank_pitchParam gear20 baseRadius_gear20_pos
      pitchRadius_le_addendumRadius_gear20 involuteTMax_gear20_pos)
    (by rw [dist2D_self]; norm_num)
    (by rw [dist2D_self]; norm_num)
    (dist_rightFlank_pitchParam gear40 baseRadius_gear40_pos
      pitchRadius_le_addendumRadius_gear40 involuteTMax_gear40_pos)
    (dist_leftFlank_pitchParam gear40 baseRadius_gear40_pos
      pitchRadius_le_addendumRadius_gear40 involuteTMax_gear40_pos)
    (by rw [dist2D_self]; norm_num)
    (by rw [dist2D_self]; norm_num)

end Example

end GearMesh2D
