import GearMesh2D.Geometry.ClosedToothFillet
import GearMesh2D.Theorems.ContactIntervalMesh

/-!
# 歯元トロコイド付き歯廓の具体例

`gear40`（`m = 2`, `z = 40`, `α = 20°`）に、頂隙込みの工具歯先深さ
`h = m (1.25 - x) = 2.5` mm の歯元トロコイドを付けた歯廓。

`gear20` を使わないのは、`z = 20` では深さ `1.25 m` の工具コーナーが基円の
接点を越えてしまい（`2 · 1.25 / sin²20° ≈ 21.4 > 20`）、フォーム点が基円の
内側に来てしまうため。歯元まで完全に involute で終わる（切下げのない）例には
`z ≥ 22` が要る、という切下げ理論そのものの現れ。
-/

namespace GearMesh2D

open GearProfile RigidTransform

namespace Example

theorem rackTipDepth_gear40 : rackTipDepth gear40 = 2.5 := by
  norm_num [rackTipDepth, gear40]

theorem pitchRadius_sub_rackTipDepth_gear40 :
    pitchRadius gear40 - rackTipDepth gear40 = 37.5 := by
  rw [rackTipDepth_gear40, pitchRadius_gear40]
  norm_num

/-- フォーム点は基円の外側（`z = 40` では切下げがない）。 -/
theorem formParam_gear40_nonneg : 0 ≤ formParam gear40 (rackTipDepth gear40) := by
  have hlo := sin_pressureAngle20_ge
  have hcos : 0 < Real.cos pressureAngle20 := by linarith [cos_pressureAngle20_ge]
  have hsin : 0 < Real.sin pressureAngle20 := by linarith
  have hpa : gear40.pressureAngle = pressureAngle20 := rfl
  rw [formParam, cornerContactRollAngle, rackTipDepth_gear40, baseRadius_gear40, hpa,
    Real.tan_eq_sin_div_cos, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (0.1168 : ℝ) ≤ Real.sin pressureAngle20 ^ 2 := by nlinarith [hlo, hsin]
  have hprod : 40 * Real.cos pressureAngle20 * 0.1168 ≤
      40 * Real.cos pressureAngle20 * Real.sin pressureAngle20 ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith [hprod, hcos]

/-- フォーム点は歯先より内側（`φ_c ≥ 0` と `tan α ≤ t_max` から）。 -/
theorem formParam_gear40_le_tip :
    formParam gear40 (rackTipDepth gear40) ≤ involuteTMax gear40 := by
  have hcos : 0 < Real.cos pressureAngle20 := by linarith [cos_pressureAngle20_ge]
  have hsin : 0 < Real.sin pressureAngle20 := by linarith [sin_pressureAngle20_ge]
  have hφ : 0 ≤ cornerContactRollAngle gear40 (rackTipDepth gear40) := by
    rw [cornerContactRollAngle, rackTipDepth_gear40, baseRadius_gear40]
    positivity
  have htan := tan_pressureAngle_le_involuteTMax gear40 baseRadius_gear40_pos
    pitchRadius_le_addendumRadius_gear40
  rw [formParam]
  linarith

/-- **具体例: `gear40` は歯元トロコイド付き歯廓の仮定をすべて満たす。** -/
theorem filletHypotheses_gear40 : FilletHypotheses gear40 (rackTipDepth gear40) where
  base := closedToothHypotheses_gear40
  root_nonneg := by rw [pitchRadius_sub_rackTipDepth_gear40]; norm_num
  root_le_base := by
    rw [pitchRadius_sub_rackTipDepth_gear40, ← dedendumRadius_gear40]
    exact dedendumRadius_le_baseRadius_gear40
  h_nonneg := by rw [rackTipDepth_gear40]; norm_num
  form_nonneg := formParam_gear40_nonneg
  form_le_tip := formParam_gear40_le_tip

/-- **具体例: 歯元トロコイド付きの `gear40` の歯廓は閉曲線。** -/
theorem closedToothFillet_is_closed_gear40 :
    (closedToothFilletCurve gear40 (rackTipDepth gear40)).γ 4 =
      (closedToothFilletCurve gear40 (rackTipDepth gear40)).γ 0 :=
  closedToothFillet_is_closed gear40 _ baseRadius_gear40_pos

/-- **具体例: 歯元トロコイド付きの歯廓は `37.5 ≤ ‖γ s‖ ≤ 42` に収まる。**

歯底円 `r_d = 37.5` mm（工具歯先が届く最小半径）から歯頂円 `r_a = 42` mm まで。 -/
theorem closedToothFillet_norm_gear40 {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    (37.5 : ℝ) ≤ ‖(closedToothFilletCurve gear40 (rackTipDepth gear40)).γ s‖ ∧
      ‖(closedToothFilletCurve gear40 (rackTipDepth gear40)).γ s‖ ≤ 42 := by
  constructor
  · rw [← pitchRadius_sub_rackTipDepth_gear40]
    exact closedToothFillet_norm_ge gear40 _ filletHypotheses_gear40 hs0 hs4
  · rw [← addendumRadius_gear40]
    exact closedToothFillet_norm_le gear40 _ filletHypotheses_gear40 hs0 hs4

/-- **具体例: 歯元トロコイドと involute 歯面はフォーム点でつながる。** -/
theorem fillet_form_join_gear40 :
    rotatePoint (-(Real.pi / (2 * (gear40.teeth : ℝ))))
        (filletγ gear40 (rackTipDepth gear40) 1) =
      rotatePoint (-toothHalfAngle gear40)
        (involutePoint (baseRadius gear40) (formParam gear40 (rackTipDepth gear40))) :=
  by rw [← pitchHalfAngle_of_profileShift_zero gear40 rfl rfl]
     exact fillet_form_join gear40 _ baseRadius_gear40_pos

end Example

end GearMesh2D
