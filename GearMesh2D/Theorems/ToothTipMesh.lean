import GearMesh2D.Geometry.ToothTip
import GearMesh2D.Theorems.ContactRatioMesh

/-!
# 歯先が尖らないことの具体例

`Geometry/ToothTip.lean` の十分条件 `t_max³/3 < ψ` を `gear20` / `gear40` に
適用する。`gear_mesh_2d_prototype.md` の実装メモで「具体例では成り立つが
未証明」としていた `ψ > φ(t_max)` を、これで実際に証明したことになる。

評価に使うのは `cos(π/9) ∈ [0.939, 0.94]`（`Theorems/ContactRatioMesh.lean`）、
`sin x ≥ x - x³/6`、`3.1415 < π < 3.1416` だけ。
-/

namespace GearMesh2D

open GearProfile

namespace Example

/-! ## involute 関数の下界 -/

/-- `sin(π/9) ≥ 0.3418`。`sin x ≥ x - x³/6` による。 -/
theorem sin_pressureAngle20_ge : (0.3418 : ℝ) ≤ Real.sin pressureAngle20 := by
  obtain ⟨hlo, hhi⟩ := pressureAngle20_bounds
  have h := Real.sin_ge_sub_cube (x := pressureAngle20) pressureAngle20_pos.le
  have hsq : pressureAngle20 ^ 2 ≤ 0.12188 := by nlinarith [hhi, pressureAngle20_pos]
  have hcube : pressureAngle20 ^ 3 ≤ 0.0426 := by nlinarith [hsq, hhi, pressureAngle20_pos]
  linarith [h, hlo, hcube]

/-- `inv(π/9) ≥ 0.014`（実際は `≈ 0.0149`）。 -/
theorem involuteFunction_pressureAngle20_ge :
    (0.014 : ℝ) ≤ involuteFunction pressureAngle20 := by
  obtain ⟨hlo, hhi⟩ := pressureAngle20_bounds
  have hcos_le := cos_pressureAngle20_le
  have hcos_ge := cos_pressureAngle20_ge
  have hcos0 : 0 < Real.cos pressureAngle20 := by linarith
  have hsin := sin_pressureAngle20_ge
  unfold involuteFunction
  rw [Real.tan_eq_sin_div_cos, le_sub_iff_add_le, le_div_iff₀ hcos0]
  nlinarith [hsin, hcos_le, hhi, hcos0, pressureAngle20_pos]

/-! ## `gear20` -/

theorem addendumRadius_gear20 : addendumRadius gear20 = 22 := by
  norm_num [addendumRadius, pitchRadius, gear20]

theorem baseRadius_gear20 : baseRadius gear20 = 20 * Real.cos pressureAngle20 := by
  norm_num [baseRadius, pitchRadius, gear20]

/-- `gear20` の involute パラメータ上限は `0.611` 以下（実際は `≈ 0.6085`）。 -/
theorem involuteTMax_gear20_le : involuteTMax gear20 ≤ 0.611 := by
  have hc := cos_pressureAngle20_ge
  have hc0 : 0 < Real.cos pressureAngle20 := by linarith
  unfold involuteTMax
  rw [addendumRadius_gear20, baseRadius_gear20,
    Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 0.611), div_pow, sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  nlinarith [hc, hc0, sq_nonneg (Real.cos pressureAngle20 - 0.939)]

theorem toothHalfAngle_gear20 :
    toothHalfAngle gear20 = Real.pi / 40 + involuteFunction pressureAngle20 := by
  unfold toothHalfAngle
  norm_num [gear20]

/-- **`gear20` の歯先は尖らない。** 半歯角の余裕 `π/40 ≈ 0.0785` に対し
歯先での極角のずれは `≤ 0.611³/3 ≈ 0.0760`。 -/
theorem toothTipNotPointed_gear20 : ToothTipNotPointed gear20 := by
  refine toothTipNotPointed_of_cube_lt gear20 ?_
  rw [toothHalfAngle_gear20]
  have h1 := involuteTMax_gear20_le
  have h0 := involuteTMax_nonneg gear20
  have hinv := involuteFunction_nonneg pressureAngle20_pos.le pressureAngle20_lt
  have ht2 : involuteTMax gear20 ^ 2 ≤ 0.611 ^ 2 := by nlinarith [h0, h1]
  have hcube : involuteTMax gear20 ^ 3 / 3 ≤ 0.611 ^ 3 / 3 := by nlinarith [h0, h1, ht2]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith [hcube, hinv, hpi]

/-! ## `gear40` -/

theorem addendumRadius_gear40 : addendumRadius gear40 = 42 := by
  norm_num [addendumRadius, pitchRadius, gear40]

theorem baseRadius_gear40 : baseRadius gear40 = 40 * Real.cos pressureAngle20 := by
  norm_num [baseRadius, pitchRadius, gear40]

/-- `gear40` の involute パラメータ上限は `0.501` 以下（実際は `≈ 0.4985`）。 -/
theorem involuteTMax_gear40_le : involuteTMax gear40 ≤ 0.501 := by
  have hc := cos_pressureAngle20_ge
  have hc0 : 0 < Real.cos pressureAngle20 := by linarith
  unfold involuteTMax
  rw [addendumRadius_gear40, baseRadius_gear40,
    Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 0.501), div_pow, sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  nlinarith [hc, hc0, sq_nonneg (Real.cos pressureAngle20 - 0.939)]

theorem toothHalfAngle_gear40 :
    toothHalfAngle gear40 = Real.pi / 80 + involuteFunction pressureAngle20 := by
  unfold toothHalfAngle
  norm_num [gear40]

/-- **`gear40` の歯先も尖らない。**

歯数が倍になると半歯角の余裕は `π/80 ≈ 0.0393` に減るが、`t_max` も小さくなり、
さらに `inv α ≥ 0.014` の寄与で尖らない。 -/
theorem toothTipNotPointed_gear40 : ToothTipNotPointed gear40 := by
  refine toothTipNotPointed_of_cube_lt gear40 ?_
  rw [toothHalfAngle_gear40]
  have h1 := involuteTMax_gear40_le
  have h0 := involuteTMax_nonneg gear40
  have hinv := involuteFunction_pressureAngle20_ge
  have ht2 : involuteTMax gear40 ^ 2 ≤ 0.501 ^ 2 := by nlinarith [h0, h1]
  have hcube : involuteTMax gear40 ^ 3 / 3 ≤ 0.501 ^ 3 / 3 := by nlinarith [h0, h1, ht2]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith [hcube, hinv, hpi]

/-! ## 歯先円上の歯厚 -/

theorem addendumRadius_gear20_pos : 0 < addendumRadius gear20 := by
  rw [addendumRadius_gear20]; norm_num

/-- **`gear20` の歯先円上の歯厚は正**（歯先に幅がある）。 -/
theorem toothTipThickness_pos_gear20 :
    0 < measuredToothThickness (addendumRadius gear20) (tipHalfAngle gear20)
      (-tipHalfAngle gear20) :=
  (toothTipNotPointed_iff_thickness_pos gear20 addendumRadius_gear20_pos).mp
    toothTipNotPointed_gear20

end Example

end GearMesh2D
