/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearMesh2D

/-!
# gearcad verify が生成した検証ファイル（角度転位ペア（`x₁ = x₂ = 0.3`））

**このファイルは `gearcad verify` の出力をそのままコミットしたもの。** 手で編集せず、
生成側（`GearCad/Verify.lean`）を変えたら `scripts/regen-verified.sh` で作り直す。
`lake build` がこのファイルを通すことで、パラメータから証明義務を作って Lean に
通すまでの経路全体が回帰検査される。

パラメータ: `m = 2.000000`, `z₁ = 20`, `z₂ = 40`, `α = 20.000000°`

`GearMesh2D` の定理で、このパラメータの歯車ペアが本当にかみ合うことを検証する。
このファイルがコンパイルできること自体が証明になっている。

Float 側の計算値（参考、証明ではない）:
```
[gear 1]
  module m           = 2.000000
  teeth z            = 20
  pressure angle α   = 20.000000°
  profile shift x    = 0.300000
  pitch radius  r_p  = 20.000000
  base radius   r_b  = 18.793852
  tip radius    r_a  = 22.525110
  root radius   r_d  = 18.100000
  form radius        = 18.993560
  base pitch    p_b  = 5.904263
  tooth thickness    = 3.578357 (at pitch circle)
  t_max              = 0.660673
  tip half angle ψ_a = 0.027532 rad
  tip thickness      = 1.240321  [OK: 歯先が尖らない]
  undercut limit z   = 11.968085  [OK: 切下げなし]
[gear 2]
  module m           = 2.000000
  teeth z            = 40
  pressure angle α   = 20.000000°
  profile shift x    = 0.300000
  pitch radius  r_p  = 40.000000
  base radius   r_b  = 37.587705
  tip radius    r_a  = 42.525110
  root radius   r_d  = 38.100000
  form radius        = 38.791176
  base pitch    p_b  = 5.904263
  tooth thickness    = 3.578357 (at pitch circle)
  t_max              = 0.529121
  tip half angle ψ_a = 0.017185 rad
  tip thickness      = 1.461592  [OK: 歯先が尖らない]
  undercut limit z   = 11.968085  [OK: 切下げなし]
[pair]
  center distance a  = 61.125110 (standard 60.000000)
  radial gap (1→2)   = 0.500000  [OK]
  radial gap (2→1)   = 0.500000  [OK]
  L_max              = 0.500000
  length of action   = 8.695714
  contact ratio ε    = 1.472786  [OK: 接触が途切れない]
  fillet interference: gear1 OK, gear2 OK
  transmission ratio = 2.000000 : 1
  working α_w        = 22.721087° (a_w = 61.125110, Δy = 0.037445)
```
-/

set_option linter.style.longLine false

namespace GearCadVerifiedAngleShift

open GearMesh2D GearProfile

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def α : ℝ := Real.pi * 20.000000 / 180

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_pos : 0 < α := by unfold α; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_lt : α < Real.pi / 2 := by unfold α; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_lo : (0.349065 : ℝ) ≤ α := by unfold α; linarith [Real.pi_gt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_hi : α ≤ (0.349066 : ℝ) := by unfold α; linarith [Real.pi_lt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_sq_hi : α ^ 2 ≤ (0.121848 : ℝ) :=
  calc α ^ 2 = α * α := by ring
    _ ≤ (0.349066 : ℝ) * (0.349066 : ℝ) := mul_le_mul hα_hi hα_hi hα_pos.le (by norm_num)
    _ ≤ (0.121848 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_sq_lo : (0.121846 : ℝ) ≤ α ^ 2 :=
  calc (0.121846 : ℝ) ≤ (0.349065 : ℝ) * (0.349065 : ℝ) := by norm_num
    _ ≤ α * α := mul_le_mul hα_lo hα_lo (by norm_num) hα_pos.le
    _ = α ^ 2 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_cube_hi : α ^ 3 ≤ (0.042533 : ℝ) :=
  calc α ^ 3 = α ^ 2 * α := by ring
    _ ≤ (0.121848 : ℝ) * (0.349066 : ℝ) :=
      mul_le_mul hα_sq_hi hα_hi hα_pos.le (by norm_num)
    _ ≤ (0.042533 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_cube_lo : (0.042532 : ℝ) ≤ α ^ 3 :=
  calc (0.042532 : ℝ) ≤ (0.121846 : ℝ) * (0.349065 : ℝ) := by norm_num
    _ ≤ α ^ 2 * α := mul_le_mul hα_sq_lo hα_lo (by norm_num) (sq_nonneg α)
    _ = α ^ 3 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_four_hi : α ^ 4 ≤ (0.014847 : ℝ) :=
  calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
    _ ≤ (0.121848 : ℝ) * (0.121848 : ℝ) :=
      mul_le_mul hα_sq_hi hα_sq_hi (sq_nonneg α) (by norm_num)
    _ ≤ (0.014847 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_four_lo : (0.014846 : ℝ) ≤ α ^ 4 :=
  calc (0.014846 : ℝ) ≤ (0.121846 : ℝ) * (0.121846 : ℝ) := by norm_num
    _ ≤ α ^ 2 * α ^ 2 :=
      mul_le_mul hα_sq_lo hα_sq_lo (by norm_num) (sq_nonneg α)
    _ = α ^ 4 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_five_hi : α ^ 5 ≤ (0.005183 : ℝ) :=
  calc α ^ 5 = α ^ 4 * α := by ring
    _ ≤ (0.014847 : ℝ) * (0.349066 : ℝ) :=
      mul_le_mul hα_four_hi hα_hi hα_pos.le (by norm_num)
    _ ≤ (0.005183 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_five_lo : (0.005182 : ℝ) ≤ α ^ 5 :=
  calc (0.005182 : ℝ) ≤ (0.014846 : ℝ) * (0.349065 : ℝ) := by norm_num
    _ ≤ α ^ 4 * α :=
      mul_le_mul hα_four_lo hα_lo (by norm_num) (by positivity)
    _ = α ^ 5 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_six_hi : α ^ 6 ≤ (0.001810 : ℝ) :=
  calc α ^ 6 = α ^ 4 * α ^ 2 := by ring
    _ ≤ (0.014847 : ℝ) * (0.121848 : ℝ) :=
      mul_le_mul hα_four_hi hα_sq_hi (sq_nonneg α) (by norm_num)
    _ ≤ (0.001810 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_six_lo : (0.001808 : ℝ) ≤ α ^ 6 :=
  calc (0.001808 : ℝ) ≤ (0.014846 : ℝ) * (0.121846 : ℝ) := by norm_num
    _ ≤ α ^ 4 * α ^ 2 :=
      mul_le_mul hα_four_lo hα_sq_lo (by norm_num) (by positivity)
    _ = α ^ 6 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_seven_hi : α ^ 7 ≤ (0.000632 : ℝ) :=
  calc α ^ 7 = α ^ 6 * α := by ring
    _ ≤ (0.001810 : ℝ) * (0.349066 : ℝ) :=
      mul_le_mul hα_six_hi hα_hi hα_pos.le (by norm_num)
    _ ≤ (0.000632 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_eight_hi : α ^ 8 ≤ (0.000221 : ℝ) :=
  calc α ^ 8 = α ^ 4 * α ^ 4 := by ring
    _ ≤ (0.014847 : ℝ) * (0.014847 : ℝ) :=
      mul_le_mul hα_four_hi hα_four_hi (by positivity) (by norm_num)
    _ ≤ (0.000221 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_sin_lo : (0.342019 : ℝ) ≤ Real.sin α := by
  linarith [sin_ge_septic hα_pos.le, hα_lo, hα_cube_hi, hα_five_lo,
    hα_seven_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_sin_hi : Real.sin α ≤ (0.342021 : ℝ) := by
  linarith [sin_le_quintic hα_pos.le, hα_hi, hα_cube_lo, hα_five_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_cos_lo : (0.939692 : ℝ) ≤ Real.cos α := by
  linarith [cos_ge_sextic hα_pos.le, hα_sq_hi, hα_four_lo, hα_six_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_cos_hi : Real.cos α ≤ (0.939694 : ℝ) := by
  linarith [cos_le_octic hα_pos.le, hα_sq_lo, hα_four_hi, hα_six_lo,
    hα_eight_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_tan_lo : (0.363968 : ℝ) ≤ Real.tan α :=
  le_trans (by norm_num) (le_tan_of_angle_bounds (S := 0.342019) (C := 0.939694)
    hα_pos.le hα_lt (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi)

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_tan_hi : Real.tan α ≤ (0.363972 : ℝ) :=
  le_trans (tan_le_of_angle_bounds (U := 0.342021) (D := 0.939692)
    hα_pos.le hα_lt hα_sin_hi (by norm_num) hα_cos_lo) (by norm_num)

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_inv_lo : (0.014902 : ℝ) ≤ involuteFunction α := by
  unfold involuteFunction
  linarith [hα_tan_lo, hα_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hα_inv_hi : involuteFunction α ≤ (0.014908 : ℝ) := by
  unfold involuteFunction
  linarith [hα_tan_hi, hα_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hm : (0 : ℝ) < 2.000000 := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hz₁ : 0 < 20 := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hz₂ : 0 < 40 := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def g₁ : GearProfile := mkStandard 2.000000 20 α hm hz₁ hα_pos hα_lt

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def g₂ : GearProfile := mkStandard 2.000000 40 α hm hz₂ hα_pos hα_lt

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def g₁' : GearProfile :=
  g₁.withProfileShift (0.300000 : ℝ) (by norm_num [g₁])

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def g₂' : GearProfile :=
  g₂.withProfileShift (0.300000 : ℝ) (by norm_num [g₂])

open GearMesh2D GearMesh2D.GearProfile in
theorem hshift_sum : g₁'.profileShift + g₂'.profileShift = (0.600000 : ℝ) := by
  norm_num [g₁', g₂']

open GearMesh2D GearMesh2D.GearProfile in
theorem hteeth_sum : ((g₁'.teeth : ℕ) : ℝ) + ((g₂'.teeth : ℕ) : ℝ) =
    60 := by norm_num [g₁', g₂', g₁, g₂]

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def T₁ : GearProfile := g₁.withToothThinning (0.000000 : ℝ)

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def T₂ : GearProfile := g₂.withToothThinning (0.000000 : ℝ)

open GearMesh2D GearMesh2D.GearProfile in
theorem hrb₁ : baseRadius g₁' = 2.000000 * (20 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, g₁', g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hra₁ : addendumRadius g₁' = 2.000000 * (20 : ℝ) / 2 + 2.000000 * (1 + (0.300000 : ℝ)) := by
  norm_num [addendumRadius, pitchRadius, g₁', g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hrb₂ : baseRadius g₂' = 2.000000 * (40 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, g₂', g₂]

open GearMesh2D GearMesh2D.GearProfile in
theorem hra₂ : addendumRadius g₂' = 2.000000 * (40 : ℝ) / 2 + 2.000000 * (1 + (0.300000 : ℝ)) := by
  norm_num [addendumRadius, pitchRadius, g₂', g₂]

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def β : ℝ := Real.pi * 22.725000 / 180

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_pos : 0 < β := by unfold β; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_lt : β < Real.pi / 2 := by unfold β; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_lo : (0.396625 : ℝ) ≤ β := by unfold β; linarith [Real.pi_gt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_hi : β ≤ (0.396627 : ℝ) := by unfold β; linarith [Real.pi_lt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_sq_hi : β ^ 2 ≤ (0.157313 : ℝ) :=
  calc β ^ 2 = β * β := by ring
    _ ≤ (0.396627 : ℝ) * (0.396627 : ℝ) := mul_le_mul hβ_hi hβ_hi hβ_pos.le (by norm_num)
    _ ≤ (0.157313 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_sq_lo : (0.157311 : ℝ) ≤ β ^ 2 :=
  calc (0.157311 : ℝ) ≤ (0.396625 : ℝ) * (0.396625 : ℝ) := by norm_num
    _ ≤ β * β := mul_le_mul hβ_lo hβ_lo (by norm_num) hβ_pos.le
    _ = β ^ 2 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_cube_hi : β ^ 3 ≤ (0.062395 : ℝ) :=
  calc β ^ 3 = β ^ 2 * β := by ring
    _ ≤ (0.157313 : ℝ) * (0.396627 : ℝ) :=
      mul_le_mul hβ_sq_hi hβ_hi hβ_pos.le (by norm_num)
    _ ≤ (0.062395 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_cube_lo : (0.062393 : ℝ) ≤ β ^ 3 :=
  calc (0.062393 : ℝ) ≤ (0.157311 : ℝ) * (0.396625 : ℝ) := by norm_num
    _ ≤ β ^ 2 * β := mul_le_mul hβ_sq_lo hβ_lo (by norm_num) (sq_nonneg β)
    _ = β ^ 3 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_four_hi : β ^ 4 ≤ (0.024748 : ℝ) :=
  calc β ^ 4 = β ^ 2 * β ^ 2 := by ring
    _ ≤ (0.157313 : ℝ) * (0.157313 : ℝ) :=
      mul_le_mul hβ_sq_hi hβ_sq_hi (sq_nonneg β) (by norm_num)
    _ ≤ (0.024748 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_four_lo : (0.024746 : ℝ) ≤ β ^ 4 :=
  calc (0.024746 : ℝ) ≤ (0.157311 : ℝ) * (0.157311 : ℝ) := by norm_num
    _ ≤ β ^ 2 * β ^ 2 :=
      mul_le_mul hβ_sq_lo hβ_sq_lo (by norm_num) (sq_nonneg β)
    _ = β ^ 4 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_five_hi : β ^ 5 ≤ (0.009816 : ℝ) :=
  calc β ^ 5 = β ^ 4 * β := by ring
    _ ≤ (0.024748 : ℝ) * (0.396627 : ℝ) :=
      mul_le_mul hβ_four_hi hβ_hi hβ_pos.le (by norm_num)
    _ ≤ (0.009816 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_five_lo : (0.009814 : ℝ) ≤ β ^ 5 :=
  calc (0.009814 : ℝ) ≤ (0.024746 : ℝ) * (0.396625 : ℝ) := by norm_num
    _ ≤ β ^ 4 * β :=
      mul_le_mul hβ_four_lo hβ_lo (by norm_num) (by positivity)
    _ = β ^ 5 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_six_hi : β ^ 6 ≤ (0.003894 : ℝ) :=
  calc β ^ 6 = β ^ 4 * β ^ 2 := by ring
    _ ≤ (0.024748 : ℝ) * (0.157313 : ℝ) :=
      mul_le_mul hβ_four_hi hβ_sq_hi (sq_nonneg β) (by norm_num)
    _ ≤ (0.003894 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_six_lo : (0.003892 : ℝ) ≤ β ^ 6 :=
  calc (0.003892 : ℝ) ≤ (0.024746 : ℝ) * (0.157311 : ℝ) := by norm_num
    _ ≤ β ^ 4 * β ^ 2 :=
      mul_le_mul hβ_four_lo hβ_sq_lo (by norm_num) (by positivity)
    _ = β ^ 6 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_seven_hi : β ^ 7 ≤ (0.001545 : ℝ) :=
  calc β ^ 7 = β ^ 6 * β := by ring
    _ ≤ (0.003894 : ℝ) * (0.396627 : ℝ) :=
      mul_le_mul hβ_six_hi hβ_hi hβ_pos.le (by norm_num)
    _ ≤ (0.001545 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_eight_hi : β ^ 8 ≤ (0.000613 : ℝ) :=
  calc β ^ 8 = β ^ 4 * β ^ 4 := by ring
    _ ≤ (0.024748 : ℝ) * (0.024748 : ℝ) :=
      mul_le_mul hβ_four_hi hβ_four_hi (by positivity) (by norm_num)
    _ ≤ (0.000613 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_sin_lo : (0.386307 : ℝ) ≤ Real.sin β := by
  linarith [sin_ge_septic hβ_pos.le, hβ_lo, hβ_cube_hi, hβ_five_lo,
    hβ_seven_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_sin_hi : Real.sin β ≤ (0.386310 : ℝ) := by
  linarith [sin_le_quintic hβ_pos.le, hβ_hi, hβ_cube_lo, hβ_five_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_cos_lo : (0.922369 : ℝ) ≤ Real.cos β := by
  linarith [cos_ge_sextic hβ_pos.le, hβ_sq_hi, hβ_four_lo, hβ_six_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_cos_hi : Real.cos β ≤ (0.922371 : ℝ) := by
  linarith [cos_le_octic hβ_pos.le, hβ_sq_lo, hβ_four_hi, hβ_six_lo,
    hβ_eight_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_tan_lo : (0.418819 : ℝ) ≤ Real.tan β :=
  le_trans (by norm_num) (le_tan_of_angle_bounds (S := 0.386307) (C := 0.922371)
    hβ_pos.le hβ_lt (by norm_num) hβ_sin_lo (by norm_num) hβ_cos_hi)

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_tan_hi : Real.tan β ≤ (0.418824 : ℝ) :=
  le_trans (tan_le_of_angle_bounds (U := 0.386310) (D := 0.922369)
    hβ_pos.le hβ_lt hβ_sin_hi (by norm_num) hβ_cos_lo) (by norm_num)

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_inv_lo : (0.022191 : ℝ) ≤ involuteFunction β := by
  unfold involuteFunction
  linarith [hβ_tan_lo, hβ_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hβ_inv_hi : involuteFunction β ≤ (0.022199 : ℝ) := by
  unfold involuteFunction
  linarith [hβ_tan_hi, hβ_lo]

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def γ : ℝ := Real.pi * 22.718000 / 180

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_pos : 0 < γ := by unfold γ; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_lt : γ < Real.pi / 2 := by unfold γ; linarith [Real.pi_pos]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_lo : (0.396503 : ℝ) ≤ γ := by unfold γ; linarith [Real.pi_gt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_hi : γ ≤ (0.396504 : ℝ) := by unfold γ; linarith [Real.pi_lt_d6]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_sq_hi : γ ^ 2 ≤ (0.157216 : ℝ) :=
  calc γ ^ 2 = γ * γ := by ring
    _ ≤ (0.396504 : ℝ) * (0.396504 : ℝ) := mul_le_mul hγ_hi hγ_hi hγ_pos.le (by norm_num)
    _ ≤ (0.157216 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_sq_lo : (0.157214 : ℝ) ≤ γ ^ 2 :=
  calc (0.157214 : ℝ) ≤ (0.396503 : ℝ) * (0.396503 : ℝ) := by norm_num
    _ ≤ γ * γ := mul_le_mul hγ_lo hγ_lo (by norm_num) hγ_pos.le
    _ = γ ^ 2 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_cube_hi : γ ^ 3 ≤ (0.062337 : ℝ) :=
  calc γ ^ 3 = γ ^ 2 * γ := by ring
    _ ≤ (0.157216 : ℝ) * (0.396504 : ℝ) :=
      mul_le_mul hγ_sq_hi hγ_hi hγ_pos.le (by norm_num)
    _ ≤ (0.062337 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_cube_lo : (0.062335 : ℝ) ≤ γ ^ 3 :=
  calc (0.062335 : ℝ) ≤ (0.157214 : ℝ) * (0.396503 : ℝ) := by norm_num
    _ ≤ γ ^ 2 * γ := mul_le_mul hγ_sq_lo hγ_lo (by norm_num) (sq_nonneg γ)
    _ = γ ^ 3 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_four_hi : γ ^ 4 ≤ (0.024717 : ℝ) :=
  calc γ ^ 4 = γ ^ 2 * γ ^ 2 := by ring
    _ ≤ (0.157216 : ℝ) * (0.157216 : ℝ) :=
      mul_le_mul hγ_sq_hi hγ_sq_hi (sq_nonneg γ) (by norm_num)
    _ ≤ (0.024717 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_four_lo : (0.024716 : ℝ) ≤ γ ^ 4 :=
  calc (0.024716 : ℝ) ≤ (0.157214 : ℝ) * (0.157214 : ℝ) := by norm_num
    _ ≤ γ ^ 2 * γ ^ 2 :=
      mul_le_mul hγ_sq_lo hγ_sq_lo (by norm_num) (sq_nonneg γ)
    _ = γ ^ 4 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_five_hi : γ ^ 5 ≤ (0.009801 : ℝ) :=
  calc γ ^ 5 = γ ^ 4 * γ := by ring
    _ ≤ (0.024717 : ℝ) * (0.396504 : ℝ) :=
      mul_le_mul hγ_four_hi hγ_hi hγ_pos.le (by norm_num)
    _ ≤ (0.009801 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_five_lo : (0.009799 : ℝ) ≤ γ ^ 5 :=
  calc (0.009799 : ℝ) ≤ (0.024716 : ℝ) * (0.396503 : ℝ) := by norm_num
    _ ≤ γ ^ 4 * γ :=
      mul_le_mul hγ_four_lo hγ_lo (by norm_num) (by positivity)
    _ = γ ^ 5 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_six_hi : γ ^ 6 ≤ (0.003886 : ℝ) :=
  calc γ ^ 6 = γ ^ 4 * γ ^ 2 := by ring
    _ ≤ (0.024717 : ℝ) * (0.157216 : ℝ) :=
      mul_le_mul hγ_four_hi hγ_sq_hi (sq_nonneg γ) (by norm_num)
    _ ≤ (0.003886 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_six_lo : (0.003885 : ℝ) ≤ γ ^ 6 :=
  calc (0.003885 : ℝ) ≤ (0.024716 : ℝ) * (0.157214 : ℝ) := by norm_num
    _ ≤ γ ^ 4 * γ ^ 2 :=
      mul_le_mul hγ_four_lo hγ_sq_lo (by norm_num) (by positivity)
    _ = γ ^ 6 := by ring

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_seven_hi : γ ^ 7 ≤ (0.001541 : ℝ) :=
  calc γ ^ 7 = γ ^ 6 * γ := by ring
    _ ≤ (0.003886 : ℝ) * (0.396504 : ℝ) :=
      mul_le_mul hγ_six_hi hγ_hi hγ_pos.le (by norm_num)
    _ ≤ (0.001541 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_eight_hi : γ ^ 8 ≤ (0.000611 : ℝ) :=
  calc γ ^ 8 = γ ^ 4 * γ ^ 4 := by ring
    _ ≤ (0.024717 : ℝ) * (0.024717 : ℝ) :=
      mul_le_mul hγ_four_hi hγ_four_hi (by positivity) (by norm_num)
    _ ≤ (0.000611 : ℝ) := by norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_sin_lo : (0.386194 : ℝ) ≤ Real.sin γ := by
  linarith [sin_ge_septic hγ_pos.le, hγ_lo, hγ_cube_hi, hγ_five_lo,
    hγ_seven_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_sin_hi : Real.sin γ ≤ (0.386197 : ℝ) := by
  linarith [sin_le_quintic hγ_pos.le, hγ_hi, hγ_cube_lo, hγ_five_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_cos_lo : (0.922416 : ℝ) ≤ Real.cos γ := by
  linarith [cos_ge_sextic hγ_pos.le, hγ_sq_hi, hγ_four_lo, hγ_six_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_cos_hi : Real.cos γ ≤ (0.922418 : ℝ) := by
  linarith [cos_le_octic hγ_pos.le, hγ_sq_lo, hγ_four_hi, hγ_six_lo,
    hγ_eight_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_tan_lo : (0.418675 : ℝ) ≤ Real.tan γ :=
  le_trans (by norm_num) (le_tan_of_angle_bounds (S := 0.386194) (C := 0.922418)
    hγ_pos.le hγ_lt (by norm_num) hγ_sin_lo (by norm_num) hγ_cos_hi)

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_tan_hi : Real.tan γ ≤ (0.418680 : ℝ) :=
  le_trans (tan_le_of_angle_bounds (U := 0.386197) (D := 0.922416)
    hγ_pos.le hγ_lt hγ_sin_hi (by norm_num) hγ_cos_lo) (by norm_num)

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_inv_lo : (0.022170 : ℝ) ≤ involuteFunction γ := by
  unfold involuteFunction
  linarith [hγ_tan_lo, hγ_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hγ_inv_hi : involuteFunction γ ≤ (0.022178 : ℝ) := by
  unfold involuteFunction
  linarith [hγ_tan_hi, hγ_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hαw_exists : ∃ αw, IsWorkingPressureAngle g₁' g₂' αw ∧ αw ∈ Set.Icc 0 β := by
  have hαg : g₁'.pressureAngle = α := rfl
  refine exists_workingPressureAngle' g₁' g₂' hβ_pos.le hβ_lt ?_ ?_
  · rw [hαg, hteeth_sum, hshift_sum]
    linarith [hα_inv_lo, hα_tan_lo]
  · rw [hαg, hteeth_sum, hshift_sum]
    linarith [hα_inv_hi, hα_tan_hi, hβ_inv_lo]

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def αw : ℝ := Classical.choose hαw_exists

open GearMesh2D GearMesh2D.GearProfile in
theorem hαw : IsWorkingPressureAngle g₁' g₂' αw := (Classical.choose_spec hαw_exists).1

open GearMesh2D GearMesh2D.GearProfile in
theorem hαw_ub : αw ≤ β := (Classical.choose_spec hαw_exists).2.2

open GearMesh2D GearMesh2D.GearProfile in
theorem hαw_lb : γ ≤ αw := by
  refine le_workingPressureAngle g₁' g₂' hαw ⟨hγ_pos.le, hγ_lt⟩ ?_
  have hαg : g₁'.pressureAngle = α := rfl
  rw [hαg, hteeth_sum, hshift_sum]
  linarith [hα_inv_lo, hα_tan_lo, hγ_inv_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hcosw_lo : (0.922369 : ℝ) ≤ Real.cos αw := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hαw.1.1
    (by linarith [hβ_lt, Real.pi_pos]) hαw_ub
  linarith [hβ_cos_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hcosw_hi : Real.cos αw ≤ (0.922418 : ℝ) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hγ_pos.le
    (by linarith [hαw.1.2, Real.pi_pos]) hαw_lb
  linarith [hγ_cos_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem ha₀ : standardCenterDistance g₁' g₂' = (60.000000 : ℝ) := by
  norm_num [standardCenterDistance, g₁', g₂', g₁, g₂]

open GearMesh2D GearMesh2D.GearProfile in
theorem haw_lo : (61.123612 : ℝ) ≤ workingCenterDistance g₁' g₂' αw := by
  refine le_workingCenterDistance_of_bounds g₁' g₂' hαw (by rw [ha₀]; norm_num)
    (by norm_num) hα_cos_lo (by norm_num) hcosw_hi ?_
  rw [ha₀]; norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem haw_hi : workingCenterDistance g₁' g₂' αw ≤ (61.126990 : ℝ) := by
  refine workingCenterDistance_le_of_bounds g₁' g₂' (by rw [ha₀]; norm_num)
    hα_cos_hi (by norm_num) hcosw_lo ?_
  rw [ha₀]; norm_num

open GearMesh2D GearMesh2D.GearProfile in
theorem hΔy_lo : (0.036505 : ℝ) ≤ addendumShorteningFactor g₁' g₂' αw := by
  have hm : g₁'.module = (2.000000 : ℝ) := rfl
  unfold addendumShorteningFactor centerDistanceIncrement
  rw [hshift_sum, ha₀, hm]
  linarith [haw_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hΔy_hi : addendumShorteningFactor g₁' g₂' αw ≤ (0.038194 : ℝ) := by
  have hm : g₁'.module = (2.000000 : ℝ) := rfl
  unfold addendumShorteningFactor centerDistanceIncrement
  rw [hshift_sum, ha₀, hm]
  linarith [haw_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hk₁ : g₁'.dedendumOffset - g₁'.addendumOffset <
    g₁'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw) := by
  have h := hΔy_hi
  have hm : (0 : ℝ) < g₁'.module := g₁'.module_pos
  change (0 : ℝ) - 0 < g₁'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw)
  nlinarith [h, hm]

open GearMesh2D GearMesh2D.GearProfile in
theorem hk₂ : g₂'.dedendumOffset - g₂'.addendumOffset <
    g₂'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw) := by
  have h := hΔy_hi
  have hm : (0 : ℝ) < g₂'.module := g₂'.module_pos
  change (0 : ℝ) - 0 < g₂'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw)
  nlinarith [h, hm]

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def G₁ : GearProfile :=
  g₁'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₁
    (by have h := hΔy_hi
        have hm : g₁'.module = (2.000000 : ℝ) := rfl
        have hx : g₁'.profileShift = 0.300000 := rfl
        have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
        rw [hm, hx, ho]; linarith)

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def G₂ : GearProfile :=
  g₂'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₂
    (by have h := hΔy_hi
        have hm : g₂'.module = (2.000000 : ℝ) := rfl
        have hx : g₂'.profileShift = (0.300000 : ℝ) := rfl
        have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
        rw [hm, hx, ho]; linarith)

open GearMesh2D GearMesh2D.GearProfile in
theorem hRb₁ : baseRadius G₁ = 2.000000 * (20 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, G₁, g₁', g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRb₂ : baseRadius G₂ = 2.000000 * (40 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, G₂, g₂', g₂]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₁ : addendumRadius G₁ = 2.000000 * (20 : ℝ) / 2
    + 2.000000 * (1 + (0.300000 : ℝ)) - 2.000000 * (0.600000 : ℝ)
    + (workingCenterDistance g₁' g₂' αw - (60.000000 : ℝ)) := by
  rw [show G₁ = g₁'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₁
      (by have h := hΔy_hi
          have hm : g₁'.module = (2.000000 : ℝ) := rfl
          have hx : g₁'.profileShift = 0.300000 := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith) from rfl,
    addendumRadius_withAddendumShortening g₁' g₂' g₁' αw hk₁ rfl rfl _, ha₀, hshift_sum]
  norm_num [pitchRadius, g₁', g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₂ : addendumRadius G₂ = 2.000000 * (40 : ℝ) / 2
    + 2.000000 * (1 + (0.300000 : ℝ)) - 2.000000 * (0.600000 : ℝ)
    + (workingCenterDistance g₁' g₂' αw - (60.000000 : ℝ)) := by
  rw [show G₂ = g₂'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₂
      (by have h := hΔy_hi
          have hm : g₂'.module = (2.000000 : ℝ) := rfl
          have hx : g₂'.profileShift = (0.300000 : ℝ) := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith) from rfl,
    addendumRadius_withAddendumShortening g₁' g₂' g₂' αw hk₂ rfl rfl _, ha₀, hshift_sum]
  norm_num [pitchRadius, g₂', g₂]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₁_lo : (22.523612 : ℝ) ≤ addendumRadius G₁ := by
  rw [hRa₁]; linarith [haw_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₁_hi : addendumRadius G₁ ≤ (22.526990 : ℝ) := by
  rw [hRa₁]; linarith [haw_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₂_lo : (42.523612 : ℝ) ≤ addendumRadius G₂ := by
  rw [hRa₂]; linarith [haw_lo]

open GearMesh2D GearMesh2D.GearProfile in
theorem hRa₂_hi : addendumRadius G₂ ≤ (42.526990 : ℝ) := by
  rw [hRa₂]; linarith [haw_hi]

open GearMesh2D GearMesh2D.GearProfile in
theorem haw_G : workingCenterDistance G₁ G₂ αw = workingCenterDistance g₁' g₂' αw := rfl

-- 同一モジュール: `m₁ = m₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_sameModule : g₁.module = g₂.module := rfl

-- 同一圧力角: `α₁ = α₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_samePressureAngle : g₁.pressureAngle = g₂.pressureAngle := rfl

-- 切下げ限界の歯数（歯車 ₁）: `17 ≤ z₁`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_teeth₁ : 17 ≤ g₁.teeth := by norm_num [g₁]

-- 切下げ限界の歯数（歯車 ₂）: `17 ≤ z₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_teeth₂ : 17 ≤ g₂.teeth := by norm_num [g₂]

-- 作用圧力角の存在: `∃ α_w ∈ [0, β], inv α_w = inv α + 2Σx tanα/Σz`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_workingPressureAngle :
    ∃ αw, IsWorkingPressureAngle g₁' g₂' αw ∧ αw ∈ Set.Icc 0 β := hαw_exists

-- 作用中心距離: `a_w の上下界`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_workingCenterDistance :
    (61.123612 : ℝ) ≤ workingCenterDistance g₁' g₂' αw ∧
      workingCenterDistance g₁' g₂' αw ≤ (61.126990 : ℝ) := ⟨haw_lo, haw_hi⟩

-- 頂隙（角度転位）: `頂隙 = 0.25 m`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_radialGap_shifted :
    radialGap G₁ G₂ (workingCenterDistance G₁ G₂ αw) = 0.25 * (2.000000 : ℝ) := by
  have hpair : ShiftedPair G₁ G₂ αw :=
    shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hαw hk₁ hk₂
      (by have h := hΔy_hi
          have hm : g₁'.module = (2.000000 : ℝ) := rfl
          have hx : g₁'.profileShift = 0.300000 := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
      (by have h := hΔy_hi
          have hm : g₂'.module = (2.000000 : ℝ) := rfl
          have hx : g₂'.profileShift = (0.300000 : ℝ) := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
  rw [radialGap_shifted G₁ G₂ αw hpair rfl rfl]
  norm_num [G₁, g₁', g₁]

-- 半径方向の非干渉（角度転位）: `NoRadialInterference g₁ g₂ a_w`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_meshes_shifted :
    NoRadialInterference G₁ G₂ (workingCenterDistance G₁ G₂ αw) :=
  noRadialInterference_shifted G₁ G₂ αw
    (shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hαw hk₁ hk₂
      (by have h := hΔy_hi
          have hm : g₁'.module = (2.000000 : ℝ) := rfl
          have hx : g₁'.profileShift = 0.300000 := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
      (by have h := hΔy_hi
          have hm : g₂'.module = (2.000000 : ℝ) := rfl
          have hx : g₂'.profileShift = (0.300000 : ℝ) := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)) rfl rfl rfl rfl

-- 実用圧力角: `3/4 ≤ cos α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_cos : (3 : ℝ) / 4 ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  nlinarith [hα_hi, hα_pos.le]

-- 閉曲線歯廓（歯車 ₁）: `ClosedToothHypotheses G₁`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_closedTooth₁ : ClosedToothHypotheses G₁ := by
  refine ClosedToothHypotheses.of_standard G₁ rfl (by norm_num [G₁, g₁', g₁])
    verified_cos (by norm_num [G₁, g₁', g₁]) ?_ ?_
  · change (0 : ℝ) ≤ addendumShorteningFactor g₁' g₂' αw
    linarith [hΔy_lo]
  · change addendumShorteningFactor g₁' g₂' αw ≤ 1 + (0.300000 : ℝ)
    linarith [hΔy_hi]

-- 閉曲線歯廓（歯車 ₂）: `ClosedToothHypotheses G₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_closedTooth₂ : ClosedToothHypotheses G₂ := by
  refine ClosedToothHypotheses.of_standard G₂ rfl (by norm_num [G₂, g₂', g₂])
    verified_cos (by norm_num [G₂, g₂', g₂]) ?_ ?_
  · change (0 : ℝ) ≤ addendumShorteningFactor g₁' g₂' αw
    linarith [hΔy_lo]
  · change addendumShorteningFactor g₁' g₂' αw ≤ 1 + (0.300000 : ℝ)
    linarith [hΔy_hi]

-- 切下げなし（歯車 ₁）: `2(1 - x₁) ≤ z₁ sin²α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noUndercut₁ : NoUndercut G₁ := by
  refine noUndercut_of_bounds G₁ (S := 0.342019) (Z := 20)
    (by norm_num [G₁, g₁', g₁]) (by norm_num) (by norm_num) ?_ (by norm_num [G₁, g₁', g₁])
  exact hα_sin_lo

-- 切下げなし（歯車 ₂）: `2(1 - x₂) ≤ z₂ sin²α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noUndercut₂ : NoUndercut G₂ := by
  refine noUndercut_of_bounds G₂ (S := 0.342019) (Z := 40)
    (by norm_num [G₂, g₂', g₂]) (by norm_num) (by norm_num) ?_ (by norm_num [G₂, g₂', g₂])
  exact hα_sin_lo

-- 歯先が尖らない（歯車 ₁）: `0 < ψ_a₁`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_tipNotPointed₁ : ToothTipNotPointed G₁ := by
  refine toothTipNotPointed_of_bounds_shift' G₁ (T := 0.660856) (B := 0.104361) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)
  · refine involuteTMax_le_of_sq_le G₁ (by norm_num) ?_
    · have hsq : addendumRadius G₁ ^ 2 ≤ (22.526990 : ℝ) ^ 2 := by
        nlinarith [hRa₁_hi, hRa₁_lo]
      rw [hRb₁]
      nlinarith [hsq, hα_cos_lo, sq_nonneg (Real.cos α - (0.939692 : ℝ))]
  · refine le_toothHalfAngle_of_bounds G₁ (P := 3.141592) (S := 0.342019) (C := 0.939694)
      (A := 0.349066) (Z := 20) (X := 0.010919) (Y := 0) (by norm_num [G₁, g₁', g₁]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      (le_profileShiftAngle_of_nonneg G₁ (Z := 20) (T := 0.363968)
      (by norm_num [G₁, g₁', g₁]) (by norm_num) (by norm_num [G₁, g₁', g₁]) hα_tan_lo
      (by norm_num [G₁, g₁', g₁])) (by norm_num [toothThinningAngle, G₁, g₁', g₁]) (by norm_num)

-- 歯先が尖らない（歯車 ₂）: `0 < ψ_a₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_tipNotPointed₂ : ToothTipNotPointed G₂ := by
  refine toothTipNotPointed_of_bounds_shift' G₂ (T := 0.529230) (B := 0.059631) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)
  · refine involuteTMax_le_of_sq_le G₂ (by norm_num) ?_
    · have hsq : addendumRadius G₂ ^ 2 ≤ (42.526990 : ℝ) ^ 2 := by
        nlinarith [hRa₂_hi, hRa₂_lo]
      rw [hRb₂]
      nlinarith [hsq, hα_cos_lo, sq_nonneg (Real.cos α - (0.939692 : ℝ))]
  · refine le_toothHalfAngle_of_bounds G₂ (P := 3.141592) (S := 0.342019) (C := 0.939694)
      (A := 0.349066) (Z := 40) (X := 0.005459) (Y := 0) (by norm_num [G₂, g₂', g₂]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      (le_profileShiftAngle_of_nonneg G₂ (Z := 40) (T := 0.363968)
      (by norm_num [G₂, g₂', g₂]) (by norm_num) (by norm_num [G₂, g₂', g₂]) hα_tan_lo
      (by norm_num [G₂, g₂', g₂])) (by norm_num [toothThinningAngle, G₂, g₂', g₂]) (by norm_num)

-- かみあい率: `1 ≤ ε`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_contactRatio :
    1 ≤ contactRatio G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw := by
  rw [haw_G]
  refine one_le_contactRatio_of_bounds' G₁ G₂ (workingCenterDistance g₁' g₂' αw) αw
    (A₁ := 12.413829) (A₂ := 19.885116)
    (P := 5.904273) (S := 0.386310) (AH := 61.126990)
    ?_ ?_ ?_ (by norm_num) (by linarith [haw_lo]) haw_hi ?_ (by norm_num)
  · refine le_approachLength_of_le_sq G₁ (by norm_num) ?_
    have hsq : (22.523612 : ℝ) ^ 2 ≤ addendumRadius G₁ ^ 2 := by
      nlinarith [hRa₁_lo]
    rw [hRb₁]
    nlinarith [hsq, hα_cos_hi, hα_cos_lo]
  · refine le_approachLength_of_le_sq G₂ (by norm_num) ?_
    have hsq : (42.523612 : ℝ) ^ 2 ≤ addendumRadius G₂ ^ 2 := by
      nlinarith [hRa₂_lo]
    rw [hRb₂]
    nlinarith [hsq, hα_cos_hi, hα_cos_lo]
  · exact le_trans (sin_le_sin_of_le_of_le_pi_div_two hαw.1.1 hαw_ub hβ_lt.le) hβ_sin_hi
  · exact basePitch_le_of_bounds G₁ (Q := 3.141593) (C := 0.939694)
      (by linarith [Real.pi_lt_d6]) hα_cos_hi (by norm_num) G₁.module_pos
      (by norm_num [G₁, g₁', g₁])

-- トロコイド干渉なし（角度転位）: `接触はフォーム円の外側`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noFilletInterference :
    NoFilletInterference G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw ∧
      NoFilletInterference G₂ G₁ (workingCenterDistance G₁ G₂ αw) αw := by
  have hsw : (0.386194 : ℝ) ≤ Real.sin αw :=
    le_trans hγ_sin_lo (sin_le_sin_of_le_of_le_pi_div_two hγ_pos.le hαw_lb hαw.1.2.le)
  have hαU : G₂.pressureAngle = α := rfl
  rw [haw_G]
  constructor
  · refine noFilletInterference_of_bounds' G₁ G₂ (workingCenterDistance g₁' g₂' αw) αw
      (A₂ := 19.892491) (F₁ := 2.747105)
      (S := 0.386194) (AL := 61.123612)
      ?_ ?_ hsw (by norm_num) haw_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le G₂ (by norm_num) ?_
      have hsq : addendumRadius G₂ ^ 2 ≤ (42.526990 : ℝ) ^ 2 := by
        nlinarith [hRa₂_hi, hRa₂_lo]
      rw [hRb₂]
      nlinarith [hsq, hα_cos_lo]
    · exact formPos_le_of_bounds G₁ (SH := 0.342021) hα_sin_hi
        (by norm_num [G₁, g₁', g₁]) (by norm_num [pitchRadius, G₁, g₁', g₁])
  · refine noFilletInterference_of_bounds' G₂ G₁ (workingCenterDistance g₁' g₂' αw) αw
      (A₂ := 12.420019) (F₁ := 9.587525)
      (S := 0.386194) (AL := 61.123612)
      ?_ ?_ hsw (by norm_num) haw_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le G₁ (by norm_num) ?_
      have hsq : addendumRadius G₁ ^ 2 ≤ (22.526990 : ℝ) ^ 2 := by
        nlinarith [hRa₁_hi, hRa₁_lo]
      rw [hRb₁]
      nlinarith [hsq, hα_cos_lo]
    · refine formPos_le_of_bounds G₂ (SH := 0.342021) ?_
        (by norm_num [G₂, g₂', g₂]) (by norm_num [pitchRadius, G₂, g₂', g₂])
      rw [hαU]; exact hα_sin_hi

-- かみ合う（角度転位）: `Meshes G₁ G₂ a_w α_w`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_meshes_strong :
    Meshes G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw :=
  ⟨verified_meshes_shifted, verified_contactRatio⟩


end GearCadVerifiedAngleShift
