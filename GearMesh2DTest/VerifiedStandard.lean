/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearMesh2D

/-!
# gearcad verify が生成した検証ファイル（標準歯ペア（`x = 0`））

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
  profile shift x    = 0.000000
  pitch radius  r_p  = 20.000000
  base radius   r_b  = 18.793852
  tip radius    r_a  = 22.000000
  root radius   r_d  = 17.500000
  form radius        = 18.820057
  base pitch    p_b  = 5.904263
  tooth thickness    = 3.141593 (at pitch circle)
  t_max              = 0.608518
  tip half angle ψ_a = 0.031585 rad
  tip thickness      = 1.389760  [OK: 歯先が尖らない]
  undercut limit z   = 17.097264  [OK: 切下げなし]
[gear 2]
  module m           = 2.000000
  teeth z            = 40
  pressure angle α   = 20.000000°
  profile shift x    = 0.000000
  pitch radius  r_p  = 40.000000
  base radius   r_b  = 37.587705
  tip radius    r_a  = 42.000000
  root radius   r_d  = 37.500000
  form radius        = 38.395241
  base pitch    p_b  = 5.904263
  tooth thickness    = 3.141593 (at pitch circle)
  t_max              = 0.498551
  tip half angle ψ_a = 0.018111 rad
  tip thickness      = 1.521329  [OK: 歯先が尖らない]
  undercut limit z   = 17.097264  [OK: 切下げなし]
[pair]
  center distance a  = 60.000000 (standard 60.000000)
  radial gap (1→2)   = 0.500000  [OK]
  radial gap (2→1)   = 0.500000  [OK]
  L_max              = 0.500000
  length of action   = 9.654568
  contact ratio ε    = 1.635186  [OK: 接触が途切れない]
  fillet interference: gear1 OK, gear2 OK
  transmission ratio = 2.000000 : 1
  working α_w        = 20.000000° (a_w = 60.000000, Δy = 0.000000)
```
-/

set_option linter.style.longLine false

namespace GearCadVerifiedStandard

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
noncomputable def T₁ : GearProfile := g₁.withToothThinning (0.000000 : ℝ)

open GearMesh2D GearMesh2D.GearProfile in
noncomputable def T₂ : GearProfile := g₂.withToothThinning (0.000000 : ℝ)

open GearMesh2D GearMesh2D.GearProfile in
theorem hrb₁ : baseRadius g₁ = 2.000000 * (20 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, g₁, g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hra₁ : addendumRadius g₁ = 2.000000 * (20 : ℝ) / 2 + 2.000000 * (1 + (0.000000 : ℝ)) := by
  norm_num [addendumRadius, pitchRadius, g₁, g₁]

open GearMesh2D GearMesh2D.GearProfile in
theorem hrb₂ : baseRadius g₂ = 2.000000 * (40 : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, g₂, g₂]

open GearMesh2D GearMesh2D.GearProfile in
theorem hra₂ : addendumRadius g₂ = 2.000000 * (40 : ℝ) / 2 + 2.000000 * (1 + (-(0.000000 : ℝ))) := by
  norm_num [addendumRadius, pitchRadius, g₂, g₂]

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

-- 半径方向の非干渉: `NoRadialInterference g₁ g₂ a₀`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_meshes : NoRadialInterference g₁ g₂ (standardCenterDistance g₁ g₂) :=
  nominal_noRadialInterference_mkStandard hm hα_pos hα_lt hz₁ hz₂ (by norm_num) (by norm_num)

-- 臨界公差: `L_max = m/4`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_L_max : L_max g₁ g₂ = 2.000000 / 4 :=
  L_max_mkStandard hm hα_pos hα_lt hz₁ hz₂

-- 伝達比: `correctTransmission g₁ g₂ a₀`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_transmission :
    correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂) :=
  correctTransmission_mkStandard hm hα_pos hα_lt hz₁ hz₂ (by norm_num) (by norm_num)

-- 実用圧力角: `3/4 ≤ cos α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_cos : (3 : ℝ) / 4 ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  nlinarith [hα_hi, hα_pos.le]

-- 閉曲線歯廓（歯車 ₁）: `ClosedToothHypotheses g₁`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_closedTooth₁ : ClosedToothHypotheses g₁ :=
  closedToothHypotheses_mkStandard hm hα_pos hα_lt hz₁ (by norm_num) verified_cos

-- 閉曲線歯廓（歯車 ₂）: `ClosedToothHypotheses g₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_closedTooth₂ : ClosedToothHypotheses g₂ :=
  closedToothHypotheses_mkStandard hm hα_pos hα_lt hz₂ (by norm_num) verified_cos

-- 切下げなし（歯車 ₁）: `2(1 - x₁) ≤ z₁ sin²α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noUndercut₁ : NoUndercut g₁ :=
  noUndercut_mkStandard hm hα_pos hα_lt hz₁
    (by push_cast; nlinarith [hα_sin_lo, sq_nonneg (Real.sin α - (0.342019 : ℝ))])

-- 切下げなし（歯車 ₂）: `2(1 - x₂) ≤ z₂ sin²α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noUndercut₂ : NoUndercut g₂ :=
  noUndercut_mkStandard hm hα_pos hα_lt hz₂
    (by push_cast; nlinarith [hα_sin_lo, sq_nonneg (Real.sin α - (0.342019 : ℝ))])

-- 歯先が尖らない（歯車 ₁）: `0 < ψ_a₁`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_tipNotPointed₁ : ToothTipNotPointed g₁ := by
  refine toothTipNotPointed_of_bounds_shift' g₁ (T := 0.608520) (B := 0.093442) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)
  · refine involuteTMax_le_of_sq_le g₁ (by norm_num) ?_
    · rw [hrb₁, hra₁]; nlinarith [hα_cos_lo, sq_nonneg (Real.cos α - (0.939692 : ℝ))]
  · refine le_toothHalfAngle_of_bounds g₁ (P := 3.141592) (S := 0.342019) (C := 0.939694)
      (A := 0.349066) (Z := 20) (X := 0.000000) (Y := 0) (by norm_num [g₁, g₁]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      (by norm_num [profileShiftAngle, g₁, g₁]) (by norm_num [toothThinningAngle, g₁, g₁]) (by norm_num)

-- 歯先が尖らない（歯車 ₂）: `0 < ψ_a₂`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_tipNotPointed₂ : ToothTipNotPointed g₂ := by
  refine toothTipNotPointed_of_bounds_shift' g₂ (T := 0.498553) (B := 0.054172) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)
  · refine involuteTMax_le_of_sq_le g₂ (by norm_num) ?_
    · rw [hrb₂, hra₂]; nlinarith [hα_cos_lo, sq_nonneg (Real.cos α - (0.939692 : ℝ))]
  · refine le_toothHalfAngle_of_bounds g₂ (P := 3.141592) (S := 0.342019) (C := 0.939694)
      (A := 0.349066) (Z := 40) (X := 0.000000) (Y := 0) (by norm_num [g₂, g₂]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      (by norm_num [profileShiftAngle, g₂, g₂]) (by norm_num [toothThinningAngle, g₂, g₂]) (by norm_num)

-- かみあい率: `1 ≤ ε`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_contactRatio :
    1 ≤ contactRatio g₁ g₂ (standardCenterDistance g₁ g₂) α := by
  have hcd : standardCenterDistance g₁ g₂ = (60.000000 : ℝ) := by
    norm_num [standardCenterDistance, g₁, g₂, g₁, g₂]
  rw [hcd]
  refine one_le_contactRatio_of_bounds g₁ g₂ 60.000000 α
    (A₁ := 11.436348) (A₂ := 18.739271)
    (P := 5.904273) (S := 0.342021)
    ?_ ?_ hα_sin_hi (by norm_num) ?_ (by norm_num)
  · refine le_approachLength_of_le_sq g₁ (by norm_num) ?_
    rw [hrb₁, hra₁]; nlinarith [hα_cos_hi, hα_cos_lo]
  · refine le_approachLength_of_le_sq g₂ (by norm_num) ?_
    rw [hrb₂, hra₂]; nlinarith [hα_cos_hi, hα_cos_lo]
  · exact basePitch_le_of_bounds g₁ (Q := 3.141593) (C := 0.939694)
      (by linarith [Real.pi_lt_d6]) hα_cos_hi (by norm_num) g₁.module_pos
      (by norm_num [g₁, g₁])

-- トロコイド干渉なし: `接触はフォーム円の外側`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_noFilletInterference :
    NoFilletInterference g₁ g₂ (standardCenterDistance g₁ g₂) α ∧
      NoFilletInterference g₂ g₁ (standardCenterDistance g₁ g₂) α := by
  have hcd : standardCenterDistance g₁ g₂ = (60.000000 : ℝ) := by
    norm_num [standardCenterDistance, g₁, g₂, g₁, g₂]
  have hαU : g₂.pressureAngle = α := rfl
  rw [hcd]
  constructor
  · refine noFilletInterference_of_bounds g₁ g₂ 60.000000 α
      (A₂ := 18.739433) (F₁ := 0.992826)
      (S := 0.342019) ?_ ?_ hα_sin_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le g₂ (by norm_num) ?_
      rw [hrb₂, hra₂]; nlinarith [hα_cos_lo, hα_cos_hi]
    · exact formPos_le_of_bounds g₁ (SH := 0.342021) hα_sin_hi
        (by norm_num [g₁, g₁]) (by norm_num [pitchRadius, g₁, g₁])
  · refine noFilletInterference_of_bounds g₂ g₁ 60.000000 α
      (A₂ := 11.436415) (F₁ := 7.833246)
      (S := 0.342019) ?_ ?_ hα_sin_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le g₁ (by norm_num) ?_
      rw [hrb₁, hra₁]; nlinarith [hα_cos_lo, hα_cos_hi]
    · refine formPos_le_of_bounds g₂ (SH := 0.342021) ?_
        (by norm_num [g₂, g₂]) (by norm_num [pitchRadius, g₂, g₂])
      rw [hαU]; exact hα_sin_hi

-- かみ合う: `Meshes g₁ g₂ a₀ α`
open GearMesh2D GearMesh2D.GearProfile in
theorem verified_meshes_strong :
    Meshes g₁ g₂ (standardCenterDistance g₁ g₂) α :=
  ⟨verified_meshes, verified_contactRatio⟩


end GearCadVerifiedStandard
