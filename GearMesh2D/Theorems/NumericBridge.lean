import GearMesh2D.Theorems.StandardGearMesh
import GearMesh2D.Geometry.ToothTip
import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Geometry.RackGeneration

/-!
# 数値評価から定理へつなぐ橋

`gearcad` / `GearDsl` は、パラメータごとに `π`・`sin α`・`cos α` の数値の上下界を
組み立てて Lean に渡す。ここではその上下界だけを仮定にして結論を出す補題を並べる。

生成側は「数値の不等式を `norm_num` / `nlinarith` で潰す」だけになり、
幾何の中身（`√` の扱いや単調性）はここで一度だけ証明しておく。
-/

namespace GearMesh2D

open GearProfile

/-! ## `mkStandard` の半径（数値評価用の書き換え） -/

section MkStandard

variable {m α : ℝ} {z : ℕ} (hm : 0 < m) (hα : 0 < α) (hα' : α < Real.pi / 2)

theorem pitchRadius_mkStandard' (hz : 0 < z) :
    pitchRadius (mkStandard m z α hm hz hα hα') = m * (z : ℝ) / 2 := rfl

theorem baseRadius_mkStandard (hz : 0 < z) :
    baseRadius (mkStandard m z α hm hz hα hα') = m * (z : ℝ) / 2 * Real.cos α := rfl

theorem addendumRadius_mkStandard (hz : 0 < z) :
    addendumRadius (mkStandard m z α hm hz hα hα') = m * (z : ℝ) / 2 + m := by
  unfold addendumRadius
  change m * (z : ℝ) / 2 + m * (1 + 0 - 0) + 0 = m * (z : ℝ) / 2 + m
  ring

end MkStandard

/-! ## involute パラメータ上限の数値評価 -/

/-- **`t_max ≤ T` の数値判定。** `r_a² ≤ (T² + 1) r_b²` で押さえる。 -/
theorem involuteTMax_le_of_sq_le (g : GearProfile) {T : ℝ} (hT : 0 ≤ T)
    (hb : 0 < baseRadius g)
    (h : addendumRadius g ^ 2 ≤ (T ^ 2 + 1) * baseRadius g ^ 2) :
    involuteTMax g ≤ T := by
  unfold involuteTMax
  rw [Real.sqrt_le_left hT, div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith [h]

/-- **`T ≤ t_max` の数値判定**（下界）。 -/
theorem le_involuteTMax_of_le_sq (g : GearProfile) {T : ℝ} (hT : 0 ≤ T)
    (hb : 0 < baseRadius g)
    (h : (T ^ 2 + 1) * baseRadius g ^ 2 ≤ addendumRadius g ^ 2) :
    T ≤ involuteTMax g := by
  have hb2 : (0 : ℝ) < baseRadius g ^ 2 := by positivity
  have hrad : T ^ 2 ≤ (addendumRadius g / baseRadius g) ^ 2 - 1 := by
    rw [div_pow, le_sub_iff_add_le, le_div_iff₀ hb2]
    nlinarith [h]
  unfold involuteTMax
  rw [Real.le_sqrt hT (by nlinarith [hrad, sq_nonneg T])]
  exact hrad

/-! ## 半歯角の下界 -/

/-- **`ψ ≥ B` の数値判定。** `π ≥ P`, `sin α ≥ S`, `cos α ≤ C`, `α ≤ A` から。 -/
theorem le_toothHalfAngle_of_bounds (g : GearProfile) {P S C A B Z : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hP : P ≤ Real.pi) (hS : 0 ≤ S) (hS' : S ≤ Real.sin g.pressureAngle)
    (hC0 : 0 < C) (hC : Real.cos g.pressureAngle ≤ C)
    (hA : g.pressureAngle ≤ A)
    (hnum : B ≤ P / (2 * Z) + S / C - A) :
    B ≤ toothHalfAngle g := by
  have hcos0 : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have htan : S / C ≤ Real.tan g.pressureAngle := by
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hC0 hcos0]
    nlinarith [hS, hS', hC, hcos0]
  have hpi : P / (2 * Z) ≤ Real.pi / (2 * (g.teeth : ℝ)) := by
    rw [hZ, div_le_div_iff_of_pos_right (by linarith)]
    exact hP
  unfold toothHalfAngle involuteFunction
  linarith

/-! ## 歯先が尖らないことの数値判定 -/

/-- **数値の上下界から「歯先が尖らない」を出す。** -/
theorem toothTipNotPointed_of_bounds (g : GearProfile) {T B : ℝ}
    (hT0 : 0 ≤ T) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g) (hnum : T ^ 3 / 3 < B) :
    ToothTipNotPointed g := by
  refine toothTipNotPointed_of_cube_lt g ?_
  have h0 := involuteTMax_nonneg g
  have h2 : involuteTMax g ^ 2 ≤ T ^ 2 := by nlinarith [h0, hT]
  have h3 : involuteTMax g ^ 3 ≤ T ^ 3 := by nlinarith [h0, hT, h2]
  linarith

/-! ## 切下げなしの数値判定（転位歯を含む） -/

/-- **`NoUndercut` の数値判定。** 切下げ限界は `2(1 - x) ≤ z sin²α`。

`sin α ≥ S` と歯数 `z = Z` から、転位係数 `x` を含んだまま判定する。 -/
theorem noUndercut_of_bounds (g : GearProfile) {S Z : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (_hZ0 : 0 ≤ Z)
    (hS : 0 ≤ S) (hS' : S ≤ Real.sin g.pressureAngle)
    (hnum : 2 * (1 - g.profileShift) ≤ Z * S ^ 2) :
    NoUndercut g := by
  have hs : 0 < Real.sin g.pressureAngle :=
    Real.sin_pos_of_pos_of_lt_pi g.pressureAngle_pos
      (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos])
  rw [noUndercut_iff_teeth_ge, div_le_iff₀ (by positivity), hZ]
  have h1 : S ^ 2 ≤ Real.sin g.pressureAngle ^ 2 := by nlinarith [hS, hS']
  nlinarith [hnum, h1, _hZ0]

/-! ## かみあい率の数値判定 -/

/-- **`A ≤ √(r_a² - r_b²)` の数値判定。** -/
theorem le_approachLength_of_le_sq (g : GearProfile) {A : ℝ} (hA : 0 ≤ A)
    (h : A ^ 2 ≤ addendumRadius g ^ 2 - baseRadius g ^ 2) :
    A ≤ approachLength g := by
  unfold approachLength
  rw [Real.le_sqrt hA (by linarith [sq_nonneg A])]
  exact h

/-- **`p_b ≤ P` の数値判定。** -/
theorem basePitch_le_of_bounds (g : GearProfile) {P Q C : ℝ}
    (hpi : Real.pi ≤ Q) (hC : Real.cos g.pressureAngle ≤ C) (_hC0 : 0 ≤ C)
    (hm : 0 < g.module) (hnum : Q * g.module * C ≤ P) :
    basePitch g ≤ P := by
  have hcos0 : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hQ : 0 < Q := lt_of_lt_of_le Real.pi_pos hpi
  have h1 : Real.pi * g.module * Real.cos g.pressureAngle ≤
      Q * g.module * Real.cos g.pressureAngle := by
    have hmc : 0 ≤ g.module * Real.cos g.pressureAngle := by positivity
    nlinarith [hpi, hmc]
  have h2 : Q * g.module * Real.cos g.pressureAngle ≤ Q * g.module * C := by
    have hqm : 0 ≤ Q * g.module := by positivity
    nlinarith [hC, hqm]
  unfold basePitch
  linarith

/-- **数値の上下界から「かみあい率 ≥ 1」を出す。** -/
theorem one_le_contactRatio_of_bounds (g₁ g₂ : GearProfile) (a αw : ℝ) {A₁ A₂ P S : ℝ}
    (h₁ : A₁ ≤ approachLength g₁) (h₂ : A₂ ≤ approachLength g₂)
    (hs : Real.sin αw ≤ S) (ha : 0 ≤ a)
    (hp : basePitch g₁ ≤ P)
    (hnum : P ≤ A₁ + A₂ - a * S) :
    1 ≤ contactRatio g₁ g₂ a αw := by
  rw [one_le_contactRatio_iff]
  unfold lengthOfAction
  nlinarith [h₁, h₂, hs, ha, hp, hnum]

end GearMesh2D
