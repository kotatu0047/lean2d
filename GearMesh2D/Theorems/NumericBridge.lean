import GearMesh2D.Theorems.StandardGearMesh
import GearMesh2D.Geometry.ToothTip
import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Geometry.RackGeneration
import GearMesh2D.Meshing.FilletInterference
import GearMesh2D.Theorems.AngleShiftMesh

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
    (h : addendumRadius g ^ 2 ≤ (T ^ 2 + 1) * baseRadius g ^ 2) :
    involuteTMax g ≤ T := by
  have hb := baseRadius_pos g
  unfold involuteTMax
  rw [Real.sqrt_le_left hT, div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith [h]

/-- **`T ≤ t_max` の数値判定**（下界）。 -/
theorem le_involuteTMax_of_le_sq (g : GearProfile) {T : ℝ} (hT : 0 ≤ T)
    (h : (T ^ 2 + 1) * baseRadius g ^ 2 ≤ addendumRadius g ^ 2) :
    T ≤ involuteTMax g := by
  have hb := baseRadius_pos g
  have hb2 : (0 : ℝ) < baseRadius g ^ 2 := by positivity
  have hrad : T ^ 2 ≤ (addendumRadius g / baseRadius g) ^ 2 - 1 := by
    rw [div_pow, le_sub_iff_add_le, le_div_iff₀ hb2]
    nlinarith [h]
  unfold involuteTMax
  rw [Real.le_sqrt hT (by nlinarith [hrad, sq_nonneg T])]
  exact hrad

/-! ## 半歯角の下界 -/

/-- **`tan θ ≥ S / C` の数値判定**（任意の `θ ∈ [0, π/2)`）。 -/
theorem le_tan_of_angle_bounds {θ S C : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hS : 0 ≤ S) (hS' : S ≤ Real.sin θ) (hC0 : 0 < C) (hC : Real.cos θ ≤ C) :
    S / C ≤ Real.tan θ := by
  have hcos0 : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hC0 hcos0]
  nlinarith [hS, hS', hC, hcos0]

/-- **`tan α ≥ S / C` の数値判定。** -/
theorem le_tan_of_bounds (g : GearProfile) {S C : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ Real.sin g.pressureAngle)
    (hC0 : 0 < C) (hC : Real.cos g.pressureAngle ≤ C) :
    S / C ≤ Real.tan g.pressureAngle :=
  le_tan_of_angle_bounds g.pressureAngle_pos.le g.pressureAngle_lt_pi_div_two hS hS' hC0 hC

/-- **`tan θ ≤ U / D` の数値判定**（任意の `θ ∈ [0, π/2)`）。 -/
theorem tan_le_of_angle_bounds {θ U D : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hU : Real.sin θ ≤ U) (hD0 : 0 < D) (hD : D ≤ Real.cos θ) :
    Real.tan θ ≤ U / D := by
  have hcos0 : 0 < Real.cos θ := lt_of_lt_of_le hD0 hD
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos0 hD0]
  nlinarith [hU, hD, hcos0, hsin0]

/-- **`tan α ≤ U / D` の数値判定。** -/
theorem tan_le_of_bounds (g : GearProfile) {U D : ℝ}
    (hU : Real.sin g.pressureAngle ≤ U) (hD0 : 0 < D)
    (hD : D ≤ Real.cos g.pressureAngle) :
    Real.tan g.pressureAngle ≤ U / D :=
  tan_le_of_angle_bounds g.pressureAngle_pos.le g.pressureAngle_lt_pi_div_two hU hD0 hD

/-- **`X ≤ 2x tanα/z` の数値判定（`x ≥ 0`）。** -/
theorem le_profileShiftAngle_of_nonneg (g : GearProfile) {Z X T : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hx : 0 ≤ g.profileShift) (hT : T ≤ Real.tan g.pressureAngle)
    (hnum : X * Z ≤ 2 * g.profileShift * T) :
    X ≤ profileShiftAngle g := by
  unfold profileShiftAngle
  rw [hZ, le_div_iff₀ hZ0]
  nlinarith [hnum, hx, hT]

/-- **`X ≤ 2x tanα/z` の数値判定（`x ≤ 0`）。** -/
theorem le_profileShiftAngle_of_nonpos (g : GearProfile) {Z X T : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hx : g.profileShift ≤ 0) (hT : Real.tan g.pressureAngle ≤ T)
    (hnum : X * Z ≤ 2 * g.profileShift * T) :
    X ≤ profileShiftAngle g := by
  unfold profileShiftAngle
  rw [hZ, le_div_iff₀ hZ0]
  nlinarith [hnum, hx, hT]

/-- **`ψ ≥ B` の数値判定。** `π ≥ P`, `sin α ≥ S`, `cos α ≤ C`, `α ≤ A`、
それに転位項の下界 `X ≤ 2x tanα/z` から。標準歯なら `X = 0`。 -/
theorem le_toothHalfAngle_of_bounds (g : GearProfile) {P S C A B Z X Y : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hP : P ≤ Real.pi) (hS : 0 ≤ S) (hS' : S ≤ Real.sin g.pressureAngle)
    (hC0 : 0 < C) (hC : Real.cos g.pressureAngle ≤ C)
    (hA : g.pressureAngle ≤ A) (hX : X ≤ profileShiftAngle g)
    (hY : toothThinningAngle g ≤ Y)
    (hnum : B ≤ P / (2 * Z) + X - Y + S / C - A) :
    B ≤ toothHalfAngle g := by
  have htan : S / C ≤ Real.tan g.pressureAngle := le_tan_of_bounds g hS hS' hC0 hC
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

/-- **7 次の評価で「歯先が尖らない」を出す。** `φ` の単調性と
`φ(T) ≤ T³/3 - T⁵/5 + T⁷/7` による。`t_max ≲ 1.18` では立方評価より鋭い。 -/
theorem toothTipNotPointed_of_bounds_septic (g : GearProfile) {T B : ℝ}
    (hT0 : 0 ≤ T) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g)
    (hnum : T ^ 3 / 3 - T ^ 5 / 5 + T ^ 7 / 7 < B) :
    ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hT0) hT
  have hle := involuteAngleShift_le_septic hT0
  unfold ToothTipNotPointed tipHalfAngle
  linarith

/-- **弦の評価で「歯先が尖らない」を出す。** `φ(t_max) ≤ φ(T) ≤ T(1 - π/4) ≤ T(1 - Q/4)`。

`t_max` が 1 に近いとき（歯数が少なく転位が大きい設計）に効く。 -/
theorem toothTipNotPointed_of_bounds_chord (g : GearProfile) {T B Q : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g) (hQ : Q ≤ Real.pi)
    (hnum : T * (1 - Q / 4) < B) :
    ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hT0) hT
  have hle := involuteAngleShift_le_chord hT0 hT1
  have hQ' : T * (1 - Real.pi / 4) ≤ T * (1 - Q / 4) := by nlinarith [hT0, hQ]
  unfold ToothTipNotPointed tipHalfAngle
  linarith

/-- **`1/U` の接線評価で「歯先が尖らない」を出す。**

`φ(t_max) ≤ φ(T) ≤ T - π/4 - (1 - 1/T)/2 ≤ T - Q/4 - (1 - 1/T)/2`（`Q ≤ π`, `T > 0`）。
`t_max` が 1 の近く（歯数が少なく転位が大きい設計）のとき一桁鋭い。 -/
theorem toothTipNotPointed_of_bounds_invtan (g : GearProfile) {T B Q : ℝ}
    (hT1 : 0 < T) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g) (hQ : Q ≤ Real.pi)
    (hnum : T - Q / 4 - (1 - 1 / T) / 2 < B) :
    ToothTipNotPointed g := by
  have hT0 : (0 : ℝ) ≤ T := hT1.le
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hT0) hT
  have hle := involuteAngleShift_le_inv_tangent hT1
  unfold ToothTipNotPointed tipHalfAngle
  linarith

/-- **加法定理による分解で「歯先が尖らない」を出す（`T ≥ 1`）。**

`w = (T-1)/(T+1)` として `φ(T) ≤ T - π/4 - w + w³/3 - w⁵/5 + w⁷/7`。 -/
theorem toothTipNotPointed_of_bounds_shift (g : GearProfile) {T B Q : ℝ}
    (hT1 : 1 ≤ T) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g) (hQ : Q ≤ Real.pi)
    (hnum : T - Q / 4 - (T - 1) / (T + 1) + ((T - 1) / (T + 1)) ^ 3 / 3
      - ((T - 1) / (T + 1)) ^ 5 / 5 + ((T - 1) / (T + 1)) ^ 7 / 7 < B) :
    ToothTipNotPointed g := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hT0) hT
  have hle := involuteAngleShift_le_shift_pos hT1
  unfold ToothTipNotPointed tipHalfAngle
  linarith

/-- **加法定理による分解で「歯先が尖らない」を出す（`0 < T ≤ 1`）。** -/
theorem toothTipNotPointed_of_bounds_shift' (g : GearProfile) {T B Q : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT : involuteTMax g ≤ T)
    (hB : B ≤ toothHalfAngle g) (hQ : Q ≤ Real.pi)
    (hnum : T - Q / 4 - (T - 1) / (T + 1) + ((T - 1) / (T + 1)) ^ 3 / 3
      - ((T - 1) / (T + 1)) ^ 5 / 5 < B) :
    ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hT0.le) hT
  have hle := involuteAngleShift_le_shift_neg hT0 hT1
  unfold ToothTipNotPointed tipHalfAngle
  linarith

/-! ## 歯先が尖ることの数値判定 -/

/-- **`ψ ≤ B` の数値判定。** `π ≤ Q`, `tan α ≤ TU`, `A ≤ α`、転位項の上界から。 -/
theorem toothHalfAngle_le_of_bounds (g : GearProfile) {Q A B Z TU X Y : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hQ : Real.pi ≤ Q) (hTU : Real.tan g.pressureAngle ≤ TU)
    (hA : A ≤ g.pressureAngle) (hX : profileShiftAngle g ≤ X)
    (hY : Y ≤ toothThinningAngle g)
    (hnum : Q / (2 * Z) + X - Y + TU - A ≤ B) :
    toothHalfAngle g ≤ B := by
  have hpi : Real.pi / (2 * (g.teeth : ℝ)) ≤ Q / (2 * Z) := by
    rw [hZ, div_le_div_iff_of_pos_right (by linarith)]
    exact hQ
  unfold toothHalfAngle involuteFunction
  linarith

/-- **`2x tanα/z ≤ X` の数値判定（`x ≥ 0`）。** -/
theorem profileShiftAngle_le_of_nonneg (g : GearProfile) {Z X T : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hx : 0 ≤ g.profileShift) (hT : Real.tan g.pressureAngle ≤ T)
    (hnum : 2 * g.profileShift * T ≤ X * Z) :
    profileShiftAngle g ≤ X := by
  unfold profileShiftAngle
  rw [hZ, div_le_iff₀ hZ0]
  nlinarith [hnum, hx, hT]

/-- **`2x tanα/z ≤ X` の数値判定（`x ≤ 0`）。** -/
theorem profileShiftAngle_le_of_nonpos (g : GearProfile) {Z X T : ℝ}
    (hZ : ((g.teeth : ℕ) : ℝ) = Z) (hZ0 : 0 < Z)
    (hx : g.profileShift ≤ 0) (hT : T ≤ Real.tan g.pressureAngle)
    (hnum : 2 * g.profileShift * T ≤ X * Z) :
    profileShiftAngle g ≤ X := by
  unfold profileShiftAngle
  rw [hZ, div_le_iff₀ hZ0]
  nlinarith [hnum, hx, hT]

/-- **歯先が実際に尖ることの数値判定。**

`T ≤ t_max` と `ψ ≤ B`、そして `B ≤ T³/3 - T⁵/5 ≤ φ(T) ≤ φ(t_max)` から。
「尖らない」の否定を数値で確定させるので、`✘` にも根拠がつく。 -/
theorem not_toothTipNotPointed_of_bounds (g : GearProfile) {T B : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ involuteTMax g)
    (hB : toothHalfAngle g ≤ B)
    (hnum : B ≤ T ^ 3 / 3 - T ^ 5 / 5) :
    ¬ ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr hT0) (Set.mem_Ici.mpr h0) hT
  have hlo := quintic_le_involuteAngleShift hT0
  unfold ToothTipNotPointed tipHalfAngle
  intro h
  linarith

/-- **歯先が実際に尖ることの数値判定（接線評価）。**

`T ≤ t_max` と `ψ ≤ B`、そして `B ≤ (T+1)/2 - Q/4 ≤ φ(T) ≤ φ(t_max)`（`π ≤ Q`）から。 -/
theorem not_toothTipNotPointed_of_bounds_tangent (g : GearProfile) {T B Q : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ involuteTMax g)
    (hB : toothHalfAngle g ≤ B) (hQ : Real.pi ≤ Q)
    (hnum : B ≤ (T + 1) / 2 - Q / 4) :
    ¬ ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr hT0) (Set.mem_Ici.mpr h0) hT
  have hlo := involuteAngleShift_ge_tangent hT0
  unfold ToothTipNotPointed tipHalfAngle
  intro h
  linarith

/-- **加法定理による分解で「歯先が尖る」を出す（`T ≥ 1`）。** -/
theorem not_toothTipNotPointed_of_bounds_shift (g : GearProfile) {T B Q : ℝ}
    (hT1 : 1 ≤ T) (hT : T ≤ involuteTMax g)
    (hB : toothHalfAngle g ≤ B) (hQ : Real.pi ≤ Q)
    (hnum : B ≤ T - Q / 4 - (T - 1) / (T + 1)) :
    ¬ ToothTipNotPointed g := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr hT0) (Set.mem_Ici.mpr h0) hT
  have hlo := shift_le_involuteAngleShift_pos hT1
  have hQ' : T - Q / 4 - (T - 1) / (T + 1) ≤ T - Real.pi / 4 - (T - 1) / (T + 1) := by
    linarith
  unfold ToothTipNotPointed tipHalfAngle
  intro h
  linarith

/-- **加法定理による分解で「歯先が尖る」を出す（`0 < T ≤ 1`）。** -/
theorem not_toothTipNotPointed_of_bounds_shift' (g : GearProfile) {T B Q : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT : T ≤ involuteTMax g)
    (hB : toothHalfAngle g ≤ B) (hQ : Real.pi ≤ Q)
    (hnum : B ≤ T - Q / 4 - (T - 1) / (T + 1) + ((T - 1) / (T + 1)) ^ 3 / 3) :
    ¬ ToothTipNotPointed g := by
  have h0 := involuteTMax_nonneg g
  have hmono := involuteAngleShift_monotoneOn (Set.mem_Ici.mpr hT0.le) (Set.mem_Ici.mpr h0) hT
  have hlo := shift_le_involuteAngleShift_neg hT0 hT1
  unfold ToothTipNotPointed tipHalfAngle
  intro h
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

/-- **`sin` の単調性で作用圧力角の `sin` を押さえる。** `0 ≤ αw ≤ β ≤ π/2` なら
`sin αw ≤ sin β`。 -/
theorem sin_le_sin_of_le_of_le_pi_div_two {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) : Real.sin a ≤ Real.sin b := by
  have hpi := Real.pi_pos
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ hab

/-! ## 角度転位: 作用圧力角の挟み撃ちと歯先円半径 -/

/-- **`inv` の単調性から角度を挟む。** `inv B ≤ inv α_w` なら `B ≤ α_w`。 -/
theorem le_of_involuteFunction_le {a b : ℝ}
    (ha : a ∈ Set.Ico 0 (Real.pi / 2)) (hb : b ∈ Set.Ico 0 (Real.pi / 2))
    (h : involuteFunction a ≤ involuteFunction b) : a ≤ b := by
  rcases le_or_gt a b with h' | h'
  · exact h'
  · exact absurd (strictMonoOn_involuteFunction hb ha h') (not_lt.mpr h)

/-- **作用圧力角の下界。** 目標値 `inv α_w` が `inv B` 以上なら `B ≤ α_w`。 -/
theorem le_workingPressureAngle (g₁ g₂ : GearProfile) {αw B : ℝ}
    (hw : IsWorkingPressureAngle g₁ g₂ αw)
    (hB : B ∈ Set.Ico 0 (Real.pi / 2))
    (h : involuteFunction B ≤ involuteFunction g₁.pressureAngle +
      2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
        ((g₁.teeth : ℝ) + (g₂.teeth : ℝ))) :
    B ≤ αw :=
  le_of_involuteFunction_le hB hw.1 (by rw [hw.2]; exact h)

/-- **作用中心距離の上界。** `a_w = a₀ cos α / cos α_w`。 -/
theorem workingCenterDistance_le_of_bounds (g₁ g₂ : GearProfile) {αw C CH AH : ℝ}
    (ha0 : 0 ≤ standardCenterDistance g₁ g₂)
    (hCH : Real.cos g₁.pressureAngle ≤ CH) (hC0 : 0 < C) (hC : C ≤ Real.cos αw)
    (hnum : standardCenterDistance g₁ g₂ * CH / C ≤ AH) :
    workingCenterDistance g₁ g₂ αw ≤ AH := by
  have hcosw : 0 < Real.cos αw := lt_of_lt_of_le hC0 hC
  have hcos0 : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  have hCH0 : 0 ≤ CH := le_trans hcos0.le hCH
  unfold workingCenterDistance
  refine le_trans ?_ hnum
  rw [div_le_div_iff₀ hcosw hC0]
  have h1 : standardCenterDistance g₁ g₂ * Real.cos g₁.pressureAngle * C
      ≤ standardCenterDistance g₁ g₂ * CH * C :=
    by nlinarith [mul_nonneg ha0 hC0.le, hCH]
  have h2 : standardCenterDistance g₁ g₂ * CH * C
      ≤ standardCenterDistance g₁ g₂ * CH * Real.cos αw :=
    by nlinarith [mul_nonneg ha0 hCH0, hC]
  linarith

/-- **作用中心距離の下界。** -/
theorem le_workingCenterDistance_of_bounds (g₁ g₂ : GearProfile) {αw C CL AL : ℝ}
    (hw : IsWorkingPressureAngle g₁ g₂ αw)
    (ha0 : 0 ≤ standardCenterDistance g₁ g₂)
    (hCL0 : 0 ≤ CL) (hCL : CL ≤ Real.cos g₁.pressureAngle)
    (hC0 : 0 < C) (hC : Real.cos αw ≤ C)
    (hnum : AL ≤ standardCenterDistance g₁ g₂ * CL / C) :
    AL ≤ workingCenterDistance g₁ g₂ αw := by
  have hcosw : 0 < Real.cos αw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hw.1.1, Real.pi_pos], hw.1.2⟩
  unfold workingCenterDistance
  refine le_trans hnum ?_
  rw [div_le_div_iff₀ hC0 hcosw]
  have h1 : standardCenterDistance g₁ g₂ * CL * Real.cos αw
      ≤ standardCenterDistance g₁ g₂ * CL * C :=
    by nlinarith [mul_nonneg ha0 hCL0, hC]
  have h2 : standardCenterDistance g₁ g₂ * CL * C
      ≤ standardCenterDistance g₁ g₂ * Real.cos g₁.pressureAngle * C :=
    by nlinarith [mul_nonneg ha0 hC0.le, hCL]
  linarith

/-- **歯末のたけ減少を施した歯車の歯先円半径。**

`Δy = Σx - (a_w - a₀)/m` なので `r_a = r_p + m(1 + x) - m Σx + (a_w - a₀)`。 -/
theorem addendumRadius_withAddendumShortening (g₁ g₂ g : GearProfile) (αw : ℝ)
    (k : g.dedendumOffset - g.addendumOffset <
      g.module * (2.25 - addendumShorteningFactor g₁ g₂ αw))
    (ha : g.addendumOffset = 0) (hm : g.module = g₁.module) (v) :
    addendumRadius (g.withAddendumShortening (addendumShorteningFactor g₁ g₂ αw) k v) =
      pitchRadius g + g.module * (1 + g.profileShift)
        - g.module * (g₁.profileShift + g₂.profileShift)
        + (workingCenterDistance g₁ g₂ αw - standardCenterDistance g₁ g₂) := by
  have hmul := module_mul_centerDistanceIncrement g₁ g₂ αw
  have hp : pitchRadius (g.withAddendumShortening (addendumShorteningFactor g₁ g₂ αw) k v) =
      pitchRadius g := rfl
  unfold addendumRadius
  simp only [hp, withAddendumShortening_module, withAddendumShortening_profileShift,
    withAddendumShortening_addendumShortening, withAddendumShortening_addendumOffset, ha]
  unfold addendumShorteningFactor
  rw [hm]
  nlinarith [hmul]

/-- 歯末のたけ減少を施しても基円半径は変わらない。 -/
theorem baseRadius_withAddendumShortening (g : GearProfile) (Δy : ℝ)
    (k : g.dedendumOffset - g.addendumOffset < g.module * (2.25 - Δy)) (v) :
    baseRadius (g.withAddendumShortening Δy k v) = baseRadius g := rfl

/-- 歯末のたけ減少を施しても半歯角は変わらない。 -/
theorem toothHalfAngle_withAddendumShortening (g : GearProfile) (Δy : ℝ)
    (k : g.dedendumOffset - g.addendumOffset < g.module * (2.25 - Δy)) (v) :
    toothHalfAngle (g.withAddendumShortening Δy k v) = toothHalfAngle g := rfl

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

/-- **中心距離も上界で与える版。** 角度転位のように `a` が閉じた式で書けないとき用。 -/
theorem one_le_contactRatio_of_bounds' (g₁ g₂ : GearProfile) (a αw : ℝ) {A₁ A₂ P S AH : ℝ}
    (h₁ : A₁ ≤ approachLength g₁) (h₂ : A₂ ≤ approachLength g₂)
    (hs : Real.sin αw ≤ S) (hS0 : 0 ≤ S) (ha : 0 ≤ a) (hah : a ≤ AH)
    (hp : basePitch g₁ ≤ P)
    (hnum : P ≤ A₁ + A₂ - AH * S) :
    1 ≤ contactRatio g₁ g₂ a αw := by
  have hkey : a * Real.sin αw ≤ AH * S := by nlinarith [hs, hS0, ha, hah]
  rw [one_le_contactRatio_iff]
  unfold lengthOfAction
  linarith [h₁, h₂, hp, hnum, hkey]

/-- **`√(r_a² - r_b²) ≤ A` の数値判定。** -/
theorem approachLength_le_of_sq_le (g : GearProfile) {A : ℝ} (hA : 0 ≤ A)
    (h : addendumRadius g ^ 2 - baseRadius g ^ 2 ≤ A ^ 2) :
    approachLength g ≤ A := by
  unfold approachLength
  rw [show A = Real.sqrt (A ^ 2) from (Real.sqrt_sq hA).symm]
  exact Real.sqrt_le_sqrt h

/-- **`P ≤ p_b` の数値判定。** -/
theorem le_basePitch_of_bounds (g : GearProfile) {P Q C : ℝ}
    (hQ : Q ≤ Real.pi) (_hQ0 : 0 ≤ Q) (hC : C ≤ Real.cos g.pressureAngle) (hC0 : 0 ≤ C)
    (hm : 0 < g.module) (hnum : P ≤ Q * g.module * C) :
    P ≤ basePitch g := by
  have h1 : Q * g.module * C ≤ Real.pi * g.module * C := by
    have hmc : 0 ≤ g.module * C := by positivity
    nlinarith [hQ, hmc]
  have h2 : Real.pi * g.module * C ≤ Real.pi * g.module * Real.cos g.pressureAngle := by
    have hpm : 0 ≤ Real.pi * g.module := by positivity
    nlinarith [hC, hpm]
  unfold basePitch
  linarith

/-- **数値の上下界から「かみあい率 < 1」を出す。** 接触が途切れることの証明。 -/
theorem contactRatio_lt_one_of_bounds (g₁ g₂ : GearProfile) (a αw : ℝ) {A₁ A₂ P S AL : ℝ}
    (h₁ : approachLength g₁ ≤ A₁) (h₂ : approachLength g₂ ≤ A₂)
    (hs : S ≤ Real.sin αw) (hS0 : 0 ≤ S) (hAL : AL ≤ a) (hAL0 : 0 ≤ AL)
    (hp : P ≤ basePitch g₁)
    (hnum : A₁ + A₂ - AL * S < P) :
    contactRatio g₁ g₂ a αw < 1 := by
  have hkey : AL * S ≤ a * Real.sin αw := by nlinarith [hs, hS0, hAL, hAL0]
  unfold contactRatio
  rw [div_lt_one (basePitch_pos g₁)]
  unfold lengthOfAction
  linarith [h₁, h₂, hp, hnum, hkey]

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

/-! ## トロコイド干渉の数値判定

`approachLength` は歯先までの長さで、歯元のトロコイドまで含んでいる。接触が
フォーム円より内側に入らないことを確かめないと、`ε ≥ 1` は接触が途切れない
ことの十分条件にならない（`Meshing/FilletInterference.lean`）。 -/

/-- **`formPos ≤ F` の数値判定。**

`formPos g = r_p sin α − m(1−x)/sin α` なので、`sin α` の上界ひとつで両方の項を
安全側に倒せる——第 1 項は大きく、第 2 項（引く側）は小さくなる。 -/
theorem formPos_le_of_bounds (g : GearProfile) {F SH : ℝ}
    (hs : Real.sin g.pressureAngle ≤ SH) (hx : g.profileShift ≤ 1)
    (hnum : pitchRadius g * SH - g.module * (1 - g.profileShift) / SH ≤ F) :
    formPos g ≤ F := by
  have hs0 : 0 < Real.sin g.pressureAngle := sin_pressureAngle_pos g
  have hSH : 0 < SH := lt_of_lt_of_le hs0 hs
  have hrp : 0 ≤ pitchRadius g := (pitchRadius_pos g).le
  have hcut : 0 ≤ g.module * (1 - g.profileShift) :=
    mul_nonneg g.module_pos.le (by linarith)
  have h1 : pitchRadius g * Real.sin g.pressureAngle ≤ pitchRadius g * SH :=
    mul_le_mul_of_nonneg_left hs hrp
  have h2 : g.module * (1 - g.profileShift) / SH
      ≤ g.module * (1 - g.profileShift) / Real.sin g.pressureAngle :=
    div_le_div_of_nonneg_left hcut hs0 hs
  have hform : formPos g
      = pitchRadius g * Real.sin g.pressureAngle
        - g.module * (1 - g.profileShift) / Real.sin g.pressureAngle := by
    unfold formPos interferenceDistance rackCutDistance rackCutDepth
    ring
  rw [hform]
  linarith

/-- **数値の上界からトロコイド干渉なしを出す。**

`A₂` は相手の `approachLength` の上界、`F₁` は自分の `formPos` の上界、
`S` は `sin α_w` の下界。 -/
theorem noFilletInterference_of_bounds (g₁ g₂ : GearProfile) (a αw : ℝ) {A₂ F₁ S : ℝ}
    (hA : approachLength g₂ ≤ A₂) (hF : formPos g₁ ≤ F₁)
    (hs : S ≤ Real.sin αw) (ha : 0 ≤ a)
    (hnum : A₂ + F₁ ≤ a * S) :
    NoFilletInterference g₁ g₂ a αw := by
  have hkey : a * S ≤ a * Real.sin αw := mul_le_mul_of_nonneg_left hs ha
  exact noFilletInterference_of_approachLength_le g₁ g₂ a αw (by linarith)

/-- **中心距離も下界で与える版。** 角度転位のように `a` が閉じた式で書けないとき用。 -/
theorem noFilletInterference_of_bounds' (g₁ g₂ : GearProfile) (a αw : ℝ) {A₂ F₁ S AL : ℝ}
    (hA : approachLength g₂ ≤ A₂) (hF : formPos g₁ ≤ F₁)
    (hs : S ≤ Real.sin αw) (hS0 : 0 ≤ S) (hAL : AL ≤ a) (hAL0 : 0 ≤ AL)
    (hnum : A₂ + F₁ ≤ AL * S) :
    NoFilletInterference g₁ g₂ a αw := by
  have hkey : AL * S ≤ a * Real.sin αw := by nlinarith [hs, hS0, hAL, hAL0]
  exact noFilletInterference_of_approachLength_le g₁ g₂ a αw (by linarith)

end GearMesh2D
