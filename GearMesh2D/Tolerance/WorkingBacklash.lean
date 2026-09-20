import GearMesh2D.Tolerance.BacklashGuarantee

/-!
# 中心距離を変えたときのバックラッシュ（厳密）

`Tolerance/BacklashGuarantee.lean` の `backlashAt` は、中心距離が標準値から
`Δa` ずれたときの増分を `2 Δa tan α` という **線形近似** で置いていた。業界で
使われる式だが、定理ではなくモデルの定義だった。

ここではその項を作用ピッチ円の幾何から導く。結論は

`j = (a / a₀) · (π m − s₁ − s₂) + 2 a (inv α_w − inv α)`

で、`2 Δa tan α` は第 2 項の一次近似にあたる（`α_w` を `Δa` で展開すると
`inv α_w − inv α ≈ tan α · Δa / a₀` なので `2 a (…) ≈ 2 Δa tan α`）。

## 導出の筋

中心距離 `a` では作用ピッチ半径が `r_wᵢ = a zᵢ / (z₁+z₂)` になり、そこでの
圧力角 `α_w` は `cos α_w = a₀ cos α / a` で決まる（基円半径の和が `a cos α_w` に
等しいことから）。involute の極角は半径 `r = r_b / cos θ` で `inv θ` なので、
基円上の半歯角を `ψ` とすると半径 `r` での半歯角は `ψ − inv θ`、歯厚は
`2 r (ψ − inv θ)`。

バックラッシュは作用ピッチ円上の円ピッチから両歯の歯厚を引いたもので、
あとは代数だけで上の式になる。

## 何が残るか

`α_w` は `cos α_w = a₀ cos α / a` で決まる実数で、`inv α_w` の値は閉じた式では
書けない。数値で挟めばよく、`Float` 側（`GearCad`）は既に角度の `inv` を
6 桁で上下から挟む仕組みを持っている（`angleBlock`）。

したがって **円周方向で残る仮定は累積ピッチ誤差 `F_p` だけ** になる。
-/

namespace GearMesh2D

open GearProfile

/-! ## involute の極角（半径を圧力角で表す） -/

/-- 圧力角 `θ` に対応する半径は `r_b / cos θ`。 -/
theorem baseRadius_mul_sqrt_eq_div_cos (r_b θ : ℝ) (hc : 0 < Real.cos θ) :
    r_b * Real.sqrt (1 + Real.tan θ ^ 2) = r_b / Real.cos θ := by
  have h : 1 + Real.tan θ ^ 2 = (1 / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-- **involute 上で圧力角が `θ` になる点は、半径 `r_b / cos θ`・極角 `inv θ`。**

`Geometry/PitchCrossing.lean` の `involutePolarShift_at_pitch` を、ピッチ円に
限らない一般の半径へ広げたもの。 -/
theorem involutePoint_at_pressureAngle (r_b θ : ℝ)
    (h0 : -(Real.pi / 2) < θ) (h1 : θ < Real.pi / 2) :
    involutePoint r_b (Real.tan θ) =
      circularArcPoint (r_b / Real.cos θ) (involuteFunction θ) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩
  rw [involutePoint_eq_circularArcPoint_polar, baseRadius_mul_sqrt_eq_div_cos r_b θ hc,
    Real.arctan_tan h0 h1]
  rfl

/-! ## 作用ピッチ円 -/

/-- 中心距離 `a` での歯車 1 の作用ピッチ半径 `r_w₁ = a z₁ / (z₁ + z₂)`。 -/
noncomputable def workingPitchRadius₁ (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  a * (g₁.teeth : ℝ) / ((g₁.teeth : ℝ) + (g₂.teeth : ℝ))

/-- 歯車 2 の作用ピッチ半径。 -/
noncomputable def workingPitchRadius₂ (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  a * (g₂.teeth : ℝ) / ((g₁.teeth : ℝ) + (g₂.teeth : ℝ))

/-- 作用ピッチ円上の円ピッチ `2π a / (z₁ + z₂)`。 -/
noncomputable def workingCircularPitch (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  2 * Real.pi * a / ((g₁.teeth : ℝ) + (g₂.teeth : ℝ))

/-- ピッチ円上の歯厚 `s` から基円上の半歯角を復元する `ψ = s / (2 r_p) + inv α`。 -/
noncomputable def baseHalfAngleOfThickness (g : GearProfile) (s : ℝ) : ℝ :=
  s / (2 * pitchRadius g) + involuteFunction g.pressureAngle

/-- 作用ピッチ円（圧力角 `α_w`、半径 `r_w`）上の歯厚 `2 r_w (ψ − inv α_w)`。 -/
noncomputable def workingToothThickness (g : GearProfile) (r_w αw s : ℝ) : ℝ :=
  2 * r_w * (baseHalfAngleOfThickness g s - involuteFunction αw)

/-- ピッチ円（`α_w = α`, `r_w = r_p`）ではもとの歯厚に戻る。 -/
theorem workingToothThickness_at_pitch (g : GearProfile) (s : ℝ) :
    workingToothThickness g (pitchRadius g) g.pressureAngle s = s := by
  have hr : pitchRadius g ≠ 0 := by
    have := g.module_pos
    have hz : (0 : ℝ) < (g.teeth : ℝ) := Nat.cast_pos.mpr g.teeth_pos
    unfold pitchRadius
    positivity
  unfold workingToothThickness baseHalfAngleOfThickness
  field_simp
  ring

/-! ## 厳密なバックラッシュ -/

/-- **中心距離 `a`・作用圧力角 `α_w` でのバックラッシュ。**

第 1 項は標準中心距離でのバックラッシュを半径比で拡大したもの、第 2 項が
中心距離を変えたことによる増分。`2 Δa tan α` は第 2 項の一次近似。 -/
noncomputable def workingBacklash (g₁ g₂ : GearProfile) (a αw s₁ s₂ : ℝ) : ℝ :=
  a / standardCenterDistance g₁ g₂ * circumferentialBacklash g₁ s₁ s₂ +
    2 * a * (involuteFunction αw - involuteFunction g₁.pressureAngle)

/-- **作用ピッチ円の幾何から厳密な式が出る。**

「作用ピッチ円上の円ピッチ − 両歯の歯厚」が `workingBacklash` に等しい。
ここが `2 Δa tan α` を仮定から定理に変える箇所。 -/
theorem workingBacklash_eq (g₁ g₂ : GearProfile) (a αw s₁ s₂ : ℝ)
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle) :
    workingCircularPitch g₁ g₂ a
        - workingToothThickness g₁ (workingPitchRadius₁ g₁ g₂ a) αw s₁
        - workingToothThickness g₂ (workingPitchRadius₂ g₁ g₂ a) αw s₂
      = workingBacklash g₁ g₂ a αw s₁ s₂ := by
  have hm₁ : (0 : ℝ) < g₁.module := g₁.module_pos
  have hz₁ : (0 : ℝ) < (g₁.teeth : ℝ) := Nat.cast_pos.mpr g₁.teeth_pos
  have hz₂ : (0 : ℝ) < (g₂.teeth : ℝ) := Nat.cast_pos.mpr g₂.teeth_pos
  have hZ : (0 : ℝ) < (g₁.teeth : ℝ) + (g₂.teeth : ℝ) := by linarith
  have hm₂ : (0 : ℝ) < g₂.module := by rw [← hm]; exact hm₁
  unfold workingCircularPitch workingToothThickness workingPitchRadius₁ workingPitchRadius₂
    baseHalfAngleOfThickness workingBacklash circumferentialBacklash circularPitch
    standardCenterDistance pitchRadius
  rw [← hm, ← hα]
  field_simp
  ring

/-- 標準中心距離（`a = a₀`, `α_w = α`）ではもとのバックラッシュに戻る。 -/
theorem workingBacklash_standard (g₁ g₂ : GearProfile) (s₁ s₂ : ℝ) :
    workingBacklash g₁ g₂ (standardCenterDistance g₁ g₂) g₁.pressureAngle s₁ s₂ =
      circumferentialBacklash g₁ s₁ s₂ := by
  have hm₁ : (0 : ℝ) < g₁.module := g₁.module_pos
  have hz₁ : (0 : ℝ) < (g₁.teeth : ℝ) := Nat.cast_pos.mpr g₁.teeth_pos
  have hz₂ : (0 : ℝ) < (g₂.teeth : ℝ) := Nat.cast_pos.mpr g₂.teeth_pos
  have ha : standardCenterDistance g₁ g₂ ≠ 0 := by
    unfold standardCenterDistance
    positivity
  unfold workingBacklash
  field_simp
  ring

/-! ## 作用圧力角の決まり方 -/

/-- 基円半径の和は `a cos α_w` に等しいので `cos α_w = a₀ cos α / a`。

この関係を満たす `α_w ∈ [0, π/2)` は、右辺が `[0, 1)` にあるとき存在する。 -/
theorem exists_workingPressureAngle_of_centerDistance (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    ∃ αw : ℝ, 0 < αw ∧ αw < Real.pi / 2 ∧ Real.cos αw = c :=
  ⟨Real.arccos c, Real.arccos_pos.mpr h1, Real.arccos_lt_pi_div_two.mpr h0,
    Real.cos_arccos (by linarith) (le_of_lt h1)⟩

/-! ## 下界（パイプラインで使う形） -/

/-- **`inv α_w` を数値で挟めばバックラッシュの下界が出る。**

`I ≤ inv α_w − inv α` は Float 側が角度の上下界から作る（`angleBlock`）。
線形近似はどこにも入っていない。 -/
theorem le_workingBacklash (g₁ g₂ : GearProfile) (a αw s₁ s₂ B₁ B₂ I : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (hI : I ≤ involuteFunction αw - involuteFunction g₁.pressureAngle)
    (ha : 0 ≤ a) (hratio : 0 ≤ a / standardCenterDistance g₁ g₂) :
    a / standardCenterDistance g₁ g₂ *
        (g₁.toothThinning + g₂.toothThinning - (B₁ + B₂)) + 2 * a * I ≤
      workingBacklash g₁ g₂ a αw s₁ s₂ := by
  have hs₁ : pitchToothThickness g₁ = Real.pi * g₁.module / 2 - g₁.toothThinning := by
    unfold pitchToothThickness; rw [hx₁]; ring
  have hs₂ : pitchToothThickness g₂ = Real.pi * g₁.module / 2 - g₂.toothThinning := by
    unfold pitchToothThickness; rw [hx₂, ← hm]; ring
  have hb₁ := (abs_le.mp h₁).2
  have hb₂ := (abs_le.mp h₂).2
  rw [hs₁] at hb₁
  rw [hs₂] at hb₂
  have hcb : g₁.toothThinning + g₂.toothThinning - (B₁ + B₂) ≤
      circumferentialBacklash g₁ s₁ s₂ := by
    unfold circumferentialBacklash circularPitch
    linarith
  have h1 : a / standardCenterDistance g₁ g₂ *
      (g₁.toothThinning + g₂.toothThinning - (B₁ + B₂)) ≤
      a / standardCenterDistance g₁ g₂ * circumferentialBacklash g₁ s₁ s₂ :=
    mul_le_mul_of_nonneg_left hcb hratio
  have h2 : 2 * a * I ≤
      2 * a * (involuteFunction αw - involuteFunction g₁.pressureAngle) := by
    nlinarith [hI, ha]
  unfold workingBacklash
  linarith

/-- 予算条件を満たせばバックラッシュは `j_min` 以上。 -/
theorem le_workingBacklash_of_budget (g₁ g₂ : GearProfile)
    (a αw s₁ s₂ B₁ B₂ I R jmin : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (hI : I ≤ involuteFunction αw - involuteFunction g₁.pressureAngle)
    (ha : 0 ≤ a) (hR : R ≤ a / standardCenterDistance g₁ g₂) (hR0 : 0 ≤ R)
    (hpos : 0 ≤ g₁.toothThinning + g₂.toothThinning - (B₁ + B₂))
    (hbudget : R * (g₁.toothThinning + g₂.toothThinning - (B₁ + B₂)) + 2 * a * I ≥ jmin) :
    jmin ≤ workingBacklash g₁ g₂ a αw s₁ s₂ := by
  have hratio : 0 ≤ a / standardCenterDistance g₁ g₂ := le_trans hR0 hR
  have hmain := le_workingBacklash g₁ g₂ a αw s₁ s₂ B₁ B₂ I hm hx₁ hx₂ h₁ h₂ hI ha hratio
  have hstep : R * (g₁.toothThinning + g₂.toothThinning - (B₁ + B₂)) ≤
      a / standardCenterDistance g₁ g₂ *
        (g₁.toothThinning + g₂.toothThinning - (B₁ + B₂)) :=
    mul_le_mul_of_nonneg_right hR hpos
  linarith

end GearMesh2D
