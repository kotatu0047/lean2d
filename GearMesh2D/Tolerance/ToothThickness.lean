import GearMesh2D.Geometry.CircularArc
import GearMesh2D.Tolerance.Deviation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# ピッチ円上で測った歯厚の偏差

`Tolerance/Deviation.lean` の `curveToothThicknessBudget` は歯廓曲線の偏差が
歯厚に与える寄与の上界だが、これまでは値を **定義** していただけだった。
ここではそれを幾何から導出する。

## 導出

実測歯厚は、ピッチ円と左右のフランクとの交点の間の弧長で測る。歯廓が公差 `L`
以内で動くとき、フランクの交点も距離 `L` 以内で動く。同じ円周上の 2 点の距離が
`L` 以内なら、その間の **弧長** は `(π/2) L` 以下に収まる（Jordan の不等式
`(2/π) u ≤ sin u` による）。左右 2 つのフランクの寄与を足して、実測歯厚の偏差は
`π L` 以下。

微小変形の極限では弦と弧が一致するので係数は 1 に近づくが、厳密な上界は
`π/2` 倍が最良（半円のとき等号）。
-/

namespace GearMesh2D

open GearProfile

/-- 同じ円周上の 2 点の距離は `2 r |sin(Δθ/2)|`（弦の長さ）。 -/
theorem dist2D_circularArcPoint (r θ₁ θ₂ : ℝ) (hr : 0 ≤ r) :
    dist2D (circularArcPoint r θ₁) (circularArcPoint r θ₂) =
      2 * r * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsub : circularArcPoint r θ₁ - circularArcPoint r θ₂ =
      mkPoint (r * Real.cos θ₁ - r * Real.cos θ₂) (r * Real.sin θ₁ - r * Real.sin θ₂) := by
    unfold circularArcPoint
    ext i
    fin_cases i <;> simp [mkPoint]
  have hhalf : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = 1 / 2 - Real.cos (θ₁ - θ₂) / 2 := by
    have := Real.sin_sq_eq_half_sub ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
    exact this
  have hsq : (r * Real.cos θ₁ - r * Real.cos θ₂) ^ 2 + (r * Real.sin θ₁ - r * Real.sin θ₂) ^ 2
      = (2 * r * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, hhalf, Real.cos_sub]
    nlinarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂]
  rw [dist2D, dist_eq_norm, hsub, norm_mkPoint, hsq,
    Real.sqrt_sq (by positivity)]

/-- **同じ円周上の 2 点の距離が `L` 以内なら、その間の弧長は `(π/2) L` 以下。**

Jordan の不等式 `(2/π) u ≤ sin u`（`0 ≤ u ≤ π/2`）による。 -/
theorem arc_le_of_dist_le {r θ₁ θ₂ L : ℝ} (hr : 0 ≤ r) (hθ : |θ₁ - θ₂| ≤ Real.pi)
    (h : dist2D (circularArcPoint r θ₁) (circularArcPoint r θ₂) ≤ L) :
    r * |θ₁ - θ₂| ≤ Real.pi / 2 * L := by
  have hpi := Real.pi_pos
  set u := |θ₁ - θ₂| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ Real.pi / 2 := by rw [hu]; linarith
  -- `|sin(Δθ/2)| = sin u`
  have habs : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin u := by
    rcases abs_cases (θ₁ - θ₂) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [hu, he]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by rw [← he]; linarith)
        (by rw [← he]; linarith))
    · rw [hu, he, show (-(θ₁ - θ₂)) / 2 = -((θ₁ - θ₂) / 2) by ring, Real.sin_neg,
        abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [abs_nonneg (θ₁ - θ₂), he])
        (by nlinarith [hθ, he])
  rw [dist2D_circularArcPoint r θ₁ θ₂ hr, habs] at h
  have hjordan : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hu2
  have hkey : 2 * r * (2 / Real.pi * u) ≤ L := by
    refine le_trans ?_ h
    have : (0 : ℝ) ≤ 2 * r := by linarith
    nlinarith [hjordan, this]
  rw [hu] at hkey
  have hne : Real.pi ≠ 0 := hpi.ne'
  field_simp at hkey
  nlinarith [hkey, hpi]

/-! ## 弦が半径より短いときの改善

`π/2` は半円（`Δθ = π`）でしか達成されない最悪値で、実際の公差は半径に比べて
ずっと小さい。弦が半径以下という穏やかな仮定を置くだけで中心角が `π/3` 以下に
制限され、係数は `π/2 ≈ 1.571` から `π/3 ≈ 1.047` に下がる（**1.5 倍の改善**）。
歯車では `L ≤ r_p` は自明に成り立つ（`L_max = m/4` に対し `r_p = m z / 2`）。 -/

/-- **区間を狭めた Jordan の不等式**: `0 ≤ u ≤ a ≤ π` なら `(sin a / a) u ≤ sin u`。

`sin` は `[0, π]` で凹で `sin 0 = 0` なので、原点と `(a, sin a)` を結ぶ弦は
グラフの下にある。`a = π/2` の場合が Mathlib の `Real.mul_le_sin`。 -/
theorem mul_div_le_sin {a u : ℝ} (ha : a ≤ Real.pi) (hu0 : 0 ≤ u) (hua : u ≤ a) :
    Real.sin a / a * u ≤ Real.sin u := by
  rcases eq_or_lt_of_le (hu0.trans hua) with ha0 | ha0
  · have hu : u = 0 := le_antisymm (by linarith) hu0
    simp [hu, ← ha0]
  · have ht0 : 0 ≤ u / a := div_nonneg hu0 ha0.le
    have ht1 : u / a ≤ 1 := (div_le_one ha0).2 hua
    have hx : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hy : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ha0.le, ha⟩
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 hx hy
      (by linarith : (0 : ℝ) ≤ 1 - u / a) ht0 (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hc
    rw [div_mul_cancel₀ _ ha0.ne'] at hc
    calc Real.sin a / a * u = u / a * Real.sin a := by field_simp
      _ ≤ Real.sin u := hc

/-- **弦が半径以下なら、弧長は `(π/3) L` 以下。**

弦 `2 r sin(Δθ/2) ≤ L ≤ r` から `sin(Δθ/2) ≤ 1/2`、したがって `Δθ/2 ≤ π/6`。
`[0, π/6]` に制限した Jordan の不等式 `(3/π) u ≤ sin u` を使う。 -/
theorem arc_le_of_dist_le_of_le_radius {r θ₁ θ₂ L : ℝ} (hr : 0 < r) (hL : L ≤ r)
    (hθ : |θ₁ - θ₂| ≤ Real.pi)
    (h : dist2D (circularArcPoint r θ₁) (circularArcPoint r θ₂) ≤ L) :
    r * |θ₁ - θ₂| ≤ Real.pi / 3 * L := by
  have hpi := Real.pi_pos
  set u := |θ₁ - θ₂| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ Real.pi / 2 := by rw [hu]; linarith
  have habs : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin u := by
    rcases abs_cases (θ₁ - θ₂) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [hu, he]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by rw [← he]; linarith)
        (by rw [← he]; linarith))
    · rw [hu, he, show (-(θ₁ - θ₂)) / 2 = -((θ₁ - θ₂) / 2) by ring, Real.sin_neg,
        abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [abs_nonneg (θ₁ - θ₂), he])
        (by nlinarith [hθ, he])
  rw [dist2D_circularArcPoint r θ₁ θ₂ hr.le, habs] at h
  have hsin : Real.sin u ≤ 1 / 2 := by nlinarith [h, hL, hr]
  have hu6 : u ≤ Real.pi / 6 := by
    by_contra hgt
    rw [not_le] at hgt
    have := Real.strictMonoOn_sin (a := Real.pi / 6) (b := u)
      ⟨by linarith, by linarith⟩ ⟨by linarith, hu2⟩ hgt
    rw [Real.sin_pi_div_six] at this
    linarith
  have hj := mul_div_le_sin (a := Real.pi / 6) (u := u) (by linarith) hu0 hu6
  rw [Real.sin_pi_div_six] at hj
  have hkey : 2 * r * (1 / 2 / (Real.pi / 6) * u) ≤ L := by
    refine le_trans ?_ h
    nlinarith [hj, hr]
  rw [hu] at hkey
  have hrw : 1 / 2 / (Real.pi / 6) = 3 / Real.pi := by
    field_simp
    ring
  rw [hrw] at hkey
  have : 3 / Real.pi * (|θ₁ - θ₂| / 2) * (2 * r) ≤ L := by linarith [hkey]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi] at this
  nlinarith [this, hpi]

/-! ## 実測歯厚の偏差 -/

/-- ピッチ円と左右のフランクの交点の極角から実測歯厚（弧長）を定める。 -/
noncomputable def measuredToothThickness (r θR θL : ℝ) : ℝ := r * (θR - θL)

/-- **実測歯厚の偏差の上界は `π L`。**

左右のフランクのピッチ円上の交点がそれぞれ公差 `L` 以内で動くとき、
実測歯厚の変化はこの範囲に収まる。 -/
theorem measuredToothThickness_deviation_le {r θR θR' θL θL' L : ℝ} (hr : 0 ≤ r)
    (hR : |θR - θR'| ≤ Real.pi) (hL : |θL - θL'| ≤ Real.pi)
    (hdR : dist2D (circularArcPoint r θR) (circularArcPoint r θR') ≤ L)
    (hdL : dist2D (circularArcPoint r θL) (circularArcPoint r θL') ≤ L) :
    |measuredToothThickness r θR θL - measuredToothThickness r θR' θL'| ≤ Real.pi * L := by
  have hbR := arc_le_of_dist_le hr hR hdR
  have hbL := arc_le_of_dist_le hr hL hdL
  have hexp : measuredToothThickness r θR θL - measuredToothThickness r θR' θL' =
      r * (θR - θR') - r * (θL - θL') := by
    unfold measuredToothThickness; ring
  rw [hexp]
  have h₁ : |r * (θR - θR')| ≤ Real.pi / 2 * L := by
    rw [abs_mul, abs_of_nonneg hr]; exact hbR
  have h₂ : |r * (θL - θL')| ≤ Real.pi / 2 * L := by
    rw [abs_mul, abs_of_nonneg hr]; exact hbL
  calc |r * (θR - θR') - r * (θL - θL')|
      ≤ |r * (θR - θR')| + |r * (θL - θL')| := abs_sub _ _
    _ ≤ Real.pi / 2 * L + Real.pi / 2 * L := add_le_add h₁ h₂
    _ = Real.pi * L := by ring

/-- **弦が半径以下のときの実測歯厚の偏差は `(2π/3) L` 以下。**

`measuredToothThickness_deviation_le` の係数 `π` を 1.5 倍改善した版。
歯車では `L ≤ r_p` は常に成り立つので、実務ではこちらが使える。 -/
theorem measuredToothThickness_deviation_le_of_le_radius {r θR θR' θL θL' L : ℝ} (hr : 0 < r)
    (hL : L ≤ r) (hR : |θR - θR'| ≤ Real.pi) (hL' : |θL - θL'| ≤ Real.pi)
    (hdR : dist2D (circularArcPoint r θR) (circularArcPoint r θR') ≤ L)
    (hdL : dist2D (circularArcPoint r θL) (circularArcPoint r θL') ≤ L) :
    |measuredToothThickness r θR θL - measuredToothThickness r θR' θL'| ≤
      2 * Real.pi / 3 * L := by
  have hbR := arc_le_of_dist_le_of_le_radius hr hL hR hdR
  have hbL := arc_le_of_dist_le_of_le_radius hr hL hL' hdL
  have hexp : measuredToothThickness r θR θL - measuredToothThickness r θR' θL' =
      r * (θR - θR') - r * (θL - θL') := by
    unfold measuredToothThickness; ring
  rw [hexp]
  have h₁ : |r * (θR - θR')| ≤ Real.pi / 3 * L := by
    rw [abs_mul, abs_of_nonneg hr.le]; exact hbR
  have h₂ : |r * (θL - θL')| ≤ Real.pi / 3 * L := by
    rw [abs_mul, abs_of_nonneg hr.le]; exact hbL
  calc |r * (θR - θR') - r * (θL - θL')|
      ≤ |r * (θR - θR')| + |r * (θL - θL')| := abs_sub _ _
    _ ≤ Real.pi / 3 * L + Real.pi / 3 * L := add_le_add h₁ h₂
    _ = 2 * Real.pi / 3 * L := by ring

/-- **導出した上界が `curveToothThicknessBudget` に一致する。**

`Tolerance/Deviation.lean` の予算がこの幾何的導出に裏付けられていることの確認。 -/
theorem measuredToothThickness_deviation_le_budget {r θR θR' θL θL' L : ℝ} (hr : 0 ≤ r)
    (hR : |θR - θR'| ≤ Real.pi) (hL : |θL - θL'| ≤ Real.pi)
    (hdR : dist2D (circularArcPoint r θR) (circularArcPoint r θR') ≤ L)
    (hdL : dist2D (circularArcPoint r θL) (circularArcPoint r θL') ≤ L) :
    |measuredToothThickness r θR θL - measuredToothThickness r θR' θL'| ≤
      curveToothThicknessBudget L :=
  measuredToothThickness_deviation_le hr hR hL hdR hdL

end GearMesh2D
