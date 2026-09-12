import GearMesh2D.Geometry.GearProfile
import GearMesh2D.Basic.ArcLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# involute の弧長

`Basic/ArcLength.lean` の弧長は全変動による定義で、区分的な曲線にも使えるが
値を計算しにくい。involute 区間は滑らかなので、速さの積分による閉じた式が出る。

involute `γ(t) = r_b (cos t + t sin t, sin t - t cos t)` の速度は

`γ'(t) = r_b t (cos t, sin t)`

で、速さは `r_b |t|`。これは「基円から巻き出した糸の長さ」そのもので、
糸の先端が糸に垂直に動くという involute の定義を反映している。したがって

`∫₀^T ‖γ'(t)‖ dt = r_b T² / 2`
-/

namespace GearMesh2D

open GearProfile

/-- involute の速度ベクトル `r_b t (cos t, sin t)`。 -/
noncomputable def involuteVelocity (r_b t : ℝ) : Point2D :=
  mkPoint (r_b * t * Real.cos t) (r_b * t * Real.sin t)

theorem hasDerivAt_involutePoint_fst (r_b t : ℝ) :
    HasDerivAt (fun s => involutePoint r_b s 0) (involuteVelocity r_b t 0) t := by
  have hbase : HasDerivAt (fun s : ℝ => Real.cos s + s * Real.sin s)
      (-Real.sin t + (1 * Real.sin t + t * Real.cos t)) t :=
    (Real.hasDerivAt_cos t).add ((hasDerivAt_id t).mul (Real.hasDerivAt_sin t))
  have h := hbase.const_mul r_b
  have hfun : (fun s : ℝ => involutePoint r_b s 0) =
      fun s : ℝ => r_b * (Real.cos s + s * Real.sin s) := by
    funext s; simp [involutePoint, mkPoint]
  have hval : involuteVelocity r_b t 0 =
      r_b * (-Real.sin t + (1 * Real.sin t + t * Real.cos t)) := by
    simp [involuteVelocity, mkPoint]; ring
  rw [hfun, hval]
  exact h

theorem hasDerivAt_involutePoint_snd (r_b t : ℝ) :
    HasDerivAt (fun s => involutePoint r_b s 1) (involuteVelocity r_b t 1) t := by
  have hbase : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s)
      (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
    (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
  have h := hbase.const_mul r_b
  have hfun : (fun s : ℝ => involutePoint r_b s 1) =
      fun s : ℝ => r_b * (Real.sin s - s * Real.cos s) := by
    funext s; simp [involutePoint, mkPoint]
  have hval : involuteVelocity r_b t 1 =
      r_b * (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) := by
    simp [involuteVelocity, mkPoint]; ring
  rw [hfun, hval]
  exact h

/-- **involute の速さは `r_b |t|`**（基円から巻き出した糸の長さに等しい）。 -/
theorem norm_involuteVelocity (r_b t : ℝ) : ‖involuteVelocity r_b t‖ = |r_b| * |t| := by
  unfold involuteVelocity
  rw [norm_mkPoint]
  have htrig := Real.cos_sq_add_sin_sq t
  have habs : (|r_b| * |t|) ^ 2 = r_b ^ 2 * t ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
  have hsq : (r_b * t * Real.cos t) ^ 2 + (r_b * t * Real.sin t) ^ 2 = (|r_b| * |t|) ^ 2 := by
    rw [habs]
    nlinarith [htrig]
  rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg r_b) (abs_nonneg t))]

theorem norm_involuteVelocity_of_nonneg {r_b t : ℝ} (hr : 0 ≤ r_b) (ht : 0 ≤ t) :
    ‖involuteVelocity r_b t‖ = r_b * t := by
  rw [norm_involuteVelocity, abs_of_nonneg hr, abs_of_nonneg ht]

/-- **involute の弧長は `r_b T² / 2`。** -/
theorem involute_arcLength (r_b T : ℝ) (hr : 0 ≤ r_b) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖involuteVelocity r_b t‖ = r_b * T ^ 2 / 2 := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) T, ‖involuteVelocity r_b t‖ = r_b * t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact norm_involuteVelocity_of_nonneg hr ht.1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_id]
  ring

/-- 歯車のインボリュート・フランクの弧長は `r_b t_max² / 2`。 -/
theorem gear_involute_flank_arcLength (g : GearProfile) (hb : 0 ≤ baseRadius g) :
    ∫ t in (0 : ℝ)..involuteTMax g, ‖involuteVelocity (baseRadius g) t‖ =
      baseRadius g * involuteTMax g ^ 2 / 2 :=
  involute_arcLength _ _ hb (involuteTMax_nonneg g)

end GearMesh2D
