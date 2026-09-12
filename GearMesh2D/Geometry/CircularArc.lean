import GearMesh2D.Basic.Curve2D
import GearMesh2D.Geometry.Transform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 円弧曲線

歯頂円・歯底円アークのパラメータ表示。
-/

namespace GearMesh2D

open RigidTransform

/-- 原点中心・半径 `r`・極角 `θ` の点。 -/
noncomputable def circularArcPoint (r θ : ℝ) : Point2D :=
  mkPoint (r * Real.cos θ) (r * Real.sin θ)

/-- 極角 `θ₀` から `θ₁` への円弧（`t ∈ [0, 1]`）。 -/
noncomputable def circularArc01 (r θ₀ θ₁ : ℝ) : ParamCurve where
  γ := fun t => circularArcPoint r (θ₀ + t * (θ₁ - θ₀))
  tMin := 0
  tMax := 1
  tMin_le_tMax := by norm_num

theorem circularArc01_start (r θ₀ θ₁ : ℝ) :
    (circularArc01 r θ₀ θ₁).γ 0 = circularArcPoint r θ₀ := by
  simp [circularArc01, circularArcPoint]

theorem circularArc01_end (r θ₀ θ₁ : ℝ) :
    (circularArc01 r θ₀ θ₁).γ 1 = circularArcPoint r θ₁ := by
  simp [circularArc01, circularArcPoint]

theorem sqrt_mul_self_sqrt_div (x y : ℝ) (hx : 0 < x) :
    x * Real.sqrt ((x ^ 2 + y ^ 2) / x ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) := by
  have hz : x ^ 2 + y ^ 2 = x ^ 2 * ((x ^ 2 + y ^ 2) / x ^ 2) := by field_simp [hx.ne']
  conv_rhs => rw [hz]
  rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq (le_of_lt hx)]

theorem cos_arctan_div (x y : ℝ) (hx : 0 < x) :
    Real.cos (Real.arctan (y / x)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Real.cos_arctan]
  field_simp [hx.ne']
  exact (sqrt_mul_self_sqrt_div x y hx).symm

theorem sin_arctan_div (x y : ℝ) (hx : 0 < x) :
    Real.sin (Real.arctan (y / x)) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Real.sin_arctan]
  field_simp [hx.ne']
  rw [← sqrt_mul_self_sqrt_div x y hx]
  ring_nf

/-- `x > 0` のとき、極角 `arctan(y/x)` で円弧点を復元できる。 -/
theorem circularArcPoint_arctan (r x y : ℝ) (hx : 0 < x) :
    circularArcPoint r (Real.arctan (y / x)) =
      mkPoint (r * x / Real.sqrt (x ^ 2 + y ^ 2)) (r * y / Real.sqrt (x ^ 2 + y ^ 2)) := by
  unfold circularArcPoint
  ext i
  fin_cases i <;> simp [mkPoint, cos_arctan_div x y hx, sin_arctan_div x y hx] <;> ring_nf

end GearMesh2D
