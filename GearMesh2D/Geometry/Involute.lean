import GearMesh2D.Basic.Curve2D
import GearMesh2D.Geometry.CircularArc
import GearMesh2D.Geometry.Transform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Involute 歯廓曲線

基円半径 `r_b` に対する involute 曲線:

`γ(t) = r_b * (cos(t) + t * sin(t), sin(t) - t * cos(t))`
-/

namespace GearMesh2D

open RigidTransform

/-- 基円半径 `r_b` とパラメータ `t` から involute 上の点を返す。 -/
noncomputable def involutePoint (r_b t : ℝ) : Point2D :=
  let c := Real.cos t
  let s := Real.sin t
  mkPoint (r_b * (c + t * s)) (r_b * (s - t * c))

/-- involute 曲線を `ParamCurve` として構築する。 -/
noncomputable def involuteCurve (r_b tMin tMax : ℝ) (h : tMin ≤ tMax) : ParamCurve where
  γ := involutePoint r_b
  tMin := tMin
  tMax := tMax
  tMin_le_tMax := h

theorem involutePoint_zero (r_b : ℝ) :
    involutePoint r_b 0 = mkPoint r_b 0 := by
  simp [involutePoint, mkPoint, Real.cos_zero, Real.sin_zero]

/-- involute 曲線は `t = 0` で基円上に始まる。 -/
theorem involute_on_base_circle (r_b : ℝ) (hr : 0 < r_b) :
    dist2D (involutePoint r_b 0) origin = r_b := by
  rw [involutePoint_zero, origin]
  exact dist2D_mkPoint_origin r_b (le_of_lt hr)

/-- involute 上の点の原点からの距離の二乗は `r_b² (1 + t²)`。 -/
theorem involutePoint_norm_sq (r_b t : ℝ) :
    ‖involutePoint r_b t‖ ^ 2 = r_b ^ 2 * (1 + t ^ 2) := by
  let x := r_b * (Real.cos t + t * Real.sin t)
  let y := r_b * (Real.sin t - t * Real.cos t)
  have hdef : involutePoint r_b t = mkPoint x y := by unfold involutePoint; rfl
  rw [hdef, norm_mkPoint, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  unfold x y
  nlinarith [htrig, sq_nonneg (r_b * Real.cos t), sq_nonneg (r_b * Real.sin t), sq_nonneg (r_b * t)]

/-- `r_b > 0` のとき、involute 点は原点から `r_b √(1 + t²)` の距離にある。 -/
theorem involutePoint_dist_origin (r_b t : ℝ) (hr : 0 < r_b) :
    dist2D (involutePoint r_b t) origin = r_b * Real.sqrt (1 + t ^ 2) := by
  have hsq : ‖involutePoint r_b t‖ ^ 2 = r_b ^ 2 * (1 + t ^ 2) := involutePoint_norm_sq r_b t
  have hsub : involutePoint r_b t - origin = involutePoint r_b t := by
    ext i
    fin_cases i <;> simp [origin, mkPoint, involutePoint]
  rw [dist2D, dist_eq_norm, hsub, ← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_mul (sq_nonneg r_b), Real.sqrt_sq (le_of_lt hr)]

/-- `x > 0` のとき involute 点は極座標（半径 `r_b √(1+t²)`、角 `arctan(y/x)`）で表せる。 -/
theorem involutePoint_eq_circularArcPoint (r_b t : ℝ) (hr : 0 < r_b)
    (hx : 0 < (involutePoint r_b t) 0) :
    involutePoint r_b t =
      circularArcPoint (r_b * Real.sqrt (1 + t ^ 2))
        (Real.arctan ((involutePoint r_b t) 1 / (involutePoint r_b t) 0)) := by
  let x := r_b * (Real.cos t + t * Real.sin t)
  let y := r_b * (Real.sin t - t * Real.cos t)
  have hx' : 0 < x := by simpa [involutePoint, mkPoint] using hx
  have hpt : involutePoint r_b t = mkPoint x y := by unfold involutePoint; rfl
  have hr' : 0 < r_b * Real.sqrt (1 + t ^ 2) :=
    mul_pos hr (Real.sqrt_pos.mpr (by nlinarith))
  have hsq : x ^ 2 + y ^ 2 = (r_b * Real.sqrt (1 + t ^ 2)) ^ 2 := by
    have hn := involutePoint_norm_sq r_b t
    rw [hpt, norm_mkPoint, Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))] at hn
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by nlinarith)]
  have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) = r_b * Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq (le_of_lt hr'), hsq, Real.sqrt_sq (le_of_lt hr')]
  have harctan :
      Real.arctan ((involutePoint r_b t) 1 / (involutePoint r_b t) 0) = Real.arctan (y / x) := by
    rw [hpt]
    simp [mkPoint]
  have hmain : mkPoint x y =
      circularArcPoint (r_b * Real.sqrt (1 + t ^ 2)) (Real.arctan (y / x)) := by
    rw [circularArcPoint_arctan (r_b * Real.sqrt (1 + t ^ 2)) x y hx']
    ext i
    fin_cases i <;> simp [mkPoint] <;> field_simp <;> rw [hsqrt] <;> ring
  rw [hpt]
  trans circularArcPoint (r_b * Real.sqrt (1 + t ^ 2)) (Real.arctan (y / x))
  · exact hmain
  · exact congr_arg _ harctan.symm

end GearMesh2D
