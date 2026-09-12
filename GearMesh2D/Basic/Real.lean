import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 2D 幾何の基本定義

`ℝ²` 上の点、距離、角度変換の補助。
-/

namespace GearMesh2D

/-- 2 次元ユークリッド空間上の点。 -/
abbrev Point2D := EuclideanSpace ℝ (Fin 2)

/-- 2 点間の距離。 -/
noncomputable def dist2D (p q : Point2D) : ℝ := dist p q

/-- 度からラジアンへ変換する。 -/
noncomputable def degToRad (deg : ℝ) : ℝ := deg * Real.pi / 180

/-- ラジアンから度へ変換する。 -/
noncomputable def radToDeg (rad : ℝ) : ℝ := rad * 180 / Real.pi

/-- 標準的な 2 次元ベクトル `(x, y)` を構築する。 -/
noncomputable def mkPoint (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

theorem dist2D_self (p : Point2D) : dist2D p p = 0 := by
  simp [dist2D]

theorem dist2D_comm (p q : Point2D) : dist2D p q = dist2D q p := by
  simp [dist2D, dist_comm]

theorem dist2D_nonneg (p q : Point2D) : 0 ≤ dist2D p q := by
  simp [dist2D, dist_nonneg]

theorem dist2D_le_add (p q r : Point2D) :
    dist2D p r ≤ dist2D p q + dist2D q r := by
  simpa [dist2D] using dist_triangle p q r

theorem norm_mkPoint (x y : ℝ) :
    ‖mkPoint x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [mkPoint, PiLp.norm_eq_of_L2, Fin.sum_univ_two, sq]

theorem dist2D_mkPoint_origin (x : ℝ) (hx : 0 ≤ x) :
    dist2D (mkPoint x 0) (mkPoint 0 0) = x := by
  rw [dist2D, dist_eq_norm]
  have h : mkPoint x 0 - mkPoint 0 0 = mkPoint x 0 := by
    ext i
    fin_cases i <;> simp [mkPoint]
  rw [h, norm_mkPoint]
  ring_nf
  rw [Real.sqrt_sq hx]

end GearMesh2D
