import GearMesh2D.Geometry.GearProfile
import GearMesh2D.Geometry.InvoluteFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# involute と同心円の交点

`Tolerance/ToothThickness.lean` の実測歯厚は「ピッチ円と歯廓の交点」を前提に
していたが、その交点の存在と一意性は未証明だった。ここでそれを与える。

involute 上の点の原点からの距離は `r_b √(1 + t²)` で、`t ≥ 0` について狭義単調
増加する。したがって半径 `r ≥ r_b` の円との交点はちょうど 1 つで、パラメータは

`t = √((r / r_b)² - 1)`

と閉じた式で書ける。とくに標準歯車では基円半径が `r_b = r_p cos α` なので、
**ピッチ円との交点は `t = tan α`** になる（圧力角の幾何的意味）。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- 半径 `r` の同心円と involute の交点のパラメータ `t = √((r/r_b)² - 1)`。 -/
noncomputable def involuteParamAtRadius (r_b r : ℝ) : ℝ :=
  Real.sqrt ((r / r_b) ^ 2 - 1)

theorem involuteParamAtRadius_nonneg (r_b r : ℝ) : 0 ≤ involuteParamAtRadius r_b r :=
  Real.sqrt_nonneg _

/-- **involute は半径 `r ≥ r_b` の円とパラメータ `involuteParamAtRadius r_b r` で交わる。** -/
theorem dist_involutePoint_involuteParamAtRadius (r_b r : ℝ) (hb : 0 < r_b) (hr : r_b ≤ r) :
    dist2D (involutePoint r_b (involuteParamAtRadius r_b r)) origin = r := by
  have hrpos : 0 < r := lt_of_lt_of_le hb hr
  have hratio : 1 ≤ r / r_b := (one_le_div hb).mpr hr
  have hnonneg : 0 ≤ (r / r_b) ^ 2 - 1 := by nlinarith [hratio]
  rw [involutePoint_dist_origin r_b _ hb]
  have hsq : 1 + involuteParamAtRadius r_b r ^ 2 = (r / r_b) ^ 2 := by
    unfold involuteParamAtRadius
    rw [Real.sq_sqrt hnonneg]
    ring
  rw [hsq, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hb.ne']

/-- 原点からの距離はパラメータについて（`t ≥ 0` で）狭義単調増加。 -/
theorem dist_involutePoint_strictMonoOn (r_b : ℝ) (hb : 0 < r_b) :
    StrictMonoOn (fun t => dist2D (involutePoint r_b t) origin) (Set.Ici 0) := by
  intro t₁ h₁ t₂ h₂ hlt
  simp only [Set.mem_Ici] at h₁ h₂
  simp only [involutePoint_dist_origin r_b _ hb]
  refine mul_lt_mul_of_pos_left ?_ hb
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [h₁, hlt])

/-- **交点のパラメータは一意。** -/
theorem involuteParam_unique {r_b t₁ t₂ : ℝ} (hb : 0 < r_b) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (h : dist2D (involutePoint r_b t₁) origin = dist2D (involutePoint r_b t₂) origin) :
    t₁ = t₂ :=
  (dist_involutePoint_strictMonoOn r_b hb).injOn h₁ h₂ h

/-- 交点のパラメータは `involuteParamAtRadius` で与えられるものに限る。 -/
theorem eq_involuteParamAtRadius {r_b r t : ℝ} (hb : 0 < r_b) (hr : r_b ≤ r) (ht : 0 ≤ t)
    (h : dist2D (involutePoint r_b t) origin = r) :
    t = involuteParamAtRadius r_b r :=
  involuteParam_unique hb ht (involuteParamAtRadius_nonneg r_b r)
    (by rw [h, dist_involutePoint_involuteParamAtRadius r_b r hb hr])

/-! ## involute の極形式 -/

/-- **involute の極形式**: 半径 `r_b √(1 + t²)`、極角 `φ(t) = t - arctan t`。 -/
theorem involutePoint_eq_circularArcPoint_polar (r_b t : ℝ) :
    involutePoint r_b t =
      circularArcPoint (r_b * Real.sqrt (1 + t ^ 2)) (t - Real.arctan t) := by
  have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
  unfold involutePoint circularArcPoint
  ext i
  fin_cases i <;>
    simp [mkPoint, Real.cos_sub, Real.sin_sub, Real.cos_arctan, Real.sin_arctan] <;>
    field_simp

/-! ## 歯車への適用 -/

/-- 基円はピッチ円の内側。 -/
theorem baseRadius_le_pitchRadius (g : GearProfile) : baseRadius g ≤ pitchRadius g := by
  have hp := pitchRadius_nonneg g
  unfold baseRadius
  nlinarith [Real.cos_le_one g.pressureAngle, hp]

/-- **標準歯車の involute はピッチ円とパラメータ `t = tan α` で交わる。**

圧力角 `α` の幾何的な意味そのもの。 -/
theorem involuteParamAtRadius_pitchRadius (g : GearProfile) :
    involuteParamAtRadius (baseRadius g) (pitchRadius g) = Real.tan g.pressureAngle := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hp : 0 < pitchRadius g := by
    unfold baseRadius at hb
    nlinarith [hb, hcos, pitchRadius_nonneg g]
  have hratio : pitchRadius g / baseRadius g = 1 / Real.cos g.pressureAngle := by
    unfold baseRadius
    field_simp
  have htan : 0 ≤ Real.tan g.pressureAngle :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two g.pressureAngle_pos
      g.pressureAngle_lt_pi_div_two).le
  unfold involuteParamAtRadius
  rw [hratio, ← Real.sqrt_sq htan]
  congr 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq g.pressureAngle]

/-- 歯頂円との交点は `involuteTMax`（既存の定義と一致する）。 -/
theorem involuteTMax_eq_involuteParamAtRadius (g : GearProfile) :
    involuteTMax g = involuteParamAtRadius (baseRadius g) (addendumRadius g) := rfl

end GearMesh2D
