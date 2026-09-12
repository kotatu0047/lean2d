import GearMesh2D.Geometry.InvoluteArcLength

/-!
# involute の法線は基円に接する

involute 歯車が使われる理由そのもの。involute 曲線の **どの点でも法線が基円に
接する** ので、噛み合う 2 つの involute の共通法線は両基円の共通接線（作用線）に
固定される。接触点がどこにあっても作用線が動かないため、

* 伝達比が接触位置によらず一定
* 中心距離に誤差があっても伝達比が変わらない（基円半径が変わらないため）

という性質が出る。

## 内容

involute `γ(t) = r_b (cos t + t sin t, sin t - t cos t)` について

* 速度は `r_b t (cos t, sin t)` なので接線方向は `(cos t, sin t)`
  （`Geometry/InvoluteArcLength.lean`）
* 法線方向は `(-sin t, cos t)`
* 法線上の点 `F = r_b (cos t, sin t)` が基円上にあり、`OF` は法線に直交する

したがって `F` は原点から法線への垂線の足で、原点と法線の距離は `r_b`。
-/

namespace GearMesh2D

open RealInnerProductSpace

/-- involute の接線方向（単位ベクトル）`(cos t, sin t)`。 -/
noncomputable def involuteTangentDir (t : ℝ) : Point2D :=
  mkPoint (Real.cos t) (Real.sin t)

/-- involute の法線方向（単位ベクトル）`(-sin t, cos t)`。 -/
noncomputable def involuteNormalDir (t : ℝ) : Point2D :=
  mkPoint (-Real.sin t) (Real.cos t)

/-- 法線と基円の接点 `r_b (cos t, sin t)`。 -/
noncomputable def involuteNormalFoot (r_b t : ℝ) : Point2D :=
  circularArcPoint r_b t

/-- 点 `p` を通り方向 `d` の直線。 -/
def lineThrough (p d : Point2D) : Set Point2D :=
  {q | ∃ s : ℝ, q = p + s • d}

/-! ## 単位ベクトルであること -/

theorem norm_involuteTangentDir (t : ℝ) : ‖involuteTangentDir t‖ = 1 := by
  unfold involuteTangentDir
  rw [norm_mkPoint, show Real.cos t ^ 2 + Real.sin t ^ 2 = 1 from Real.cos_sq_add_sin_sq t]
  exact Real.sqrt_one

theorem norm_involuteNormalDir (t : ℝ) : ‖involuteNormalDir t‖ = 1 := by
  unfold involuteNormalDir
  rw [norm_mkPoint, show (-Real.sin t) ^ 2 + Real.cos t ^ 2 = 1 by
    nlinarith [Real.cos_sq_add_sin_sq t]]
  exact Real.sqrt_one

theorem inner_mkPoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkPoint x₁ y₁, mkPoint x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [mkPoint, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 接線方向と法線方向は直交する。 -/
theorem inner_tangent_normal (t : ℝ) :
    ⟪involuteTangentDir t, involuteNormalDir t⟫ = 0 := by
  unfold involuteTangentDir involuteNormalDir
  rw [inner_mkPoint]
  ring

/-! ## 速度と接線方向 -/

/-- 速度ベクトルは接線方向の `r_b t` 倍。 -/
theorem involuteVelocity_eq_smul (r_b t : ℝ) :
    involuteVelocity r_b t = (r_b * t) • involuteTangentDir t := by
  unfold involuteVelocity involuteTangentDir
  ext i
  fin_cases i <;> simp [mkPoint]

/-! ## 法線の基円への接触 -/

/-- 接点は基円上にある。 -/
theorem norm_involuteNormalFoot (r_b t : ℝ) (hr : 0 ≤ r_b) :
    ‖involuteNormalFoot r_b t‖ = r_b := by
  unfold involuteNormalFoot circularArcPoint
  rw [norm_mkPoint,
    show (r_b * Real.cos t) ^ 2 + (r_b * Real.sin t) ^ 2 = r_b ^ 2 by
      nlinarith [Real.cos_sq_add_sin_sq t],
    Real.sqrt_sq hr]

/-- **接点は involute 点から法線方向に `r_b t` 進んだところにある。** -/
theorem involuteNormalFoot_eq (r_b t : ℝ) :
    involuteNormalFoot r_b t = involutePoint r_b t + (r_b * t) • involuteNormalDir t := by
  unfold involuteNormalFoot circularArcPoint involutePoint involuteNormalDir
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

theorem involuteNormalFoot_mem_normalLine (r_b t : ℝ) :
    involuteNormalFoot r_b t ∈ lineThrough (involutePoint r_b t) (involuteNormalDir t) :=
  ⟨r_b * t, involuteNormalFoot_eq r_b t⟩

/-- **原点から接点へのベクトルは法線に直交する。**（接点が垂線の足であること。） -/
theorem inner_involuteNormalFoot_normalDir (r_b t : ℝ) :
    ⟪involuteNormalFoot r_b t, involuteNormalDir t⟫ = 0 := by
  unfold involuteNormalFoot circularArcPoint involuteNormalDir
  rw [inner_mkPoint]
  ring

/-! ## involute の特徴づけ（糸巻き） -/

/-- involute 点と接点の距離は `|r_b t|`。 -/
theorem dist_involutePoint_normalFoot (r_b t : ℝ) :
    dist2D (involutePoint r_b t) (involuteNormalFoot r_b t) = |r_b * t| := by
  have hsub : involutePoint r_b t - involuteNormalFoot r_b t =
      -((r_b * t) • involuteNormalDir t) := by
    rw [involuteNormalFoot_eq]
    module
  rw [dist2D, dist_eq_norm, hsub, norm_neg, norm_smul, norm_involuteNormalDir,
    mul_one, Real.norm_eq_abs]

/-- **involute の特徴づけ**: 基円に巻きつけた糸を巻き出したときの先端の軌跡。

接点 `F(t) = r_b (cos t, sin t)` から involute 点までの線分は

* 基円に接する（`F` から見て半径方向と直交する）
* 長さが基円の弧長 `r_b t` に等しい

involute が「糸巻き曲線」であることの形式化。 -/
theorem involute_string_property (r_b t : ℝ) (hr : 0 ≤ r_b) (ht : 0 ≤ t) :
    dist2D (involutePoint r_b t) (involuteNormalFoot r_b t) = r_b * t ∧
      ⟪involuteNormalFoot r_b t,
        involutePoint r_b t - involuteNormalFoot r_b t⟫ = 0 := by
  refine ⟨by rw [dist_involutePoint_normalFoot, abs_of_nonneg (by positivity)], ?_⟩
  have hsub : involutePoint r_b t - involuteNormalFoot r_b t =
      -((r_b * t) • involuteNormalDir t) := by
    rw [involuteNormalFoot_eq]
    module
  rw [hsub, inner_neg_right, real_inner_smul_right, inner_involuteNormalFoot_normalDir,
    mul_zero, neg_zero]

/-- 巻き出した糸の長さは involute の弧長の増分ではなく、曲率半径に等しい。

`‖γ'(t)‖ = r_b t` （`norm_involuteVelocity`）がちょうどこの長さになる。 -/
theorem norm_involuteVelocity_eq_dist_normalFoot (r_b t : ℝ) :
    ‖involuteVelocity r_b t‖ = dist2D (involutePoint r_b t) (involuteNormalFoot r_b t) := by
  rw [norm_involuteVelocity, dist_involutePoint_normalFoot, abs_mul]

/-- **involute のどの点でも、法線と原点の距離は基円半径 `r_b` に等しい。**

すなわち法線は常に基円に接する。involute 歯車の伝達比が接触位置や中心距離の
誤差によらず一定である理由。 -/
theorem infDist_origin_normalLine (r_b t : ℝ) (hr : 0 ≤ r_b) :
    Metric.infDist (0 : Point2D) (lineThrough (involutePoint r_b t) (involuteNormalDir t))
      = r_b := by
  have hF := involuteNormalFoot_mem_normalLine r_b t
  have hFnorm := norm_involuteNormalFoot r_b t hr
  have hne : (lineThrough (involutePoint r_b t) (involuteNormalDir t)).Nonempty := ⟨_, hF⟩
  refine le_antisymm ?_ ?_
  · -- 接点までの距離が `r_b`
    calc Metric.infDist (0 : Point2D) _ ≤ dist (0 : Point2D) (involuteNormalFoot r_b t) :=
          Metric.infDist_le_dist_of_mem hF
      _ = r_b := by rw [dist_zero_left, hFnorm]
  · -- どの点も `r_b` 以上離れている（三平方の定理）
    rw [Metric.le_infDist hne]
    rintro q ⟨s, rfl⟩
    have hdecomp : involutePoint r_b t + s • involuteNormalDir t =
        involuteNormalFoot r_b t + (s - r_b * t) • involuteNormalDir t := by
      rw [involuteNormalFoot_eq]
      module
    rw [dist_zero_left, hdecomp]
    have horth : ⟪involuteNormalFoot r_b t, (s - r_b * t) • involuteNormalDir t⟫ = 0 := by
      rw [real_inner_smul_right, inner_involuteNormalFoot_normalDir, mul_zero]
    have hpyth := norm_add_sq_real (involuteNormalFoot r_b t) ((s - r_b * t) • involuteNormalDir t)
    rw [horth] at hpyth
    have : r_b ^ 2 ≤ ‖involuteNormalFoot r_b t + (s - r_b * t) • involuteNormalDir t‖ ^ 2 := by
      rw [hpyth, hFnorm]
      nlinarith [norm_nonneg ((s - r_b * t) • involuteNormalDir t), sq_nonneg r_b]
    nlinarith [this, norm_nonneg (involuteNormalFoot r_b t +
      (s - r_b * t) • involuteNormalDir t), hr]

end GearMesh2D
