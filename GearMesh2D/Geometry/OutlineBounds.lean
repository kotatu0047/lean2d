import GearMesh2D.Geometry.ClosedTooth

/-!
# 歯廓の半径範囲

`Meshing/Region.lean` の `tipEnvelope`（歯頂円の内側）が歯車の材料を本当に
囲んでいることを、構成した閉曲線歯廓について証明する。

つまり 1 歯分の閉曲線 `closedToothCurve` 上のすべての点について

`‖γ s‖ ≤ r_a`

が成り立つ（`ClosedToothHypotheses` と `0 ≤ r_d` の下で）。下限側は基円が
歯底円より外にある場合（`r_d ≤ r_b`）に `r_d ≤ ‖γ s‖` となる。

これにより「半径の不等式」だった非干渉条件が、実際の歯廓形状に対する
領域の主張につながる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## ノルムの基本補題 -/

theorem origin_eq_zero : (origin : Point2D) = 0 := by
  ext i; fin_cases i <;> simp [origin, mkPoint]

theorem dist2D_origin (p : Point2D) : dist2D p origin = ‖p‖ := by
  rw [dist2D, origin_eq_zero, dist_zero_right]

/-- 円弧上の点のノルムは半径そのもの。 -/
theorem norm_circularArcPoint (r θ : ℝ) (hr : 0 ≤ r) : ‖circularArcPoint r θ‖ = r := by
  unfold circularArcPoint
  rw [norm_mkPoint]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [h, Real.sqrt_sq hr]

theorem rotatePoint_mkPoint (θ x y : ℝ) :
    rotatePoint θ (mkPoint x y) =
      mkPoint (Real.cos θ * x - Real.sin θ * y) (Real.sin θ * x + Real.cos θ * y) := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply origin
  ext i; fin_cases i <;> simp [mkPoint]

/-- 回転はノルムを変えない。 -/
theorem norm_rotatePoint (θ : ℝ) (p : Point2D) : ‖rotatePoint θ p‖ = ‖p‖ := by
  have hp : p = mkPoint (p 0) (p 1) := by
    ext i; fin_cases i <;> simp [mkPoint]
  rw [hp, rotatePoint_mkPoint, norm_mkPoint, norm_mkPoint]
  congr 1
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- x 軸対称もノルムを変えない。 -/
theorem norm_mirrorInvolutePoint (r_b t : ℝ) :
    ‖mirrorInvolutePoint r_b t‖ = ‖involutePoint r_b t‖ := by
  have hi : involutePoint r_b t = mkPoint (involutePoint r_b t 0) (involutePoint r_b t 1) := by
    ext i; fin_cases i <;> simp [mkPoint]
  unfold mirrorInvolutePoint
  rw [norm_mkPoint]
  conv_rhs => rw [hi]
  rw [norm_mkPoint]
  ring_nf

theorem norm_involutePoint (r_b t : ℝ) (hr : 0 < r_b) :
    ‖involutePoint r_b t‖ = r_b * Real.sqrt (1 + t ^ 2) := by
  rw [← dist2D_origin, involutePoint_dist_origin r_b t hr]

/-! ## involute 部分の半径範囲 -/

/-- `t ∈ [0, t_max]` の involute 点は歯頂円の内側。 -/
theorem involute_norm_le_addendum (g : GearProfile) (h : ClosedToothHypotheses g) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ involuteTMax g) :
    ‖involutePoint (baseRadius g) t‖ ≤ addendumRadius g := by
  rw [norm_involutePoint _ _ h.base_pos]
  have htip : baseRadius g * Real.sqrt (1 + involuteTMax g ^ 2) = addendumRadius g := by
    rw [← norm_involutePoint _ _ h.base_pos, ← dist2D_origin]
    exact ClosedToothHypotheses.tip_on_addendum g h
  rw [← htip]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by nlinarith [ht0, ht])) h.base_pos.le

/-- involute 点は基円の外側。 -/
theorem involute_norm_ge_base (g : GearProfile) (h : ClosedToothHypotheses g) (t : ℝ) :
    baseRadius g ≤ ‖involutePoint (baseRadius g) t‖ := by
  rw [norm_involutePoint _ _ h.base_pos]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity),
    Real.sqrt_nonneg (1 + t ^ 2), h.base_pos]

/-! ## 半径方向線分の範囲 -/

theorem norm_radialSegmentPoint (r₀ r₁ θ u : ℝ) (h : 0 ≤ r₀ + u * (r₁ - r₀)) :
    ‖radialSegmentPoint r₀ r₁ θ u‖ = r₀ + u * (r₁ - r₀) :=
  norm_circularArcPoint _ _ h

theorem radialSegment_le {r₀ r₁ R u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : r₀ ≤ R) (h₁ : r₁ ≤ R) : r₀ + u * (r₁ - r₀) ≤ R := by nlinarith

theorem radialSegment_ge {r₀ r₁ R u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : R ≤ r₀) (h₁ : R ≤ r₁) : R ≤ r₀ + u * (r₁ - r₀) := by nlinarith

theorem radialSegment_nonneg {r₀ r₁ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) : 0 ≤ r₀ + u * (r₁ - r₀) := by nlinarith

theorem norm_radialSegment_le {r₀ r₁ R θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (hR₀ : r₀ ≤ R) (hR₁ : r₁ ≤ R) :
    ‖radialSegmentPoint r₀ r₁ θ u‖ ≤ R := by
  rw [norm_radialSegmentPoint _ _ _ _ (radialSegment_nonneg hu0 hu1 h₀ h₁)]
  exact radialSegment_le hu0 hu1 hR₀ hR₁

theorem norm_radialSegment_ge {r₀ r₁ R θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (hR₀ : R ≤ r₀) (hR₁ : R ≤ r₁) :
    R ≤ ‖radialSegmentPoint r₀ r₁ θ u‖ := by
  rw [norm_radialSegmentPoint _ _ _ _ (radialSegment_nonneg hu0 hu1 h₀ h₁)]
  exact radialSegment_ge hu0 hu1 hR₀ hR₁

/-! ## 各区間の半径範囲 -/

/-- 右フランク上の点は歯頂円の内側。 -/
theorem rightFlank_norm_le (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖g.rightFlankγ u‖ ≤ addendumRadius g := by
  have hd := (addendumRadius_gt_dedendumRadius g).le
  have htM := involuteTMax_nonneg g
  simp only [rightFlankγ]
  split_ifs with hc
  · exact norm_radialSegment_le (by linarith) (by linarith) hd0 h.base_pos.le hd
      h.base_lt_addendum.le
  · rw [norm_rotatePoint]
    refine involute_norm_le_addendum g h ?_ ?_
    · have : 0 ≤ (u - 1 / 5) / (4 / 5) := by
        apply div_nonneg <;> [linarith; norm_num]
      positivity
    · have hle : (u - 1 / 5) / (4 / 5) ≤ 1 := by
        rw [div_le_one (by norm_num)]; linarith
      nlinarith [htM, hle]

/-- 歯頂アーク上の点のノルムは歯頂円半径そのもの。 -/
theorem addendumArc_norm (g : GearProfile) (h : ClosedToothHypotheses g) (u : ℝ) :
    ‖g.addendumArcγ u‖ = addendumRadius g := by
  simp only [addendumArcγ]
  exact norm_circularArcPoint _ _ h.addendum_pos.le

/-- 左フランク上の点は歯頂円の内側。 -/
theorem leftFlank_norm_le (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖g.leftFlankγ u‖ ≤ addendumRadius g := by
  have hd := (addendumRadius_gt_dedendumRadius g).le
  have htM := involuteTMax_nonneg g
  simp only [leftFlankγ]
  split_ifs with hc
  · rw [norm_rotatePoint, norm_mirrorInvolutePoint]
    refine involute_norm_le_addendum g h ?_ ?_
    · have hle : u / (4 / 5) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
      have : 0 ≤ 1 - u / (4 / 5) := by linarith
      positivity
    · have : 0 ≤ u / (4 / 5) := by apply div_nonneg <;> [linarith; norm_num]
      nlinarith [htM]
  · exact norm_radialSegment_le (by linarith) (by linarith) h.base_pos.le hd0
      h.base_lt_addendum.le hd

/-- 歯底溝アーク上の点のノルムは歯底円半径そのもの。 -/
theorem rootGapArc_norm (g : GearProfile) (hd0 : 0 ≤ dedendumRadius g) (u : ℝ) :
    ‖g.rootGapArcγ u‖ = dedendumRadius g := by
  simp only [rootGapArcγ]
  exact norm_circularArcPoint _ _ hd0

/-! ## 閉曲線歯廓全体の半径範囲 -/

/-- **1 歯分の閉曲線歯廓は歯頂円の内側に収まる。**

`Meshing/Region.lean` の `tipEnvelope` が実際に歯廓を囲むことの根拠。

`s ≤ 4` は定義域を表す仮定で、証明には使わない（`s > 3` は歯底溝アークに
落ちて半径 `r_d` になるため）。 -/
theorem closedTooth_norm_le (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) {s : ℝ} (hs0 : 0 ≤ s) (_hs4 : s ≤ 4) :
    ‖(closedToothCurve g).γ s‖ ≤ addendumRadius g := by
  have hd := (addendumRadius_gt_dedendumRadius g).le
  have hu : (s - 0) / (4 - 0) * 4 = s := by ring
  simp only [closedToothCurve, piecewiseCurve4, hu]
  split_ifs with h1 h2 h3
  · exact rightFlank_norm_le g h hd0 hs0 h1
  · exact (addendumArc_norm g h (s - 1)).le
  · exact leftFlank_norm_le g h hd0 (by linarith) (by linarith)
  · rw [rootGapArc_norm g hd0]
    exact hd

/-- 歯廓は歯底円の外側にも収まる（基円が歯底円の外にある場合）。 -/
theorem closedTooth_norm_ge (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) (hdb : dedendumRadius g ≤ baseRadius g)
    {s : ℝ} (hs0 : 0 ≤ s) (_hs4 : s ≤ 4) :
    dedendumRadius g ≤ ‖(closedToothCurve g).γ s‖ := by
  have hd := (addendumRadius_gt_dedendumRadius g).le
  have hu : (s - 0) / (4 - 0) * 4 = s := by ring
  simp only [closedToothCurve, piecewiseCurve4, hu]
  split_ifs with h1 h2 h3
  · simp only [rightFlankγ]
    split_ifs with hc
    · exact norm_radialSegment_ge (by linarith) (by linarith) hd0 h.base_pos.le le_rfl hdb
    · rw [norm_rotatePoint]
      exact le_trans hdb (involute_norm_ge_base g h _)
  · rw [addendumArc_norm g h]; exact hd
  · simp only [leftFlankγ]
    split_ifs with hc
    · rw [norm_rotatePoint, norm_mirrorInvolutePoint]
      exact le_trans hdb (involute_norm_ge_base g h _)
    · exact norm_radialSegment_ge (by linarith) (by linarith) h.base_pos.le hd0 hdb le_rfl
  · rw [rootGapArc_norm g hd0]

end GearMesh2D
