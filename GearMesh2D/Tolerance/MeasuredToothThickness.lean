import GearMesh2D.Geometry.PitchCrossing

/-!
# 実測歯厚を公差定理に組み込む

`Tolerance/ToothThickness.lean` は「ピッチ円上の 2 点が公差 `L` 以内で動くとき
歯厚の偏差は `π L` 以下」という **抽象的な** 上界を与え、
`Geometry/PitchCrossing.lean` はノミナル歯廓のピッチ円交点が極角 `±π/(2z)` に
あり歯厚が設計値 `π m / 2` に一致することを示した。ここで両者をつなぐ。

## 内容

実歯車の歯廓がノミナル歯廓の公差 `L` 以内にあるとき、そのピッチ円交点
`p_R`, `p_L`（ピッチ円上の点であること以外は任意）に対して

* 交点を極形式 `circularArcPoint r_p θ` で表せること（`exists_circularArcPoint`）
* 基準角の近く（`|θ - θ₀| ≤ π`）に代表元を取れること（`exists_circularArcPoint_near`）

を示し、そこから

`|実測歯厚 - 設計歯厚| ≤ π L = curveToothThicknessBudget L`

を導く。半径オフセット `δ_a` / `δ_d` はピッチ円上の歯厚に影響しないので、
歯厚の予算はこの一本だけ。これで `Tolerance/Deviation.lean` の歯厚予算が、
**定義ではなく実測量に対する定理** になる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## 極形式の存在 -/

/-- 円周上の点は極形式で表せる。 -/
theorem exists_circularArcPoint {r : ℝ} (hr : 0 ≤ r) {p : Point2D}
    (h : dist2D p origin = r) : ∃ θ : ℝ, p = circularArcPoint r θ := by
  have hp : p = mkPoint (p 0) (p 1) := by
    ext i; fin_cases i <;> simp [mkPoint]
  have hnorm : ‖p‖ = r := by rwa [dist2D_origin] at h
  have hsq : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
    have := hnorm
    rw [hp, norm_mkPoint] at this
    rw [← this, Real.sq_sqrt (by positivity)]
  rcases eq_or_lt_of_le hr with h0 | h0
  · refine ⟨0, ?_⟩
    have hx : p 0 = 0 ∧ p 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), hsq, h0.symm]
    rw [hp, hx.1, hx.2]
    unfold circularArcPoint
    ext i
    fin_cases i <;> simp [mkPoint, ← h0]
  · set c := p 0 / r with hc
    set s := p 1 / r with hs
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      rw [hc, hs]
      field_simp
      linarith [hsq]
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
    have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
    refine ⟨if 0 ≤ s then Real.arccos c else -Real.arccos c, ?_⟩
    have hcos : Real.cos (if 0 ≤ s then Real.arccos c else -Real.arccos c) = c := by
      split_ifs with hif
      · exact Real.cos_arccos hc1 hc2
      · rw [Real.cos_neg]; exact Real.cos_arccos hc1 hc2
    have hsin : Real.sin (if 0 ≤ s then Real.arccos c else -Real.arccos c) = s := by
      have hroot : Real.sqrt (1 - c ^ 2) = |s| := by
        rw [show (1 : ℝ) - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      split_ifs with hif
      · rw [Real.sin_arccos, hroot, abs_of_nonneg hif]
      · rw [Real.sin_neg, Real.sin_arccos, hroot, abs_of_neg (lt_of_not_ge hif), neg_neg]
    have hrne : r ≠ 0 := h0.ne'
    have h0' : p 0 = r * c := by rw [hc]; field_simp
    have h1' : p 1 = r * s := by rw [hs]; field_simp
    rw [hp, h0', h1']
    unfold circularArcPoint
    rw [hcos, hsin]

/-- `2π` の整数倍だけずらしても同じ点。 -/
theorem circularArcPoint_add_int_mul_two_pi (r θ : ℝ) (k : ℤ) :
    circularArcPoint r (θ + (k : ℝ) * (2 * Real.pi)) = circularArcPoint r θ := by
  unfold circularArcPoint
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **基準角 `θ₀` から `π` 以内の極角を取れる。**

`Tolerance/ToothThickness.lean` の `arc_le_of_dist_le` が要求する
`|θ₁ - θ₂| ≤ π` を満たす代表元の存在。 -/
theorem exists_circularArcPoint_near {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) {p : Point2D}
    (h : dist2D p origin = r) :
    ∃ θ : ℝ, p = circularArcPoint r θ ∧ |θ - θ₀| ≤ Real.pi := by
  obtain ⟨θ₁, hθ₁⟩ := exists_circularArcPoint hr h
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  set k : ℤ := round ((θ₀ - θ₁) / (2 * Real.pi)) with hk
  refine ⟨θ₁ + (k : ℝ) * (2 * Real.pi), by rw [circularArcPoint_add_int_mul_two_pi, hθ₁], ?_⟩
  have hx : θ₁ + (k : ℝ) * (2 * Real.pi) - θ₀ =
      (2 * Real.pi) * ((k : ℝ) - (θ₀ - θ₁) / (2 * Real.pi)) := by
    field_simp
    ring
  have h2 : |(k : ℝ) - (θ₀ - θ₁) / (2 * Real.pi)| ≤ 1 / 2 := by
    rw [abs_sub_comm, hk]
    exact abs_sub_round _
  rw [hx, abs_mul, abs_of_pos hpi]
  nlinarith [h2, abs_nonneg ((k : ℝ) - (θ₀ - θ₁) / (2 * Real.pi))]

/-! ## 実測歯厚の公差定理 -/

/-- **実測歯厚は公称歯厚から `π L` 以内。**

ノミナル歯廓のピッチ円交点（`rightFlank_pitchPoint` / `leftFlank_pitchPoint` で
極角 `±pitchHalfAngle` と特定済み）から距離 `L` 以内にある実交点 `p_R`, `p_L` に
ついて、そこから測った歯厚は設計値 `m(π/2 + 2x tan α)` の `π L` 近傍に入る
（標準歯なら `π m / 2`）。 -/
theorem measuredToothThickness_within_tolerance (g : GearProfile) (L : ℝ)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g| ≤
        curveToothThicknessBudget L := by
  have hp : 0 ≤ pitchRadius g := pitchRadius_nonneg g
  obtain ⟨θR, hθR, hθRnear⟩ :=
    exists_circularArcPoint_near hp (pitchHalfAngle g) hpR
  obtain ⟨θL, hθL, hθLnear⟩ :=
    exists_circularArcPoint_near hp (-(pitchHalfAngle g)) hpL
  refine ⟨θR, θL, hθR, hθL, ?_⟩
  rw [← measuredToothThickness_at_pitch g, curveToothThicknessBudget_eq]
  refine measuredToothThickness_deviation_le hp hθRnear hθLnear ?_ ?_
  · rw [← hθR, ← rightFlank_pitchPoint g hb hpa htm]
    exact hdR
  · rw [← hθL, ← leftFlank_pitchPoint g hb hpa htm]
    exact hdL

/-- **公差が半径以下なら予算は `(2π/3) L` に締まる。**

`measuredToothThickness_within_tolerance` の係数を 1.5 倍改善した版。
歯車では `L ≤ r_p` は自明（`L_max = m/4` に対し `r_p = m z / 2`）なので、
実務ではこちらを使う。 -/
theorem measuredToothThickness_within_tolerance_tight (g : GearProfile) (L : ℝ)
    (hr : 0 < pitchRadius g) (hLr : L ≤ pitchRadius g)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g| ≤
        curveToothThicknessBudgetTight L := by
  have hp : 0 ≤ pitchRadius g := pitchRadius_nonneg g
  obtain ⟨θR, hθR, hθRnear⟩ :=
    exists_circularArcPoint_near hp (pitchHalfAngle g) hpR
  obtain ⟨θL, hθL, hθLnear⟩ :=
    exists_circularArcPoint_near hp (-(pitchHalfAngle g)) hpL
  refine ⟨θR, θL, hθR, hθL, ?_⟩
  rw [← measuredToothThickness_at_pitch g, curveToothThicknessBudgetTight_eq]
  refine measuredToothThickness_deviation_le_of_le_radius hr hLr hθRnear hθLnear ?_ ?_
  · rw [← hθR, ← rightFlank_pitchPoint g hb hpa htm]
    exact hdR
  · rw [← hθL, ← leftFlank_pitchPoint g hb hpa htm]
    exact hdL

/-- 標準歯（`x = 0`）向けの系。設計値は公称歯厚 `π m / 2`。 -/
theorem measuredToothThickness_within_tolerance_of_standard (g : GearProfile) (L : ℝ)
    (hx : g.profileShift = 0) (hs : g.toothThinning = 0)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - nominalToothThickness g| ≤
        curveToothThicknessBudget L := by
  obtain ⟨θR, θL, h1, h2, hbnd⟩ :=
    measuredToothThickness_within_tolerance g L hb hpa htm hpR hpL hdR hdL
  exact ⟨θR, θL, h1, h2, by rwa [pitchToothThickness_of_profileShift_zero g hx hs] at hbnd⟩

/-- `within_tolerance` はモジュール・圧力角・転位量を保つので、設計歯厚も保つ。 -/
theorem pitchToothThickness_eq_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) : pitchToothThickness g' = pitchToothThickness g := by
  rcases h with ⟨hm, _, hα, hx, _, hs, _, _, _⟩
  unfold pitchToothThickness
  rw [hm, hα, hx, hs]

/-- **公差内の実歯車について、実測歯厚は設計歯厚から `π L` 以内。**

`measuredToothThickness_within_tolerance` を、ノミナル `g` ではなく
**実歯車 `g'` の設計歯厚** を基準に言い直したもの。`within_tolerance` が
モジュール・圧力角・転位量を保つので基準はずれない。

半径オフセット `δ_a` / `δ_d` はピッチ円上の歯厚に効かないので、予算は
歯廓曲線の寄与 `π L` だけ。 -/
theorem measuredToothThickness_within_tolerance_actual (g g' : GearProfile) (Lr L : ℝ)
    (htol : within_tolerance g' g Lr L)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g'| ≤
        curveToothThicknessBudget L := by
  obtain ⟨θR, θL, h1, h2, hbnd⟩ :=
    measuredToothThickness_within_tolerance g L hb hpa htm hpR hpL hdR hdL
  exact ⟨θR, θL, h1, h2, by rwa [pitchToothThickness_eq_of_within_tolerance htol]⟩

/-- 実歯車 `g'` の設計歯厚を基準にした、締めた版。 -/
theorem measuredToothThickness_within_tolerance_actual_tight (g g' : GearProfile) (Lr L : ℝ)
    (htol : within_tolerance g' g Lr L)
    (hr : 0 < pitchRadius g) (hLr : L ≤ pitchRadius g)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g'| ≤
        curveToothThicknessBudgetTight L := by
  obtain ⟨θR, θL, h1, h2, hbnd⟩ :=
    measuredToothThickness_within_tolerance_tight g L hr hLr hb hpa htm hpR hpL hdR hdL
  exact ⟨θR, θL, h1, h2, by rwa [pitchToothThickness_eq_of_within_tolerance htol]⟩

end GearMesh2D
