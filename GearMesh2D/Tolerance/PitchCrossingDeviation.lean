import GearMesh2D.Tolerance.MeasuredToothThickness

/-!
# ピッチ円交点の偏差 — 何が定理で、何がまだ仮定か

`Tolerance/MeasuredToothThickness.lean` の `measuredToothThickness_within_tolerance` は

```
(hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ L)
```

を **仮定として受け取る**。「歯廓が公差 `L` 以内なら交点も `L` 以内で動く」と読めるが、
そう書いてあるだけで証明はされていない。このファイルはその境目をはっきりさせる。

## いま言えること: 交点は動かない（動かせない）

`within_tolerance` が許す自由度は `δ_a`（歯頂半径）・`δ_d`（歯底半径）・`toothCurve`
の 3 つだけで、`m, z, α, x, Δs` は一致が要求されている。ところが
`Geometry/ClosedTooth.lean` の `rightFlankγ` は `baseRadius` / `toothHalfAngle` /
`dedendumRadius` / `involuteTMax` から組み立てられていて、**`toothCurve` フィールドを
使っていない**。しかもピッチ円交点の位置 `circularArcPoint r_p (pitchHalfAngle g)` は
`m, z, α, x, Δs` だけで決まる。

したがって `within_tolerance g' g L_radial L_profile` のもとでは

`g'.rightFlankγ (rightFlankPitchParam g') = g.rightFlankγ (rightFlankPitchParam g)`

が **等号で** 成り立つ（`rightFlank_pitchPoint_eq_of_within_tolerance`）。`hdR` は
`L = 0` でも成り立ってしまう。これは `hdR` が強い仮定だという話ではなく、逆に
**現在の `within_tolerance` はピッチ円上の歯形誤差を表現できない**ということ。
`curve_le` が縛る `toothCurve` は、フランクの幾何に繋がっていない。

## 埋めるべき隙間: 横断性 `1 / cos α`

本来ほしいのは「実歯車のフランクがノミナルから `L` 以内にあるとき、実フランクと
ピッチ円の交点はノミナル交点から `L / cos α` 以内」という主張である。ピッチ点での
歯形の法線（作用線）は円周方向と `α` をなすので、円周方向に `d` ずれると法線方向の
ずれは `d cos α`。したがって法線方向の偏差 `L` は円周方向の `L / cos α` に化ける。

これを定理にするには

1. `rightFlankγ` を `toothCurve` 経由で定義し直して、曲線の偏差がフランクに効くようにする
2. 実フランクとピッチ円の交点の存在と一意性を示す
3. 交点の移動量を法線方向の偏差で評価する（陰関数定理にあたる部分）

が要る。1 だけで `Geometry/ClosedTooth.lean` 以下の広い書き換えになるので、ここでは
**隙間を明示し、部品（極形式での距離の分解）を用意する**ところまでにする。
`transversalityFactor` は 3 の結論を受け取る口として置いてある。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## 極形式での距離の分解

`dist² = (r₁ - r₂)² + 4 r₁ r₂ sin²(Δθ/2)` は、2 点間の距離が
**半径方向の差** と **円周方向の弦** にきれいに分かれることを言っている。
横断性の議論はこの 2 本をどう配分するかの話になる。 -/

/-- 極形式での 2 点間距離の 2 乗 `(r₁-r₂)² + 4 r₁ r₂ sin²(Δθ/2)`。 -/
theorem dist2D_sq_circularArcPoint (r₁ r₂ θ₁ θ₂ : ℝ) :
    dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) ^ 2 =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
  have hsub : circularArcPoint r₁ θ₁ - circularArcPoint r₂ θ₂ =
      mkPoint (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) := by
    unfold circularArcPoint
    ext i
    fin_cases i <;> simp [mkPoint]
  have hhalf : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = 1 / 2 - Real.cos (θ₁ - θ₂) / 2 := by
    have := Real.sin_sq_eq_half_sub ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
    exact this
  have hsq : (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2
      = (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [hhalf, Real.cos_sub]
    linear_combination (r₁ ^ 2) * Real.cos_sq_add_sin_sq θ₁ +
      (r₂ ^ 2) * Real.cos_sq_add_sin_sq θ₂
  rw [dist2D, dist_eq_norm, hsub, norm_mkPoint, Real.sq_sqrt (by positivity), hsq]

/-- 半径の差は距離以下（半径方向のチャンネル）。 -/
theorem abs_radius_sub_le_dist2D {r₁ r₂ θ₁ θ₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    |r₁ - r₂| ≤ dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) := by
  have hd : 0 ≤ dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) := dist_nonneg
  have hsq := dist2D_sq_circularArcPoint r₁ r₂ θ₁ θ₂
  have hle : (r₁ - r₂) ^ 2 ≤ dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg (Real.sin ((θ₁ - θ₂) / 2)))]
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd] at this

/-- 弦の評価 `2 √(r₁ r₂) |sin(Δθ/2)| ≤ 距離`（円周方向のチャンネル）。 -/
theorem chord_le_dist2D {r₁ r₂ θ₁ θ₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    2 * Real.sqrt (r₁ * r₂) * |Real.sin ((θ₁ - θ₂) / 2)| ≤
      dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) := by
  have hd : 0 ≤ dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) := dist_nonneg
  have hsq := dist2D_sq_circularArcPoint r₁ r₂ θ₁ θ₂
  have hrr : Real.sqrt (r₁ * r₂) ^ 2 = r₁ * r₂ := Real.sq_sqrt (mul_nonneg h₁ h₂)
  have hle : (2 * Real.sqrt (r₁ * r₂) * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 ≤
      dist2D (circularArcPoint r₁ θ₁) (circularArcPoint r₂ θ₂) ^ 2 := by
    rw [hsq, mul_pow, mul_pow, sq_abs, hrr]
    nlinarith [sq_nonneg (r₁ - r₂)]
  have hnn : 0 ≤ 2 * Real.sqrt (r₁ * r₂) * |Real.sin ((θ₁ - θ₂) / 2)| := by positivity
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hd] at this

/-! ## 現在のモデルでは交点は動かない -/

theorem pitchRadius_eq_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) : pitchRadius g' = pitchRadius g := by
  unfold pitchRadius
  rw [h.module_eq, h.teeth_eq]

theorem pitchHalfAngle_eq_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) : pitchHalfAngle g' = pitchHalfAngle g := by
  unfold pitchHalfAngle profileShiftAngle toothThinningAngle
  rw [h.teeth_eq, h.profileShift_eq, h.pressureAngle_eq, h.toothThinning_eq,
    pitchRadius_eq_of_within_tolerance h]

/-- **公差内の実歯車の右フランクのピッチ円交点は、ノミナルと完全に一致する。**

`hdR` が `L = 0` で成り立つということ。強い結論に見えるが、実際には
`within_tolerance` の `curve_le` がフランクの幾何に繋がっていないことの現れで、
**ピッチ円上の歯形誤差がモデルに存在しない**ことを意味する。 -/
theorem rightFlank_pitchPoint_eq_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    (hb' : 0 < baseRadius g') (hpa' : pitchRadius g' ≤ addendumRadius g')
    (htm' : 0 < involuteTMax g') :
    g'.rightFlankγ (rightFlankPitchParam g') = g.rightFlankγ (rightFlankPitchParam g) := by
  rw [rightFlank_pitchPoint g' hb' hpa' htm', rightFlank_pitchPoint g hb hpa htm,
    pitchRadius_eq_of_within_tolerance h, pitchHalfAngle_eq_of_within_tolerance h]

/-- 左フランクについても同じ。 -/
theorem leftFlank_pitchPoint_eq_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    (hb' : 0 < baseRadius g') (hpa' : pitchRadius g' ≤ addendumRadius g')
    (htm' : 0 < involuteTMax g') :
    g'.leftFlankγ (leftFlankPitchParam g') = g.leftFlankγ (leftFlankPitchParam g) := by
  rw [leftFlank_pitchPoint g' hb' hpa' htm', leftFlank_pitchPoint g hb hpa htm,
    pitchRadius_eq_of_within_tolerance h, pitchHalfAngle_eq_of_within_tolerance h]

/-- 交点どうしの距離は 0。`hdR` はどんな `L ≥ 0` でも自動的に満たされる。 -/
theorem dist_rightFlank_pitchPoint_eq_zero_of_within_tolerance {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    (hb' : 0 < baseRadius g') (hpa' : pitchRadius g' ≤ addendumRadius g')
    (htm' : 0 < involuteTMax g') :
    dist2D (g'.rightFlankγ (rightFlankPitchParam g')) (g.rightFlankγ (rightFlankPitchParam g))
      = 0 := by
  rw [rightFlank_pitchPoint_eq_of_within_tolerance h hb hpa htm hb' hpa' htm', dist2D, dist_self]

/-! ## 横断性の口

歯形の法線方向の偏差 `L` は、ピッチ円上では `L / cos α` の円周方向のずれになる。
ピッチ点での歯形の法線（作用線）が円周方向と `α` をなすため。この係数を名前で
置いておき、交点の偏差を受け取る形の定理を用意する。**係数そのものはまだ
仮定であり、ここでは導出していない**（上の module doc を参照）。 -/

/-- 歯形の法線方向の偏差を円周方向のずれに直す倍率 `1 / cos α`。 -/
noncomputable def transversalityFactor (g : GearProfile) : ℝ := 1 / Real.cos g.pressureAngle

theorem transversalityFactor_pos (g : GearProfile) : 0 < transversalityFactor g := by
  unfold transversalityFactor
  have := Real.cos_pos_of_mem_Ioo
    (show g.pressureAngle ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [g.pressureAngle_pos, Real.pi_pos], g.pressureAngle_lt_pi_div_two⟩)
  positivity

theorem one_le_transversalityFactor (g : GearProfile) : 1 ≤ transversalityFactor g := by
  unfold transversalityFactor
  have hc := Real.cos_pos_of_mem_Ioo
    (show g.pressureAngle ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [g.pressureAngle_pos, Real.pi_pos], g.pressureAngle_lt_pi_div_two⟩)
  rw [le_div_iff₀ hc]
  linarith [Real.cos_le_one g.pressureAngle]

/-- **横断性を入れた歯厚の公差定理。**

交点の移動量が `L / cos α` 以内であることを受け取ると、実測歯厚は設計値から
`(2π/3)(L / cos α)` 以内に収まる。`L / cos α` の部分が未証明の仮定で、
そこを埋めれば `within_tolerance` から歯厚予算までが繋がる。 -/
theorem measuredToothThickness_within_transversal_tolerance (g : GearProfile) (L : ℝ)
    (hr : 0 < pitchRadius g) (hLr : transversalityFactor g * L ≤ pitchRadius g)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    {pR pL : Point2D}
    (hpR : dist2D pR origin = pitchRadius g) (hpL : dist2D pL origin = pitchRadius g)
    (hdR : dist2D pR (g.rightFlankγ (rightFlankPitchParam g)) ≤ transversalityFactor g * L)
    (hdL : dist2D pL (g.leftFlankγ (leftFlankPitchParam g)) ≤ transversalityFactor g * L) :
    ∃ θR θL : ℝ, pR = circularArcPoint (pitchRadius g) θR ∧
      pL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g| ≤
        curveToothThicknessBudgetTight (transversalityFactor g * L) :=
  measuredToothThickness_within_tolerance_tight g (transversalityFactor g * L)
    hr hLr hb hpa htm hpR hpL hdR hdL

end GearMesh2D
