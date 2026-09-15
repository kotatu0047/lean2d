import GearMesh2D.Tolerance.MeasuredToothThickness
import GearMesh2D.Tolerance.Transversality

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

## 横断性 `1 / cos α` は定理になった

本来ほしいのは「実歯車のフランクがノミナルから `L` 以内にあるとき、実フランクと
ピッチ円の交点はノミナル交点から `L / cos α` 以内」という主張である。

この係数は `Tolerance/Transversality.lean` で **証明した**。鍵は「同じ基円の
involute は互いに平行曲線であり、基準角を `β` ずらした involute 上の点は元の
involute のどの点からも `r_b |β|` 以上離れている」という等式的な事実で、
線形近似も陰関数定理も使わない。ピッチ円上で角度 `Δ` ずれた点は `β = -Δ` の
involute に乗るので、ノミナル歯形から `L` 以内なら `r_b |Δ| ≤ L`、すなわち
`r_p |Δ| ≤ L / cos α`（`r_b = r_p cos α`）。

このファイルの `dist_pitchCrossing_le_of_dist_flank_le` がその形で `hdR` を出す。

## 隙間の埋め方: 設計と現物を分ける

`within_tolerance` の `curve_le` が縛る `toothCurve` はフランクの幾何に繋がって
いないので、この構造のままでは歯形の偏差を交点に届けられない。`rightFlankγ` を
`toothCurve` 経由に書き換える手もあるが、`Geometry/ClosedTooth.lean` 以下の
広い書き換えになるうえ、**現物を `GearProfile` で表すこと自体**が筋が悪い
（現物に「歯高が正」のような設計の不変条件を課す理由はない）。

`Tolerance/ActualFlank.lean` ではモデルを分けた。`GearProfile` は設計、現物は
「設計の歯面の近くにある連続曲線」。そちらで交点の存在（中間値の定理）から
歯厚の保証まで繋がっている。

したがってこのファイルの内容は、**`within_tolerance` という構造の限界を
記録したもの**として読めばよい。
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

/-! ## 横断性

歯形の法線方向の偏差 `L` は、ピッチ円上では `L / cos α` の円周方向のずれになる。
係数は `Tolerance/Transversality.lean` で証明済み。 -/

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

/-- **`hdR` を歯形の偏差から導く。**

ピッチ円上の点 `p` が、ノミナル右フランクの involute 部分のある点から `L` 以内に
あるなら、`p` は公称交点から `L / cos α` 以内にある。`hdR` がこの形で出る。

`|Δ| ≤ tan α` は基円の尖点を避けるための仮定で、`α = 20°` なら
`|Δ| ≤ 0.364 rad ≈ 20.9°` ——実際の公差に比べて桁違いに緩い。 -/
theorem dist_pitchCrossing_le_of_dist_flank_le (g : GearProfile) (Δ t L : ℝ)
    (hp : 0 ≤ pitchRadius g) (ht : 0 ≤ t)
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t)
    (hb : 0 < baseRadius g) (hpa : pitchRadius g ≤ addendumRadius g)
    (htm : 0 < involuteTMax g)
    (hd : dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
      (rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t)) ≤ L) :
    dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
        (g.rightFlankγ (rightFlankPitchParam g)) ≤ L / Real.cos g.pressureAngle := by
  have hshift := pitchCircle_shift_le_of_dist_le g Δ t L hp ht hΔ hab hlo hd
  rw [rightFlank_pitchPoint g hb hpa htm]
  -- 同じ円周上なので弦は弧より短い
  have hchord : dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
      (circularArcPoint (pitchRadius g) (pitchHalfAngle g)) =
      2 * pitchRadius g * |Real.sin (Δ / 2)| := by
    have := dist2D_circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ) (pitchHalfAngle g) hp
    rw [this]
    congr 2
    ring_nf
  rw [hchord]
  have hsin : |Real.sin (Δ / 2)| ≤ |Δ| / 2 := by
    have := Real.abs_sin_le_abs (x := Δ / 2)
    rwa [abs_div, abs_two] at this
  nlinarith [hshift, hsin, hp, abs_nonneg (Real.sin (Δ / 2))]

/-- **横断性を入れた歯厚の公差定理。**

交点の移動量が `L / cos α` 以内であることを受け取ると、実測歯厚は設計値から
`(2π/3)(L / cos α)` 以内に収まる。その前提は
`dist_pitchCrossing_le_of_dist_flank_le` で歯形の偏差から出せる。 -/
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
