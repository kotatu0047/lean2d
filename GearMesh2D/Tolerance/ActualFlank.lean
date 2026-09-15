import GearMesh2D.Tolerance.PitchCrossingDeviation
import GearMesh2D.Tolerance.BacklashGuarantee

/-!
# 現物の歯形 — 設計と製造物を分ける

`Tolerance/PitchCrossingDeviation.lean` で見たとおり、`within_tolerance` は
「実歯車も `GearProfile`（歯形フィールドが少し違う設計）」という形をしていて、
`rightFlankγ` が `toothCurve` を使っていないために歯形の偏差がピッチ円交点に
繋がらなかった。

ここでは**モデルを分ける**。`GearProfile` は設計であって現物ではない。
現物は「設計の歯面の近くにある連続曲線」として別に持つ（`ActualRightFlank` /
`ActualLeftFlank`）。こうすると

* 使われないフィールド（`toothCurve`）が要らない
* 曲線の偏差がそのまま交点の位置に効く
* 現物に `GearProfile` の不変条件（歯高が正、など）を課さなくてよい

## 繋がった鎖

1. 現物のフランクは必ずピッチ円と交わる（`exists_pitchCrossing`、中間値の定理）
2. その交点は公称交点から `L / cos α` 以内（`dist_pitchCrossing_le_of_actual`、
   `Tolerance/Transversality.lean` の平行曲線の評価）
3. そこから測った歯厚は設計歯厚から `(2π/3)(L / cos α)` 以内
   （`measuredToothThickness_within_tolerance_of_actual`）
4. 予算条件を満たせばバックラッシュは正（`backlash_nonneg_of_actual_flanks`）

`L` は歯面の法線方向の公差（JIS の歯形誤差、三次元測定機で測れる量）で、
`1/cos α` が横断性、`2π/3` が弧長の係数。いずれも定理である。

## 残る仮定

`|Δ| ≤ tan α`（交点の角度のずれ）は精度の仮定ではなく、**どの歯のどちらの
フランクを見ているか**の指定。`α = 20°` なら `tan α = 0.364 rad ≈ 20.9°` で、
`z = 20` の 1 ピッチ 18° より広い。

円周方向でまだ仮定なのは累積ピッチ誤差 `F_p` と中心距離の線形近似
`2 Δa tan α` の 2 つだけ（`Tolerance/BacklashGuarantee.lean` を参照）。
-/

namespace GearMesh2D

open GearProfile RigidTransform
/-- 設計 `g` の右フランクの公称位置（involute 部分、パラメータ `t ∈ [0, t_max]`）。 -/
noncomputable def nominalRightFlank (g : GearProfile) (t : ℝ) : Point2D :=
  rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t)

theorem dist_nominalRightFlank_origin (g : GearProfile) (t : ℝ) (hb : 0 < baseRadius g) :
    dist2D (nominalRightFlank g t) origin = baseRadius g * Real.sqrt (1 + t ^ 2) := by
  unfold nominalRightFlank
  rw [dist2D_origin, norm_rotatePoint, norm_mirrorInvolutePoint, norm_involutePoint _ _ hb]

/-- 距離の三角不等式（`dist2D` 版）。 -/
theorem abs_dist2D_sub_le (x y z : Point2D) : |dist2D x z - dist2D y z| ≤ dist2D x y :=
  abs_dist_sub_le x y z

/-- **実際に削り出された右フランク**。設計の歯形から `L` 以内にある連続曲線。

`GearProfile` は設計であって現物ではない。現物は「設計の歯面の近くにある曲線」
として別に持つ。こうすると `toothCurve` のような使われないフィールドが要らず、
曲線の偏差が交点の位置にそのまま効く。 -/
structure ActualRightFlank (g : GearProfile) (L : ℝ) where
  /-- 現物の歯面（involute 部分に対応するパラメータ付け）。 -/
  γ : ℝ → Point2D
  /-- 連続であること（交点の存在に要る）。 -/
  cont : ContinuousOn γ (Set.Icc 0 (involuteTMax g))
  /-- 設計の歯面から `L` 以内であること。 -/
  close : ∀ t ∈ Set.Icc 0 (involuteTMax g), dist2D (γ t) (nominalRightFlank g t) ≤ L

/-- **現物の歯面はピッチ円と必ず交わる。**

歯底側では基円（`r_b < r_p`）、歯先側では歯頂円（`r_a > r_p`）にいるので、
中間値の定理から途中でピッチ円を横切る。 -/
theorem exists_pitchCrossing (g : GearProfile) (L : ℝ) (F : ActualRightFlank g L)
    (hb : 0 < baseRadius g) (htm : 0 ≤ involuteTMax g)
    (htip : baseRadius g * Real.sqrt (1 + involuteTMax g ^ 2) = addendumRadius g)
    (hlo : baseRadius g + L < pitchRadius g)
    (hhi : pitchRadius g < addendumRadius g - L) :
    ∃ t ∈ Set.Icc 0 (involuteTMax g), dist2D (F.γ t) origin = pitchRadius g := by
  have hcont : ContinuousOn (fun t => dist2D (F.γ t) origin) (Set.Icc 0 (involuteTMax g)) := by
    simp only [dist2D_origin]
    exact continuous_norm.comp_continuousOn F.cont
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (involuteTMax g) := ⟨le_rfl, htm⟩
  have hTmem : involuteTMax g ∈ Set.Icc 0 (involuteTMax g) := ⟨htm, le_rfl⟩
  have hr0 : dist2D (nominalRightFlank g 0) origin = baseRadius g := by
    rw [dist_nominalRightFlank_origin g 0 hb]
    norm_num
  have hrT : dist2D (nominalRightFlank g (involuteTMax g)) origin = addendumRadius g := by
    rw [dist_nominalRightFlank_origin g _ hb, htip]
  have hf0 : dist2D (F.γ 0) origin ≤ baseRadius g + L := by
    have h1 := abs_le.mp (abs_dist2D_sub_le (F.γ 0) (nominalRightFlank g 0) origin)
    have hc := F.close 0 h0mem
    linarith [h1.2, hc, hr0.ge, hr0.le]
  have hfT : addendumRadius g - L ≤ dist2D (F.γ (involuteTMax g)) origin := by
    have h1 := abs_le.mp
      (abs_dist2D_sub_le (nominalRightFlank g (involuteTMax g)) (F.γ (involuteTMax g)) origin)
    have hc := F.close (involuteTMax g) hTmem
    have hsym : dist2D (nominalRightFlank g (involuteTMax g)) (F.γ (involuteTMax g)) =
        dist2D (F.γ (involuteTMax g)) (nominalRightFlank g (involuteTMax g)) := dist2D_comm _ _
    linarith [h1.2, hc, hrT.ge, hrT.le, hsym.le, hsym.ge]
  have hmem : pitchRadius g ∈ Set.Icc (dist2D (F.γ 0) origin)
      (dist2D (F.γ (involuteTMax g)) origin) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc htm hcont hmem
  exact ⟨t, ht, hval⟩



/-- **現物の交点はノミナル交点から `L / cos α` 以内。**

`hΔ : |Δ| ≤ tan α` は「同じ歯の同じフランクを見ている」という条件。
`α = 20°` なら `tan α = 0.364 rad ≈ 20.9°` で、`z = 20` の 1 ピッチ 18° より
広い。精度の仮定ではなく、どの歯を見ているかの指定である。 -/
theorem dist_pitchCrossing_le_of_actual (g : GearProfile) (L : ℝ) (F : ActualRightFlank g L)
    (t₀ Δ : ℝ) (ht₀ : t₀ ∈ Set.Icc 0 (involuteTMax g))
    (hq : F.γ t₀ = circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t₀)
    (hp : 0 ≤ pitchRadius g) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    dist2D (F.γ t₀) (g.rightFlankγ (rightFlankPitchParam g)) ≤ L / Real.cos g.pressureAngle := by
  have hd : dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
      (rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t₀)) ≤ L := by
    have h := F.close t₀ ht₀
    unfold nominalRightFlank at h
    rwa [hq] at h
  rw [hq]
  exact dist_pitchCrossing_le_of_dist_flank_le g Δ t₀ L hp ht₀.1 hΔ hab hlo hb hpa htm hd



theorem mirrorPoint_mirrorPoint (p : Point2D) : mirrorPoint (mirrorPoint p) = p := by
  unfold mirrorPoint
  ext i
  fin_cases i <;> simp [mkPoint]

/-- 設計 `g` の左フランクの公称位置（involute 部分）。 -/
noncomputable def nominalLeftFlank (g : GearProfile) (t : ℝ) : Point2D :=
  rotatePoint (-(toothHalfAngle g)) (involutePoint (baseRadius g) t)

theorem nominalLeftFlank_eq_mirror (g : GearProfile) (t : ℝ) :
    nominalLeftFlank g t = mirrorPoint (nominalRightFlank g t) := by
  unfold nominalLeftFlank nominalRightFlank
  rw [← mirrorPoint_involutePoint, mirrorPoint_rotatePoint, mirrorPoint_mirrorPoint]

theorem dist_nominalLeftFlank_origin (g : GearProfile) (t : ℝ) (hb : 0 < baseRadius g) :
    dist2D (nominalLeftFlank g t) origin = baseRadius g * Real.sqrt (1 + t ^ 2) := by
  unfold nominalLeftFlank
  rw [dist2D_origin, norm_rotatePoint, norm_involutePoint _ _ hb]

/-- **実際に削り出された左フランク。** -/
structure ActualLeftFlank (g : GearProfile) (L : ℝ) where
  γ : ℝ → Point2D
  cont : ContinuousOn γ (Set.Icc 0 (involuteTMax g))
  close : ∀ t ∈ Set.Icc 0 (involuteTMax g), dist2D (γ t) (nominalLeftFlank g t) ≤ L

theorem exists_pitchCrossing_left (g : GearProfile) (L : ℝ) (F : ActualLeftFlank g L)
    (hb : 0 < baseRadius g) (htm : 0 ≤ involuteTMax g)
    (htip : baseRadius g * Real.sqrt (1 + involuteTMax g ^ 2) = addendumRadius g)
    (hlo : baseRadius g + L < pitchRadius g)
    (hhi : pitchRadius g < addendumRadius g - L) :
    ∃ t ∈ Set.Icc 0 (involuteTMax g), dist2D (F.γ t) origin = pitchRadius g := by
  have hcont : ContinuousOn (fun t => dist2D (F.γ t) origin) (Set.Icc 0 (involuteTMax g)) := by
    simp only [dist2D_origin]
    exact continuous_norm.comp_continuousOn F.cont
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 (involuteTMax g) := ⟨le_rfl, htm⟩
  have hTmem : involuteTMax g ∈ Set.Icc 0 (involuteTMax g) := ⟨htm, le_rfl⟩
  have hr0 : dist2D (nominalLeftFlank g 0) origin = baseRadius g := by
    rw [dist_nominalLeftFlank_origin g 0 hb]; norm_num
  have hrT : dist2D (nominalLeftFlank g (involuteTMax g)) origin = addendumRadius g := by
    rw [dist_nominalLeftFlank_origin g _ hb, htip]
  have hf0 : dist2D (F.γ 0) origin ≤ baseRadius g + L := by
    have h1 := abs_le.mp (abs_dist2D_sub_le (F.γ 0) (nominalLeftFlank g 0) origin)
    have hc := F.close 0 h0mem
    linarith [h1.2, hc, hr0.ge, hr0.le]
  have hfT : addendumRadius g - L ≤ dist2D (F.γ (involuteTMax g)) origin := by
    have h1 := abs_le.mp
      (abs_dist2D_sub_le (nominalLeftFlank g (involuteTMax g)) (F.γ (involuteTMax g)) origin)
    have hc := F.close (involuteTMax g) hTmem
    have hsym : dist2D (nominalLeftFlank g (involuteTMax g)) (F.γ (involuteTMax g)) =
        dist2D (F.γ (involuteTMax g)) (nominalLeftFlank g (involuteTMax g)) := dist2D_comm _ _
    linarith [h1.2, hc, hrT.ge, hrT.le, hsym.le, hsym.ge]
  have hmem : pitchRadius g ∈ Set.Icc (dist2D (F.γ 0) origin)
      (dist2D (F.γ (involuteTMax g)) origin) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc htm hcont hmem
  exact ⟨t, ht, hval⟩

/-- 左フランク版。右フランクの主張を鏡像で移したもの。 -/
theorem dist_pitchCrossing_le_of_actual_left (g : GearProfile) (L : ℝ) (F : ActualLeftFlank g L)
    (t₀ Δ : ℝ) (ht₀ : t₀ ∈ Set.Icc 0 (involuteTMax g))
    (hq : F.γ t₀ = circularArcPoint (pitchRadius g) (-(pitchHalfAngle g) - Δ))
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t₀)
    (hp : 0 ≤ pitchRadius g) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    dist2D (F.γ t₀) (g.leftFlankγ (leftFlankPitchParam g)) ≤ L / Real.cos g.pressureAngle := by
  -- 鏡像に移すと右フランクの状況になる
  have hmq : mirrorPoint (F.γ t₀) =
      circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ) := by
    rw [hq, mirrorPoint_circularArcPoint]
    congr 1
    ring
  have hd : dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
      (rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t₀)) ≤ L := by
    have h := F.close t₀ ht₀
    rw [nominalLeftFlank_eq_mirror, ← dist2D_mirrorPoint, mirrorPoint_mirrorPoint, hmq] at h
    unfold nominalRightFlank at h
    exact h
  have hkey := dist_pitchCrossing_le_of_dist_flank_le g Δ t₀ L hp ht₀.1 hΔ hab hlo hb hpa htm hd
  rw [rightFlank_pitchPoint g hb hpa htm] at hkey
  rw [leftFlank_pitchPoint g hb hpa htm, ← dist2D_mirrorPoint, hmq,
    mirrorPoint_circularArcPoint, neg_neg]
  exact hkey



/-- **製造された歯形の偏差から実測歯厚の保証まで。**

現物の両フランクが設計から `L` 以内なら、そのピッチ円交点から測った歯厚は
設計歯厚から `(2π/3)(L / cos α)` 以内に収まる。`L` は歯面の法線方向の公差
（JIS の歯形誤差）で、`1/cos α` が横断性、`2π/3` が弧長の係数。 -/
theorem measuredToothThickness_within_tolerance_of_actual
    (g : GearProfile) (L : ℝ) (FR : ActualRightFlank g L) (FL : ActualLeftFlank g L)
    (tR ΔR tL ΔL : ℝ)
    (htR : tR ∈ Set.Icc 0 (involuteTMax g)) (htL : tL ∈ Set.Icc 0 (involuteTMax g))
    (hqR : FR.γ tR = circularArcPoint (pitchRadius g) (pitchHalfAngle g + ΔR))
    (hqL : FL.γ tL = circularArcPoint (pitchRadius g) (-(pitchHalfAngle g) - ΔL))
    (hΔR : |ΔR| ≤ Real.tan g.pressureAngle) (hΔL : |ΔL| ≤ Real.tan g.pressureAngle)
    (habR : Real.tan g.pressureAngle + |ΔR| ≤ 2)
    (habL : Real.tan g.pressureAngle + |ΔL| ≤ 2)
    (hloR : -2 ≤ Real.tan g.pressureAngle - ΔR - tR)
    (hloL : -2 ≤ Real.tan g.pressureAngle - ΔL - tL)
    (hr : 0 < pitchRadius g) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g)
    (hLr : L / Real.cos g.pressureAngle ≤ pitchRadius g) :
    ∃ θR θL : ℝ, FR.γ tR = circularArcPoint (pitchRadius g) θR ∧
      FL.γ tL = circularArcPoint (pitchRadius g) θL ∧
      |measuredToothThickness (pitchRadius g) θR θL - pitchToothThickness g| ≤
        curveToothThicknessBudgetTight (L / Real.cos g.pressureAngle) := by
  have hpR : dist2D (FR.γ tR) origin = pitchRadius g := by
    rw [hqR, dist2D_origin, norm_circularArcPoint _ _ hr.le]
  have hpL : dist2D (FL.γ tL) origin = pitchRadius g := by
    rw [hqL, dist2D_origin, norm_circularArcPoint _ _ hr.le]
  have hdR := dist_pitchCrossing_le_of_actual g L FR tR ΔR htR hqR hΔR habR hloR
    hr.le hb hpa htm
  have hdL := dist_pitchCrossing_le_of_actual_left g L FL tL ΔL htL hqL hΔL habL hloL
    hr.le hb hpa htm
  exact measuredToothThickness_within_tolerance_tight g (L / Real.cos g.pressureAngle)
    hr hLr hb hpa htm hpR hpL hdR hdL


/-- 左フランク版の横断性（鏡像で移したもの）。 -/
theorem pitchCircle_shift_le_of_dist_le_left (g : GearProfile) (Δ t L : ℝ)
    (hp : 0 ≤ pitchRadius g) (ht : 0 ≤ t)
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t)
    (hd : dist2D (circularArcPoint (pitchRadius g) (-(pitchHalfAngle g) - Δ))
      (nominalLeftFlank g t) ≤ L) :
    pitchRadius g * |Δ| ≤ L / Real.cos g.pressureAngle := by
  refine pitchCircle_shift_le_of_dist_le g Δ t L hp ht hΔ hab hlo ?_
  rw [← dist2D_mirrorPoint, mirrorPoint_circularArcPoint, nominalLeftFlank_eq_mirror,
    mirrorPoint_mirrorPoint] at hd
  unfold nominalRightFlank at hd
  have hang : -(-(pitchHalfAngle g) - Δ) = pitchHalfAngle g + Δ := by ring
  rwa [hang] at hd

/-- **弧長のまま評価した歯厚の公差（`π/3` の往復をしない版）。**

`pitchCircle_shift_le_of_dist_le` は弧長の上界 `r_p |Δ| ≤ L / cos α` を直接くれる。
これをいったん距離に戻して `arc_le_of_dist_le_of_le_radius` で弧長に戻すと
`π/3 ≈ 1.047` 倍だけ損をするので、そのまま足す。予算は
`(2π/3)(L/cos α) ≈ 2.094 (L/cos α)` から `2 (L/cos α)` に締まる。 -/
theorem measuredToothThickness_within_arc_tolerance_of_actual
    (g : GearProfile) (L : ℝ) (FR : ActualRightFlank g L) (FL : ActualLeftFlank g L)
    (tR ΔR tL ΔL : ℝ)
    (htR : tR ∈ Set.Icc 0 (involuteTMax g)) (htL : tL ∈ Set.Icc 0 (involuteTMax g))
    (hqR : FR.γ tR = circularArcPoint (pitchRadius g) (pitchHalfAngle g + ΔR))
    (hqL : FL.γ tL = circularArcPoint (pitchRadius g) (-(pitchHalfAngle g) - ΔL))
    (hΔR : |ΔR| ≤ Real.tan g.pressureAngle) (hΔL : |ΔL| ≤ Real.tan g.pressureAngle)
    (habR : Real.tan g.pressureAngle + |ΔR| ≤ 2)
    (habL : Real.tan g.pressureAngle + |ΔL| ≤ 2)
    (hloR : -2 ≤ Real.tan g.pressureAngle - ΔR - tR)
    (hloL : -2 ≤ Real.tan g.pressureAngle - ΔL - tL)
    (hp : 0 ≤ pitchRadius g) :
    |measuredToothThickness (pitchRadius g) (pitchHalfAngle g + ΔR)
        (-(pitchHalfAngle g) - ΔL) - pitchToothThickness g| ≤
      2 * (L / Real.cos g.pressureAngle) := by
  have hR : pitchRadius g * |ΔR| ≤ L / Real.cos g.pressureAngle := by
    refine pitchCircle_shift_le_of_dist_le g ΔR tR L hp htR.1 hΔR habR hloR ?_
    have h := FR.close tR htR
    unfold nominalRightFlank at h
    rwa [hqR] at h
  have hL : pitchRadius g * |ΔL| ≤ L / Real.cos g.pressureAngle := by
    refine pitchCircle_shift_le_of_dist_le_left g ΔL tL L hp htL.1 hΔL habL hloL ?_
    have h := FL.close tL htL
    rwa [hqL] at h
  have hexp : measuredToothThickness (pitchRadius g) (pitchHalfAngle g + ΔR)
      (-(pitchHalfAngle g) - ΔL) - pitchToothThickness g =
      pitchRadius g * ΔR + pitchRadius g * ΔL := by
    rw [← measuredToothThickness_at_pitch g]
    unfold measuredToothThickness
    ring
  rw [hexp]
  have h1 : |pitchRadius g * ΔR| ≤ L / Real.cos g.pressureAngle := by
    rwa [abs_mul, abs_of_nonneg hp]
  have h2 : |pitchRadius g * ΔL| ≤ L / Real.cos g.pressureAngle := by
    rwa [abs_mul, abs_of_nonneg hp]
  calc |pitchRadius g * ΔR + pitchRadius g * ΔL|
      ≤ |pitchRadius g * ΔR| + |pitchRadius g * ΔL| := abs_add_le _ _
    _ ≤ 2 * (L / Real.cos g.pressureAngle) := by linarith

/-! ## 交点のデータをひとまとめにする

`measuredToothThickness_within_arc_tolerance_of_actual` は仮定を 15 個ほど取る。
生成する検証ファイルでそれを 2 歯車分並べると読めなくなるので、「現物の歯が
設計どおりの歯のピッチ円交点を与えている」という事実を 1 つの構造にまとめる。 -/

/-- **現物の 1 歯のピッチ円交点のデータ。**

左右のフランク（設計から `L` 以内）と、それぞれがピッチ円と交わるパラメータ・
角度のずれ、および必要な範囲の条件をまとめたもの。`ΔR` / `ΔL` は公称交点からの
角度のずれで、`|Δ| ≤ tan α` は「同じ歯の同じフランクを見ている」という条件。 -/
structure PitchCrossingData (g : GearProfile) (L : ℝ) where
  /-- 現物の右フランク。 -/
  right : ActualRightFlank g L
  /-- 現物の左フランク。 -/
  left : ActualLeftFlank g L
  /-- 右フランクがピッチ円と交わるパラメータ。 -/
  tR : ℝ
  /-- 右の交点の角度のずれ。 -/
  ΔR : ℝ
  /-- 左フランクがピッチ円と交わるパラメータ。 -/
  tL : ℝ
  /-- 左の交点の角度のずれ。 -/
  ΔL : ℝ
  htR : tR ∈ Set.Icc 0 (involuteTMax g)
  htL : tL ∈ Set.Icc 0 (involuteTMax g)
  hqR : right.γ tR = circularArcPoint (pitchRadius g) (pitchHalfAngle g + ΔR)
  hqL : left.γ tL = circularArcPoint (pitchRadius g) (-(pitchHalfAngle g) - ΔL)
  hΔR : |ΔR| ≤ Real.tan g.pressureAngle
  hΔL : |ΔL| ≤ Real.tan g.pressureAngle
  habR : Real.tan g.pressureAngle + |ΔR| ≤ 2
  habL : Real.tan g.pressureAngle + |ΔL| ≤ 2
  hloR : -2 ≤ Real.tan g.pressureAngle - ΔR - tR
  hloL : -2 ≤ Real.tan g.pressureAngle - ΔL - tL

namespace PitchCrossingData

variable {g : GearProfile} {L : ℝ}

/-- 交点から測った実測歯厚。 -/
noncomputable def thickness (d : PitchCrossingData g L) : ℝ :=
  measuredToothThickness (pitchRadius g) (pitchHalfAngle g + d.ΔR)
    (-(pitchHalfAngle g) - d.ΔL)

/-- **実測歯厚は設計歯厚から `2 L / cos α` 以内。** -/
theorem abs_thickness_sub_le (d : PitchCrossingData g L) (hp : 0 ≤ pitchRadius g) :
    |d.thickness - pitchToothThickness g| ≤ 2 * (L / Real.cos g.pressureAngle) :=
  measuredToothThickness_within_arc_tolerance_of_actual g L d.right d.left
    d.tR d.ΔR d.tL d.ΔL d.htR d.htL d.hqR d.hqL d.hΔR d.hΔL d.habR d.habL d.hloR d.hloL hp

end PitchCrossingData

/-- **現物の歯形からバックラッシュの下界まで（両歯車）。**

各歯車の左右フランクが設計から `L_i` 以内（歯面の法線方向）なら、実測歯厚は
設計歯厚から `2 L_i / cos α` 以内に収まり、バックラッシュの下界が出る。

`F_p` はフランク 1 枚のモデルには現れない量なので、実測歯厚と交点から計算した
歯厚とのずれとして**仮定で受け取る**（`hp₁` / `hp₂`）。 -/
theorem le_backlashAt_of_actual_flanks
    (g₁ g₂ : GearProfile) {L₁ L₂ : ℝ} (a s₁ s₂ Fp₁ Fp₂ Δa : ℝ)
    (d₁ : PitchCrossingData g₁ L₁) (d₂ : PitchCrossingData g₂ L₂)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hp₁ : |s₁ - d₁.thickness| ≤ Fp₁) (hp₂ : |s₂ - d₂.thickness| ≤ Fp₂)
    (hr₁ : 0 ≤ pitchRadius g₁) (hr₂ : 0 ≤ pitchRadius g₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle) :
    g₁.toothThinning + g₂.toothThinning -
        (2 * (L₁ / Real.cos g₁.pressureAngle) + Fp₁ +
          (2 * (L₂ / Real.cos g₂.pressureAngle) + Fp₂)) +
        2 * Δa * Real.tan g₁.pressureAngle ≤ backlashAt g₁ g₂ a s₁ s₂ := by
  refine le_backlashAt g₁ g₂ a s₁ s₂ _ _ Δa hm hx₁ hx₂ ?_ ?_ ha htan
  · calc |s₁ - pitchToothThickness g₁|
        ≤ |s₁ - d₁.thickness| + |d₁.thickness - pitchToothThickness g₁| := by
          have := abs_add_le (s₁ - d₁.thickness) (d₁.thickness - pitchToothThickness g₁)
          simpa using this
      _ ≤ Fp₁ + 2 * (L₁ / Real.cos g₁.pressureAngle) :=
          add_le_add hp₁ (d₁.abs_thickness_sub_le hr₁)
      _ = 2 * (L₁ / Real.cos g₁.pressureAngle) + Fp₁ := by ring
  · calc |s₂ - pitchToothThickness g₂|
        ≤ |s₂ - d₂.thickness| + |d₂.thickness - pitchToothThickness g₂| := by
          have := abs_add_le (s₂ - d₂.thickness) (d₂.thickness - pitchToothThickness g₂)
          simpa using this
      _ ≤ Fp₂ + 2 * (L₂ / Real.cos g₂.pressureAngle) :=
          add_le_add hp₂ (d₂.abs_thickness_sub_le hr₂)
      _ = 2 * (L₂ / Real.cos g₂.pressureAngle) + Fp₂ := by ring

/-- **同じ材料での上界。**ガタが出すぎないことの側。 -/
theorem backlashAt_le_of_actual_flanks
    (g₁ g₂ : GearProfile) {L₁ L₂ : ℝ} (a s₁ s₂ Fp₁ Fp₂ Δa : ℝ)
    (d₁ : PitchCrossingData g₁ L₁) (d₂ : PitchCrossingData g₂ L₂)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hp₁ : |s₁ - d₁.thickness| ≤ Fp₁) (hp₂ : |s₂ - d₂.thickness| ≤ Fp₂)
    (hr₁ : 0 ≤ pitchRadius g₁) (hr₂ : 0 ≤ pitchRadius g₂)
    (ha : a ≤ standardCenterDistance g₁ g₂ + Δa)
    (htan : 0 ≤ Real.tan g₁.pressureAngle) :
    backlashAt g₁ g₂ a s₁ s₂ ≤
      g₁.toothThinning + g₂.toothThinning +
        (2 * (L₁ / Real.cos g₁.pressureAngle) + Fp₁ +
          (2 * (L₂ / Real.cos g₂.pressureAngle) + Fp₂)) +
        2 * Δa * Real.tan g₁.pressureAngle := by
  refine backlashAt_le g₁ g₂ a s₁ s₂ _ _ Δa hm hx₁ hx₂ ?_ ?_ ha htan
  · calc |s₁ - pitchToothThickness g₁|
        ≤ |s₁ - d₁.thickness| + |d₁.thickness - pitchToothThickness g₁| := by
          have := abs_add_le (s₁ - d₁.thickness) (d₁.thickness - pitchToothThickness g₁)
          simpa using this
      _ ≤ Fp₁ + 2 * (L₁ / Real.cos g₁.pressureAngle) :=
          add_le_add hp₁ (d₁.abs_thickness_sub_le hr₁)
      _ = 2 * (L₁ / Real.cos g₁.pressureAngle) + Fp₁ := by ring
  · calc |s₂ - pitchToothThickness g₂|
        ≤ |s₂ - d₂.thickness| + |d₂.thickness - pitchToothThickness g₂| := by
          have := abs_add_le (s₂ - d₂.thickness) (d₂.thickness - pitchToothThickness g₂)
          simpa using this
      _ ≤ Fp₂ + 2 * (L₂ / Real.cos g₂.pressureAngle) :=
          add_le_add hp₂ (d₂.abs_thickness_sub_le hr₂)
      _ = 2 * (L₂ / Real.cos g₂.pressureAngle) + Fp₂ := by ring

/-! ## 構造が空でないことの確認

「設計の歯面から `L` 以内の連続曲線」という条件を満たすものが実際にあることを、
ノミナル歯形そのもの（`L = 0`）で確かめておく。これがないと、上の定理はすべて
空虚に真であっても気づけない。 -/

theorem continuous_mkPoint {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun t => mkPoint (f t) (h t) := by
  unfold mkPoint
  fun_prop

theorem nominalRightFlank_eq_mkPoint (g : GearProfile) (t : ℝ) :
    nominalRightFlank g t =
      mkPoint
        (Real.cos (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.sin (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t)))
        (Real.sin (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) -
          Real.cos (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t))) := by
  unfold nominalRightFlank mirrorInvolutePoint involutePoint
  rw [rotatePoint_mkPoint]
  ext i
  fin_cases i
  · simp [mkPoint]
  · simp [mkPoint]
    ring

theorem continuous_nominalRightFlank (g : GearProfile) : Continuous (nominalRightFlank g) := by
  have : nominalRightFlank g = fun t =>
      mkPoint
        (Real.cos (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.sin (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t)))
        (Real.sin (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) -
          Real.cos (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t))) :=
    funext (nominalRightFlank_eq_mkPoint g)
  rw [this]
  exact continuous_mkPoint (by fun_prop) (by fun_prop)

/-- ノミナル歯形そのものが `L = 0` の現物（構造が空でないことの確認）。 -/
noncomputable def ActualRightFlank.nominal (g : GearProfile) : ActualRightFlank g 0 where
  γ := nominalRightFlank g
  cont := (continuous_nominalRightFlank g).continuousOn
  close := fun _ _ => le_of_eq (dist2D_self _)

theorem nominalLeftFlank_eq_mkPoint (g : GearProfile) (t : ℝ) :
    nominalLeftFlank g t =
      mkPoint
        (Real.cos (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.sin (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t)))
        (-(Real.sin (toothHalfAngle g)) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.cos (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t))) := by
  unfold nominalLeftFlank involutePoint
  rw [rotatePoint_mkPoint]
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]

theorem continuous_nominalLeftFlank (g : GearProfile) : Continuous (nominalLeftFlank g) := by
  have h : nominalLeftFlank g = fun t =>
      mkPoint
        (Real.cos (toothHalfAngle g) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.sin (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t)))
        (-(Real.sin (toothHalfAngle g)) * (baseRadius g * (Real.cos t + t * Real.sin t)) +
          Real.cos (toothHalfAngle g) * (baseRadius g * (Real.sin t - t * Real.cos t))) :=
    funext (nominalLeftFlank_eq_mkPoint g)
  rw [h]
  exact continuous_mkPoint (by fun_prop) (by fun_prop)

noncomputable def ActualLeftFlank.nominal (g : GearProfile) : ActualLeftFlank g 0 where
  γ := nominalLeftFlank g
  cont := (continuous_nominalLeftFlank g).continuousOn
  close := fun _ _ => le_of_eq (dist2D_self _)

/-- **現物の歯形の偏差からバックラッシュの保証まで（円周方向の全体像）。**

`hF₁` / `hF₂` は `measuredToothThickness_within_tolerance_of_actual` が出す形。
`F_p` と `2 Δa tan α` は導出ではなく仮定（`Tolerance/BacklashGuarantee.lean`）。 -/
theorem backlash_nonneg_of_actual_flanks (g₁ g₂ : GearProfile) (a s₁ s₂ L₁ L₂ Fp₁ Fp₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hF₁ : |s₁ - pitchToothThickness g₁| ≤
      curveToothThicknessBudgetTight (L₁ / Real.cos g₁.pressureAngle))
    (hF₂ : |s₂ - pitchToothThickness g₂| ≤
      curveToothThicknessBudgetTight (L₂ / Real.cos g₂.pressureAngle))
    (hFp₁ : 0 ≤ Fp₁) (hFp₂ : 0 ≤ Fp₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hbudget : 2 * Real.pi / 3 *
        (L₁ / Real.cos g₁.pressureAngle + L₂ / Real.cos g₂.pressureAngle) + Fp₁ + Fp₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle) :
    0 ≤ backlashAt g₁ g₂ a s₁ s₂ :=
  backlash_nonneg_of_profile_and_pitch_error_tight g₁ g₂ a s₁ s₂
    (L₁ / Real.cos g₁.pressureAngle) (L₂ / Real.cos g₂.pressureAngle) Fp₁ Fp₂ Δa
    hm hx₁ hx₂ (by linarith) (by linarith) ha htan hbudget

end GearMesh2D

