import GearMesh2D.Geometry.CircularArc
import GearMesh2D.Geometry.GearProfile
import GearMesh2D.Geometry.InvoluteFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Real.Basic

/-!
# 閉曲線 1 歯分歯廓

右フランク → 歯頂アーク → 左フランク → 歯底溝アークの 4 区間合成。

`γ 0 = γ 4` が歯底円上の点 `(r_d, ψ)` で成り立つよう構成する。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- involute 上の点の極角（`x > 0` の領域を想定）。 -/
noncomputable def involutePolarAngle (r_b t : ℝ) : ℝ :=
  Real.arctan (involutePoint r_b t 1 / involutePoint r_b t 0)

/-- 点を原点周りに `θ` 回転。 -/
noncomputable def rotatePoint (θ : ℝ) (p : Point2D) : Point2D :=
  (rotation θ).apply p

/-- 鏡像 involute（x 軸対称）。 -/
noncomputable def mirrorInvolutePoint (r_b t : ℝ) : Point2D :=
  let p := involutePoint r_b t
  mkPoint (p 0) (-p 1)

/-- 転位による半歯角の増分 `2 x tan α / z`。

転位量 `x` の歯切りでは、ピッチ円上の歯厚が `2 m x tan α` だけ厚くなる
（工具を `m x` だけ外に逃がすと、歯溝が `2 m x tan α` 狭くなるため）。
半歯角に直すと `m x tan α / r_p = 2 x tan α / z`。 -/
noncomputable def profileShiftAngle (g : GearProfile) : ℝ :=
  2 * g.profileShift * Real.tan g.pressureAngle / (g.teeth : ℝ)

/-- 設計上の歯厚減少 `Δs` を半歯角に直したもの `Δs / (2 r_p)`。 -/
noncomputable def toothThinningAngle (g : GearProfile) : ℝ :=
  g.toothThinning / (2 * pitchRadius g)

/-- 基円上での半歯角 `ψ = π/(2z) + 2x tanα/z - Δs/(2r_p) + inv α`。

involute の極角は基円から歯先へ向かって `φ(t) = t - arctan t` だけ増える。
フランクを `ψ - φ(t)` に置くと極角は外側ほど小さくなり（歯が細くなる）、
ピッチ円（`t = tan α`、`φ = inv α`）での半歯角がちょうど `pitchHalfAngle` に
なる。このとき歯厚は `2 r_p · pitchHalfAngle = m(π/2 + 2x tan α) - Δs` で、
標準歯（`x = 0`, `Δs = 0`）では `π m / 2`。 -/
noncomputable def toothHalfAngle (g : GearProfile) : ℝ :=
  Real.pi / (2 * (g.teeth : ℝ)) + profileShiftAngle g - toothThinningAngle g
    + involuteFunction g.pressureAngle

/-- ピッチ円上での半歯角 `π/(2z) + 2x tanα/z - Δs/(2r_p)`。歯厚 `s = 2 r_p ·` これ。 -/
noncomputable def pitchHalfAngle (g : GearProfile) : ℝ :=
  Real.pi / (2 * (g.teeth : ℝ)) + profileShiftAngle g - toothThinningAngle g

theorem toothHalfAngle_eq_pitchHalfAngle_add (g : GearProfile) :
    toothHalfAngle g = pitchHalfAngle g + involuteFunction g.pressureAngle := rfl

@[simp] theorem profileShiftAngle_of_zero (g : GearProfile) (h : g.profileShift = 0) :
    profileShiftAngle g = 0 := by
  unfold profileShiftAngle; rw [h]; ring

theorem toothThinningAngle_of_zero (g : GearProfile) (h : g.toothThinning = 0) :
    toothThinningAngle g = 0 := by
  unfold toothThinningAngle; rw [h]; simp

theorem pitchHalfAngle_of_profileShift_zero (g : GearProfile) (h : g.profileShift = 0)
    (hs : g.toothThinning = 0) : pitchHalfAngle g = Real.pi / (2 * (g.teeth : ℝ)) := by
  unfold pitchHalfAngle
  rw [profileShiftAngle_of_zero g h, toothThinningAngle_of_zero g hs, add_zero, sub_zero]

/-- 標準歯（`x = 0`, `Δs = 0`）の半歯角は `π/(2z) + inv α`。 -/
theorem toothHalfAngle_of_profileShift_zero (g : GearProfile) (h : g.profileShift = 0)
    (hs : g.toothThinning = 0) :
    toothHalfAngle g = Real.pi / (2 * (g.teeth : ℝ)) + involuteFunction g.pressureAngle := by
  unfold toothHalfAngle
  rw [profileShiftAngle_of_zero g h, toothThinningAngle_of_zero g hs, add_zero, sub_zero]

/-- 歯底円上の右根元点 `(r_d, ψ)`。 -/
noncomputable def rightRootPoint (g : GearProfile) : Point2D :=
  circularArcPoint (dedendumRadius g) (toothHalfAngle g)

/-- 歯底円上の左根元点 `(r_d, -ψ)`。 -/
noncomputable def leftRootPoint (g : GearProfile) : Point2D :=
  circularArcPoint (dedendumRadius g) (-toothHalfAngle g)

/-- 歯底溝アークの極角（`-ψ → π → ψ`）。 -/
noncomputable def rootGapArcAngle (ψ u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then
    -ψ + (Real.pi + ψ) * (2 * u)
  else
    Real.pi + (ψ - Real.pi) * (2 * (u - 1 / 2))

/-- 半径方向の線分（極角 `θ` 固定、`r₀ → r₁`）。 -/
noncomputable def radialSegmentPoint (r₀ r₁ θ u : ℝ) : Point2D :=
  circularArcPoint (r₀ + u * (r₁ - r₀)) θ

/-- 4 区間を `[tMin, tMax]` 上の `[0, 4]` に正規化して合成。 -/
noncomputable def piecewiseCurve4
    (f₀ f₁ f₂ f₃ : ℝ → Point2D) (tMin tMax : ℝ) (h : tMin ≤ tMax) : ParamCurve where
  γ := fun s =>
    let u := (s - tMin) / (tMax - tMin) * 4
    if u ≤ 1 then f₀ u
    else if u ≤ 2 then f₁ (u - 1)
    else if u ≤ 3 then f₂ (u - 2)
    else f₃ (u - 3)
  tMin := tMin
  tMax := tMax
  tMin_le_tMax := h

namespace GearProfile

/-- 右フランク: 根元 `(r_d, ψ)` から歯頂先端へ。

極角は `ψ - φ(t)` で、外側へ向かって **減少** する（歯が細くなる）。
そのため鏡像 involute（極角 `-φ(t)`）を `ψ` だけ回転させる。 -/
noncomputable def rightFlankγ (g : GearProfile) (u : ℝ) : Point2D :=
  let r_b := baseRadius g
  let r_d := dedendumRadius g
  let ψ := toothHalfAngle g
  let tM := involuteTMax g
  if u ≤ 1 / 5 then
    radialSegmentPoint r_d r_b ψ (u * 5)
  else
    rotatePoint ψ (mirrorInvolutePoint r_b ((u - 1 / 5) / (4 / 5) * tM))

/-- 歯頂円アーク（右先端 `ψ - θ₀` → 左先端 `-ψ + θ₀`）。 -/
noncomputable def addendumArcγ (g : GearProfile) (u : ℝ) : Point2D :=
  let r_b := baseRadius g
  let tM := involuteTMax g
  let ψ := toothHalfAngle g
  let θ₀ := involutePolarAngle r_b tM
  let θR := ψ - θ₀
  let θL := -ψ + θ₀
  circularArcPoint (addendumRadius g) (θR + u * (θL - θR))

/-- 左フランク: 歯頂先端から根元 `(r_d, -ψ)` へ。

極角は `-ψ + φ(t)` で、外側へ向かって **増加** する（右フランクと対称）。 -/
noncomputable def leftFlankγ (g : GearProfile) (u : ℝ) : Point2D :=
  let r_b := baseRadius g
  let r_d := dedendumRadius g
  let ψ := toothHalfAngle g
  let tM := involuteTMax g
  if u ≤ 4 / 5 then
    rotatePoint (-ψ) (involutePoint r_b ((1 - u / (4 / 5)) * tM))
  else
    radialSegmentPoint r_b r_d (-ψ) ((u - 4 / 5) * 5)

/-- 歯底溝アーク（左根元 → 右根元、歯溝側を通る）。 -/
noncomputable def rootGapArcγ (g : GearProfile) (u : ℝ) : Point2D :=
  circularArcPoint (dedendumRadius g) (rootGapArcAngle (toothHalfAngle g) u)

/-- 1 歯分の閉曲線 `s ∈ [0, 4]`。 -/
noncomputable def closedToothCurve (g : GearProfile) : ParamCurve :=
  piecewiseCurve4
    (rightFlankγ g)
    (addendumArcγ g)
    (leftFlankγ g)
    (rootGapArcγ g)
    0 4 (by norm_num)

/-- 歯 `k` を `2πk / z` 回転させた閉曲線上の点。 -/
noncomputable def rotatedClosedToothPoint (g : GearProfile) (k : ℕ) (s : ℝ) : Point2D :=
  (rotation (2 * Real.pi * (k : ℝ) / (g.teeth : ℝ))).apply ((closedToothCurve g).γ s)

/-- 全歯外郭 `s ∈ [0, z]`。 -/
noncomputable def fullGearOutlineγ (g : GearProfile) (s : ℝ) : Point2D :=
  let z := g.teeth
  let k := min (Nat.floor s) (z - 1)
  rotatedClosedToothPoint g k ((s - (k : ℝ)) * 4)

/-- 全歯車外郭曲線。 -/
noncomputable def fullGearOutlineCurve (g : GearProfile) : ParamCurve where
  γ := fullGearOutlineγ g
  tMin := 0
  tMax := g.teeth
  tMin_le_tMax := Nat.cast_nonneg _

end GearProfile

/-! ## 回転・極角の補題 -/

theorem rotatePoint_circularArc (θ r φ : ℝ) :
    rotatePoint θ (circularArcPoint r φ) = circularArcPoint r (φ + θ) := by
  unfold rotatePoint circularArcPoint RigidTransform.rotation RigidTransform.apply origin
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_add, Real.sin_add] <;> ring

/-- 回転の合成。 -/
theorem rotatePoint_rotatePoint (θ₁ θ₂ : ℝ) (p : Point2D) :
    rotatePoint θ₁ (rotatePoint θ₂ p) = rotatePoint (θ₁ + θ₂) p := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_add, Real.sin_add] <;> ring

/-- 鏡像 involute 点は x 軸対称の極角 `-φ` にある。 -/
theorem mirrorInvolutePoint_eq_circularArc (r_b t : ℝ) (hr : 0 < r_b)
    (hx : 0 < (involutePoint r_b t) 0) :
    mirrorInvolutePoint r_b t =
      circularArcPoint (r_b * Real.sqrt (1 + t ^ 2))
        (-Real.arctan ((involutePoint r_b t) 1 / (involutePoint r_b t) 0)) := by
  let r := r_b * Real.sqrt (1 + t ^ 2)
  let φ := Real.arctan ((involutePoint r_b t) 1 / (involutePoint r_b t) 0)
  have hφ : involutePoint r_b t = circularArcPoint r φ :=
    by simpa [r, φ] using involutePoint_eq_circularArcPoint r_b t hr hx
  calc mirrorInvolutePoint r_b t
      = mkPoint ((involutePoint r_b t) 0) (-(involutePoint r_b t) 1) := by
        unfold mirrorInvolutePoint; rfl
    _ = mkPoint (r * Real.cos φ) (-r * Real.sin φ) := by
      rw [hφ]
      simp [circularArcPoint, mkPoint]
    _ = circularArcPoint r (-φ) := by
      unfold circularArcPoint
      ext i
      fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]

/-- 閉曲線歯廓の連続性に必要な仮定。 -/
structure ClosedToothHypotheses (g : GearProfile) : Prop where
  base_pos : 0 < g.baseRadius
  addendum_pos : 0 < g.addendumRadius
  base_lt_addendum : g.baseRadius < g.addendumRadius
  tip_x_pos : 0 < (involutePoint g.baseRadius g.involuteTMax) 0

namespace ClosedToothHypotheses

theorem tip_on_addendum (g : GearProfile) (h : ClosedToothHypotheses g) :
    dist2D (involutePoint g.baseRadius g.involuteTMax) origin = g.addendumRadius :=
  involutePoint_tMax_dist g h.base_pos h.base_lt_addendum

/-- 標準的な半径比と `t_max < π/2` から閉曲線歯廓の仮定を得る。 -/
theorem of_involute_tMax_lt_pi_div_two (g : GearProfile)
    (hadd : 0 < addendumRadius g) (hlt : baseRadius g < addendumRadius g)
    (htMax : involuteTMax g < Real.pi / 2) :
    ClosedToothHypotheses g where
  base_pos := baseRadius_pos g
  addendum_pos := hadd
  base_lt_addendum := hlt
  tip_x_pos := by
    have hb := baseRadius_pos g
    have hratio : 1 < addendumRadius g / baseRadius g := (one_lt_div hb).mpr hlt
    have ht : 0 < involuteTMax g := by
      dsimp [involuteTMax]
      apply Real.sqrt_pos.mpr
      field_simp [ne_of_gt hb]
      nlinarith [hratio]
    exact involute_tip_x_pos_of_tMax_lt_pi_div_two g ht htMax

/-- `δ_a = 0`、`z ≥ 17`、`cos α ≥ 3/4`、`|x| ≤ 1`、歯末のたけが非負なら
閉曲線歯廓の仮定が自動的に成り立つ。

具体例ごとに半径の数値評価をせず、歯数・圧力角・歯切り量の条件だけから導く。 -/
theorem of_standard (g : GearProfile) (ha : g.addendumOffset = 0)
    (hz : 17 ≤ g.teeth) (hcos : 3 / 4 ≤ Real.cos g.pressureAngle)
    (hx : |g.profileShift| ≤ 1) (hΔ0 : 0 ≤ g.addendumShortening)
    (hΔx : g.addendumShortening ≤ 1 + g.profileShift) :
    ClosedToothHypotheses g := by
  have hb := baseRadius_pos g
  have hz' : (17 : ℝ) ≤ (g.teeth : ℝ) := by exact_mod_cast hz
  have hm := g.module_pos
  have hcos_pos : 0 < Real.cos g.pressureAngle := by linarith
  have hp : 0 < pitchRadius g := by unfold pitchRadius; nlinarith
  have hb : 0 < baseRadius g := by unfold baseRadius; exact mul_pos hp hcos_pos
  have hx' := abs_le.mp hx
  -- `0 < α < π/2` なので `cos α < 1`、つまり基円はピッチ円より真に内側
  have hcos_lt_one : Real.cos g.pressureAngle < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := g.pressureAngle) le_rfl
      (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos]) g.pressureAngle_pos
    simpa using this
  -- 歯末のたけ `m (1 + x - Δy)` は非負
  have hha : 0 ≤ g.module * (1 + g.profileShift - g.addendumShortening) := by
    have : 0 ≤ 1 + g.profileShift - g.addendumShortening := by linarith [hΔx]
    positivity
  have hadd : 0 < addendumRadius g := by
    unfold addendumRadius
    rw [ha]
    linarith [hha, hp]
  have hlt : baseRadius g < addendumRadius g := by
    unfold baseRadius addendumRadius
    rw [ha]
    nlinarith [hcos_lt_one, hp, hha]
  exact of_involute_tMax_lt_pi_div_two g hadd hlt
    (involuteTMax_lt_pi_div_two_of_standard g ha hz hcos hx hΔ0 hΔx)

end ClosedToothHypotheses

/-! ## 連続性（区間端点） -/

theorem right_flank_start (g : GearProfile) :
    g.rightFlankγ 0 = rightRootPoint g := by
  simp [rightFlankγ, rightRootPoint, radialSegmentPoint, circularArcPoint, toothHalfAngle]

theorem left_flank_end (g : GearProfile) :
    g.leftFlankγ 1 = leftRootPoint g := by
  have h : ¬(1 : ℝ) ≤ 4 / 5 := by norm_num
  unfold leftFlankγ leftRootPoint radialSegmentPoint circularArcPoint toothHalfAngle
  rw [ite_eq_right h]
  simp only [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num,
    show (1 / 5 : ℝ) * 5 = 1 by norm_num, one_mul]
  ring_nf

theorem root_gap_start (g : GearProfile) :
    g.rootGapArcγ 0 = leftRootPoint g := by
  unfold rootGapArcγ rootGapArcAngle leftRootPoint circularArcPoint toothHalfAngle
  split_ifs
  · simp [mul_zero, add_zero]
  · linarith

theorem root_gap_end (g : GearProfile) :
    g.rootGapArcγ 1 = rightRootPoint g := by
  have h : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
  unfold rootGapArcγ rootGapArcAngle rightRootPoint circularArcPoint toothHalfAngle
  rw [ite_eq_right h]
  simp only [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
  ring_nf

theorem closedTooth_start (g : GearProfile) :
    g.closedToothCurve.γ 0 = rightRootPoint g := by
  simp [closedToothCurve, piecewiseCurve4, right_flank_start]

theorem closedTooth_end (g : GearProfile) :
    g.closedToothCurve.γ 4 = rightRootPoint g := by
  unfold closedToothCurve piecewiseCurve4
  norm_num
  exact root_gap_end g

/-- 1 歯分の外郭は閉曲線である。 -/
theorem closedTooth_is_closed (g : GearProfile) :
    g.closedToothCurve.γ 4 = g.closedToothCurve.γ 0 := by
  rw [closedTooth_end, closedTooth_start]

/-! ## C⁰ 連続性（区間接続点） -/

/-- 右フランク内の半径区間と involute 区間の接続点。 -/
theorem right_flank_radial_involute_join (g : GearProfile) :
    g.rightFlankγ (1 / 5) =
      rotatePoint (toothHalfAngle g) (involutePoint (baseRadius g) 0) := by
  have hu : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  unfold rightFlankγ
  rw [ite_eq_left hu]
  simp [radialSegmentPoint, circularArcPoint, toothHalfAngle, involutePoint_zero, rotatePoint,
    RigidTransform.rotation, RigidTransform.apply, RigidTransform.origin, mkPoint]
  constructor <;> ring

/-- 右フランク先端と歯頂アーク始点の接続点。 -/
theorem right_flank_addendum_join (g : GearProfile) (h : ClosedToothHypotheses g) :
    g.rightFlankγ 1 = g.addendumArcγ 0 := by
  have hu : ¬(1 : ℝ) ≤ 1 / 5 := by norm_num
  let r_b := baseRadius g
  let tM := involuteTMax g
  let θ₀ := Real.arctan ((involutePoint r_b tM) 1 / (involutePoint r_b tM) 0)
  have hmirror := mirrorInvolutePoint_eq_circularArc r_b tM h.base_pos h.tip_x_pos
  have hradius : r_b * Real.sqrt (1 + tM ^ 2) = addendumRadius g := by
    rw [← involutePoint_dist_origin r_b tM h.base_pos, ClosedToothHypotheses.tip_on_addendum g h]
  have hR : g.rightFlankγ 1 = rotatePoint (toothHalfAngle g) (mirrorInvolutePoint r_b tM) := by
    unfold rightFlankγ
    rw [ite_eq_right hu]
    congr 1
    rw [show ((1 : ℝ) - 1 / 5) / (4 / 5) = 1 by norm_num, one_mul]
  have hA : g.addendumArcγ 0 =
      circularArcPoint (addendumRadius g) (toothHalfAngle g - θ₀) := by
    unfold addendumArcγ involutePolarAngle
    simp [θ₀, r_b, tM]
  rw [hR, hA, hmirror, hradius]
  simpa [sub_eq_neg_add] using
    rotatePoint_circularArc (toothHalfAngle g) (addendumRadius g) (-θ₀)

/-- 歯頂アーク終点と左フランク先端の接続点。 -/
theorem addendum_left_flank_join (g : GearProfile) (h : ClosedToothHypotheses g) :
    g.addendumArcγ 1 = g.leftFlankγ 0 := by
  have hu : (0 : ℝ) ≤ 4 / 5 := by norm_num
  let r_b := baseRadius g
  let tM := involuteTMax g
  let θ₀ := Real.arctan ((involutePoint r_b tM) 1 / (involutePoint r_b tM) 0)
  have hinv := involutePoint_eq_circularArcPoint r_b tM h.base_pos h.tip_x_pos
  have hradius : r_b * Real.sqrt (1 + tM ^ 2) = addendumRadius g := by
    rw [← involutePoint_dist_origin r_b tM h.base_pos, ClosedToothHypotheses.tip_on_addendum g h]
  have hA : g.addendumArcγ 1 =
      circularArcPoint (addendumRadius g) (-toothHalfAngle g + θ₀) := by
    unfold addendumArcγ involutePolarAngle
    simp [θ₀, r_b, tM]
  have hL : g.leftFlankγ 0 = rotatePoint (-toothHalfAngle g) (involutePoint r_b tM) := by
    unfold leftFlankγ
    rw [ite_eq_left hu]
    simp [r_b, tM]
  rw [hA, hL, hinv, hradius]
  simpa [add_comm] using
    (rotatePoint_circularArc (-toothHalfAngle g) (addendumRadius g) θ₀).symm

/-- 閉曲線の区間 0/1 接続点（右フランク → 歯頂アーク）。 -/
theorem closedTooth_join_at_one (g : GearProfile) (h : ClosedToothHypotheses g) :
    g.closedToothCurve.γ 1 = g.addendumArcγ 0 := by
  simp [closedToothCurve, piecewiseCurve4, right_flank_addendum_join g h]

/-- 閉曲線の区間 1/2 接続点（歯頂アーク → 左フランク）。 -/
theorem closedTooth_join_at_two (g : GearProfile) (h : ClosedToothHypotheses g) :
    g.addendumArcγ 1 = g.leftFlankγ 0 := by
  exact addendum_left_flank_join g h

/-- 左フランクと歯底溝アークの接続点。 -/
theorem left_flank_root_gap_join (g : GearProfile) :
    g.leftFlankγ 1 = g.rootGapArcγ 0 := by
  rw [left_flank_end, root_gap_start]

/-- 閉曲線の区間 2/3 接続点（左フランク → 歯底溝アーク）。 -/
theorem closedTooth_join_at_three (g : GearProfile) :
    g.leftFlankγ 1 = g.rootGapArcγ 0 := by
  exact left_flank_root_gap_join g

/-- 歯底溝アークと右フランク根元の接続（閉曲線の端点一致）。 -/
theorem root_gap_right_flank_join (g : GearProfile) :
    g.rootGapArcγ 1 = g.rightFlankγ 0 := by
  rw [root_gap_end, right_flank_start]

end GearMesh2D
