import GearMesh2D.Geometry.Fillet
import GearMesh2D.Geometry.OutlineBounds

/-!
# 歯元トロコイド付きの閉曲線歯廓

`Geometry/ClosedTooth.lean` の `closedToothCurve` は歯元を「半径方向の線分＋
歯底円アーク」で近似していた。ここでは歯元を **ラック創成が実際に作る
トロコイド**（`Geometry/Fillet.lean`）に置き換えた歯廓を定義し、

* 閉じていること（`γ 4 = γ 0`）
* 各区間接続点での C⁰ 連続（歯先・フォーム点・歯底）
* 半径範囲 `r_p - h ≤ ‖γ s‖ ≤ r_a`

を証明する。フォーム点でのつなぎ目が本当につながるのは
`filletTrochoid_cornerContact_eq_involute`（工具コーナーが接触点に来る瞬間に
トロコイドと involute が出会う）による。

区間は元の歯廓と同じ 4 つ:
右フランク（歯底 → フォーム点 → 歯先）→ 歯頂アーク →
左フランク（歯先 → フォーム点 → 歯底）→ 歯底溝アーク。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## 鏡映 -/

/-- x 軸に関する鏡映。 -/
noncomputable def mirrorPoint (p : Point2D) : Point2D := mkPoint (p 0) (-p 1)

@[simp] theorem mirrorPoint_involutePoint (r_b t : ℝ) :
    mirrorPoint (involutePoint r_b t) = mirrorInvolutePoint r_b t := rfl

theorem mirrorPoint_rotatePoint (θ : ℝ) (p : Point2D) :
    mirrorPoint (rotatePoint θ p) = rotatePoint (-θ) (mirrorPoint p) := by
  have hp : p = mkPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp [mkPoint]
  rw [hp, rotatePoint_mkPoint]
  unfold mirrorPoint
  rw [rotatePoint_mkPoint]
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]
  ring

theorem mirrorPoint_circularArcPoint (r θ : ℝ) :
    mirrorPoint (circularArcPoint r θ) = circularArcPoint r (-θ) := by
  unfold mirrorPoint circularArcPoint
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]

theorem norm_mirrorPoint (p : Point2D) : ‖mirrorPoint p‖ = ‖p‖ := by
  have hp : ‖p‖ = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
    conv_lhs => rw [show p = mkPoint (p 0) (p 1) by ext i; fin_cases i <;> simp [mkPoint]]
    rw [norm_mkPoint]
  unfold mirrorPoint
  rw [norm_mkPoint, hp]
  congr 1
  ring

/-! ## 歯元トロコイド付きの歯廓 -/

/-- フォーム点の involute パラメータ `t_F = tan α - φ_c`。 -/
noncomputable def formParam (g : GearProfile) (h : ℝ) : ℝ :=
  Real.tan g.pressureAngle - cornerContactRollAngle g h

/-- 歯元弧の根元の極角（歯底円上）`π/(2z) + φ_min`。 -/
noncomputable def filletRootAngle (g : GearProfile) (h : ℝ) : ℝ :=
  Real.pi / (2 * (g.teeth : ℝ)) + filletMinRollAngle g h

/-- 左フランク（歯先 `u = 0` → フォーム点 `u = 4/5` → 歯底円 `u = 1`）。 -/
noncomputable def leftFlankFilletγ (g : GearProfile) (h u : ℝ) : Point2D :=
  if u ≤ 4 / 5 then
    rotatePoint (-toothHalfAngle g)
      (involutePoint (baseRadius g)
        (involuteTMax g + u / (4 / 5) * (formParam g h - involuteTMax g)))
  else
    rotatePoint (-(Real.pi / (2 * (g.teeth : ℝ)))) (filletγ g h (1 - (u - 4 / 5) * 5))

/-- 右フランク（歯底 `u = 0` → フォーム点 → 歯先 `u = 1`）。左フランクの鏡像。 -/
noncomputable def rightFlankFilletγ (g : GearProfile) (h u : ℝ) : Point2D :=
  mirrorPoint (leftFlankFilletγ g h (1 - u))

/-- 歯底溝アーク（左根元 → 右根元）。半径は `r_p - h`。 -/
noncomputable def rootGapArcFilletγ (g : GearProfile) (h u : ℝ) : Point2D :=
  circularArcPoint (pitchRadius g - h) (rootGapArcAngle (filletRootAngle g h) u)

/-- 歯元トロコイド付きの 1 歯分閉曲線 `s ∈ [0, 4]`。 -/
noncomputable def closedToothFilletCurve (g : GearProfile) (h : ℝ) : ParamCurve :=
  piecewiseCurve4
    (rightFlankFilletγ g h)
    (addendumArcγ g)
    (leftFlankFilletγ g h)
    (rootGapArcFilletγ g h)
    0 4 (by norm_num)

/-! ## 端点の値 -/

/-- 左フランクの歯先端（`u = 0`）は元の歯廓と同じ。 -/
theorem leftFlankFilletγ_zero (g : GearProfile) (h : ℝ) :
    leftFlankFilletγ g h 0 = leftFlankγ g 0 := by
  have hle : (0 : ℝ) ≤ 4 / 5 := by norm_num
  unfold leftFlankFilletγ leftFlankγ
  rw [ite_eq_left hle, ite_eq_left hle]
  norm_num

/-- 左フランクのフォーム点（`u = 4/5`）。 -/
theorem leftFlankFilletγ_form (g : GearProfile) (h : ℝ) :
    leftFlankFilletγ g h (4 / 5) =
      rotatePoint (-toothHalfAngle g) (involutePoint (baseRadius g) (formParam g h)) := by
  unfold leftFlankFilletγ
  rw [ite_eq_left (le_refl _)]
  norm_num

/-- 左フランクの歯底端（`u = 1`）は歯底円上、極角 `-(π/(2z) + φ_min)`。 -/
theorem leftFlankFilletγ_one (g : GearProfile) (h : ℝ) :
    leftFlankFilletγ g h 1 =
      circularArcPoint (pitchRadius g - h) (-filletRootAngle g h) := by
  have hb := baseRadius_pos g
  have hnot : ¬(1 : ℝ) ≤ 4 / 5 := by norm_num
  unfold leftFlankFilletγ
  rw [ite_eq_right hnot]
  norm_num
  rw [filletTrochoid_min g h, rotatePoint_circularArc]
  congr 1
  unfold filletRootAngle
  ring

/-- 右フランクの歯先端（`u = 1`）は元の歯廓と同じ。 -/
theorem rightFlankFilletγ_one (g : GearProfile) (h : ℝ) :
    rightFlankFilletγ g h 1 = rightFlankγ g 1 := by
  have hnot : ¬(1 : ℝ) ≤ 1 / 5 := by norm_num
  unfold rightFlankFilletγ
  rw [show (1 : ℝ) - 1 = 0 by norm_num, leftFlankFilletγ_zero]
  unfold leftFlankγ rightFlankγ
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 4 / 5), ite_eq_right hnot]
  rw [mirrorPoint_rotatePoint]
  norm_num

/-- 右フランクの歯底端（`u = 0`）。 -/
theorem rightFlankFilletγ_zero (g : GearProfile) (h : ℝ) :
    rightFlankFilletγ g h 0 =
      circularArcPoint (pitchRadius g - h) (filletRootAngle g h) := by
  have hb := baseRadius_pos g
  unfold rightFlankFilletγ
  rw [show (1 : ℝ) - 0 = 1 by norm_num, leftFlankFilletγ_one g h,
    mirrorPoint_circularArcPoint, neg_neg]

theorem rootGapArcFilletγ_zero (g : GearProfile) (h : ℝ) :
    rootGapArcFilletγ g h 0 = circularArcPoint (pitchRadius g - h) (-filletRootAngle g h) := by
  unfold rootGapArcFilletγ rootGapArcAngle
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

theorem rootGapArcFilletγ_one (g : GearProfile) (h : ℝ) :
    rootGapArcFilletγ g h 1 = circularArcPoint (pitchRadius g - h) (filletRootAngle g h) := by
  have hnot : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
  unfold rootGapArcFilletγ rootGapArcAngle
  rw [ite_eq_right hnot]
  norm_num

/-! ## 閉性と C⁰ 連続 -/

theorem closedToothFillet_start (g : GearProfile) (h : ℝ) :
    (closedToothFilletCurve g h).γ 0 =
      circularArcPoint (pitchRadius g - h) (filletRootAngle g h) := by
  have hb := baseRadius_pos g
  simp [closedToothFilletCurve, piecewiseCurve4, rightFlankFilletγ_zero g h]

theorem closedToothFillet_end (g : GearProfile) (h : ℝ) :
    (closedToothFilletCurve g h).γ 4 =
      circularArcPoint (pitchRadius g - h) (filletRootAngle g h) := by
  unfold closedToothFilletCurve piecewiseCurve4
  norm_num
  exact rootGapArcFilletγ_one g h

/-- **歯元トロコイド付きの歯廓も閉曲線。** -/
theorem closedToothFillet_is_closed (g : GearProfile) (h : ℝ) :
    (closedToothFilletCurve g h).γ 4 = (closedToothFilletCurve g h).γ 0 := by
  have hb := baseRadius_pos g
  rw [closedToothFillet_end, closedToothFillet_start g h]

/-- 区間 0/1 接続点（右フランクの歯先 → 歯頂アーク）。 -/
theorem closedToothFillet_join_at_one (g : GearProfile) (h : ℝ)
    (hyp : ClosedToothHypotheses g) :
    (closedToothFilletCurve g h).γ 1 = addendumArcγ g 0 := by
  have := right_flank_addendum_join g hyp
  simp [closedToothFilletCurve, piecewiseCurve4, rightFlankFilletγ_one g h, this]

/-- 区間 1/2 接続点（歯頂アーク → 左フランクの歯先）。 -/
theorem closedToothFillet_join_at_two (g : GearProfile) (h : ℝ)
    (hyp : ClosedToothHypotheses g) :
    addendumArcγ g 1 = leftFlankFilletγ g h 0 := by
  rw [leftFlankFilletγ_zero]
  exact addendum_left_flank_join g hyp

/-- **区間 2/3 接続点（左フランクの歯底端 → 歯底溝アーク）。** -/
theorem closedToothFillet_join_at_three (g : GearProfile) (h : ℝ) :
    leftFlankFilletγ g h 1 = rootGapArcFilletγ g h 0 := by
  have hb := baseRadius_pos g
  rw [leftFlankFilletγ_one g h, rootGapArcFilletγ_zero]

/-- 歯底溝アークの終点は右フランクの始点（閉曲線の端点一致）。 -/
theorem closedToothFillet_root_join (g : GearProfile) (h : ℝ) :
    rootGapArcFilletγ g h 1 = rightFlankFilletγ g h 0 := by
  have hb := baseRadius_pos g
  rw [rootGapArcFilletγ_one, rightFlankFilletγ_zero g h]

/-! ## 半径範囲 -/

/-- 歯元トロコイド付き歯廓の半径範囲に必要な仮定。 -/
structure FilletHypotheses (g : GearProfile) (h : ℝ) : Prop where
  /-- 元の閉曲線歯廓の仮定。 -/
  base : ClosedToothHypotheses g
  /-- 工具歯先が届く最小半径は非負。 -/
  root_nonneg : 0 ≤ pitchRadius g - h
  /-- 歯底円は基円の内側。 -/
  root_le_base : pitchRadius g - h ≤ baseRadius g
  /-- 工具の切り込み深さは非負。 -/
  h_nonneg : 0 ≤ h
  /-- フォーム点は基円の外側（切下げがない）。 -/
  form_nonneg : 0 ≤ formParam g h
  /-- フォーム点は歯先より内側。 -/
  form_le_tip : formParam g h ≤ involuteTMax g

/-- 歯元弧上の点は歯頂円の内側。 -/
theorem filletγ_norm_le (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖filletγ g h u‖ ≤ addendumRadius g := by
  have hb := hyp.base.base_pos
  have hmono := dist_filletγ_le g h u hyp.h_nonneg hu0 hu1
  rw [dist2D_origin, dist2D_origin] at hmono
  refine le_trans hmono ?_
  rw [filletγ_one, filletTrochoid_cornerContact_eq_involute g h, norm_rotatePoint]
  exact involute_norm_le_addendum g hyp.base hyp.form_nonneg hyp.form_le_tip

/-- 歯元弧上の点は歯底円の外側。 -/
theorem filletγ_norm_ge (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h) (u : ℝ) :
    pitchRadius g - h ≤ ‖filletγ g h u‖ := by
  have := dist_filletγ_ge g h u hyp.root_nonneg
  rwa [dist2D_origin] at this

/-- 左フランク上の点は歯頂円の内側。 -/
theorem leftFlankFillet_norm_le (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖leftFlankFilletγ g h u‖ ≤ addendumRadius g := by
  simp only [leftFlankFilletγ]
  split_ifs with hc
  · rw [norm_rotatePoint]
    have hv0 : 0 ≤ u / (4 / 5) := by positivity
    have hv1 : u / (4 / 5) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    refine involute_norm_le_addendum g hyp.base ?_ ?_
    · nlinarith [hyp.form_nonneg, hyp.form_le_tip, hv0, hv1]
    · nlinarith [hyp.form_nonneg, hyp.form_le_tip, hv0, hv1]
  · rw [norm_rotatePoint]
    refine filletγ_norm_le g h hyp ?_ ?_
    · nlinarith [hu1]
    · nlinarith [not_le.mp hc]

/-- 左フランク上の点は歯底円の外側。 -/
theorem leftFlankFillet_norm_ge (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    (u : ℝ) : pitchRadius g - h ≤ ‖leftFlankFilletγ g h u‖ := by
  simp only [leftFlankFilletγ]
  split_ifs with hc
  · rw [norm_rotatePoint]
    exact le_trans hyp.root_le_base (involute_norm_ge_base g hyp.base _)
  · rw [norm_rotatePoint]
    exact filletγ_norm_ge g h hyp _

/-- 右フランクは左フランクの鏡像なので同じ範囲に収まる。 -/
theorem rightFlankFillet_norm_le (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖rightFlankFilletγ g h u‖ ≤ addendumRadius g := by
  rw [rightFlankFilletγ, norm_mirrorPoint]
  exact leftFlankFillet_norm_le g h hyp (by linarith) (by linarith)

theorem rightFlankFillet_norm_ge (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    (u : ℝ) : pitchRadius g - h ≤ ‖rightFlankFilletγ g h u‖ := by
  rw [rightFlankFilletγ, norm_mirrorPoint]
  exact leftFlankFillet_norm_ge g h hyp _

theorem rootGapArcFillet_norm (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h) (u : ℝ) :
    ‖rootGapArcFilletγ g h u‖ = pitchRadius g - h := by
  simp only [rootGapArcFilletγ]
  exact norm_circularArcPoint _ _ hyp.root_nonneg

/-- **歯元トロコイド付きの歯廓も歯頂円の内側に収まる。** -/
theorem closedToothFillet_norm_le (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    {s : ℝ} (hs0 : 0 ≤ s) (_hs4 : s ≤ 4) :
    ‖(closedToothFilletCurve g h).γ s‖ ≤ addendumRadius g := by
  have hu : (s - 0) / (4 - 0) * 4 = s := by ring
  have hroot : pitchRadius g - h ≤ addendumRadius g :=
    le_trans hyp.root_le_base hyp.base.base_lt_addendum.le
  simp only [closedToothFilletCurve, piecewiseCurve4, hu]
  split_ifs with h1 h2 h3
  · exact rightFlankFillet_norm_le g h hyp hs0 h1
  · exact (addendumArc_norm g hyp.base (s - 1)).le
  · exact leftFlankFillet_norm_le g h hyp (by linarith) (by linarith)
  · rw [rootGapArcFillet_norm g h hyp]
    exact hroot

/-- **歯元トロコイド付きの歯廓は工具歯先が届く円の外側に収まる。**

頂隙込みの工具歯先（`h = m (1.25 - x)`）なら、これは歯底円のこと。 -/
theorem closedToothFillet_norm_ge (g : GearProfile) (h : ℝ) (hyp : FilletHypotheses g h)
    {s : ℝ} (_hs0 : 0 ≤ s) (_hs4 : s ≤ 4) :
    pitchRadius g - h ≤ ‖(closedToothFilletCurve g h).γ s‖ := by
  have hu : (s - 0) / (4 - 0) * 4 = s := by ring
  have hroot : pitchRadius g - h ≤ addendumRadius g :=
    le_trans hyp.root_le_base hyp.base.base_lt_addendum.le
  simp only [closedToothFilletCurve, piecewiseCurve4, hu]
  split_ifs with h1 h2 h3
  · exact rightFlankFillet_norm_ge g h hyp s
  · rw [addendumArc_norm g hyp.base]
    exact hroot
  · exact leftFlankFillet_norm_ge g h hyp _
  · rw [rootGapArcFillet_norm g h hyp]

/-- **フォーム点でのつなぎ目**: 歯元トロコイドの端が involute 歯面の端に一致する。 -/
theorem fillet_form_join (g : GearProfile) (h : ℝ) :
    rotatePoint (-(pitchHalfAngle g)) (filletγ g h 1) =
      rotatePoint (-toothHalfAngle g) (involutePoint (baseRadius g) (formParam g h)) := by
  have hb := baseRadius_pos g
  rw [filletγ_one, filletTrochoid_cornerContact_eq_involute g h, rotatePoint_rotatePoint]
  congr 1
  unfold toothHalfAngle pitchHalfAngle
  ring

end GearMesh2D
