import GearMesh2D.Geometry.OutlineBounds
import GearMesh2D.Geometry.InvoluteRadius

/-!
# ラック創成と切下げ（アンダーカット）

歯車はラック工具（ホブ）で切られる。工具のピッチ線が歯車のピッチ円を転がり、
工具の直線状のフランクが involute 歯面を、工具の歯先角がトロコイド状の歯元曲線を
作る。この創成過程から

* **切下げ限界歯数** `z ≥ 2 (1 - x) / sin²α`
* **歯元曲線（トロコイド）は歯底円の外側にあり、1 点で接する**
* **有効歯形の下端（フォーム円）の半径**

を導く。これまで `z ≥ 17` は外から与える仮定だったが、その根拠を与えることに
なる（20° の理論限界は `2/sin²20° ≈ 17.097` なので、厳密には `z ≥ 18`。
`z = 17` は実用上許容される範囲の切下げが生じる — `Theorems/UndercutMesh.lean`）。

## 座標系

歯車の中心を原点、ピッチ点を `P = (r_p, 0)` に取る。工具のピッチ線は直線
`x = r_p` で、工具は `y` 方向に動く。工具のフランクはピッチ線の法線から `α`
傾いているので、`P` を通る **作用線** は方向 `(-sin α, cos α)` を持ち、
原点からの距離は `r_p cos α = r_b`（基円に接する）。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## ラック創成の作用線 -/

/-- 工具のピッチ線（`x = r_p`）から測った深さ。歯車の中心へ向かう向きが正。 -/
noncomputable def rackDepth (g : GearProfile) (p : Point2D) : ℝ := pitchRadius g - p 0

/-- ラック創成の作用線上の点（ピッチ点 `P` から距離 `s`）。 -/
noncomputable def rackLineOfActionPoint (g : GearProfile) (s : ℝ) : Point2D :=
  mkPoint (pitchRadius g - s * Real.sin g.pressureAngle) (s * Real.cos g.pressureAngle)

@[simp] theorem rackLineOfActionPoint_zero (g : GearProfile) :
    rackLineOfActionPoint g 0 = mkPoint (pitchRadius g) 0 := by
  unfold rackLineOfActionPoint
  simp

/-- **作用線上の点の深さは `s sin α`。** -/
theorem rackDepth_rackLineOfActionPoint (g : GearProfile) (s : ℝ) :
    rackDepth g (rackLineOfActionPoint g s) = s * Real.sin g.pressureAngle := by
  unfold rackDepth rackLineOfActionPoint
  simp [mkPoint]

/-- **作用線上の点と中心の距離は `√(r_b² + (s - r_p sin α)²)`。**

基円との接点（干渉点）が原点から作用線への垂線の足であることを表す。 -/
theorem dist_rackLineOfActionPoint_origin (g : GearProfile) (s : ℝ) :
    dist2D (rackLineOfActionPoint g s) origin =
      Real.sqrt (baseRadius g ^ 2 + (s - pitchRadius g * Real.sin g.pressureAngle) ^ 2) := by
  rw [dist2D_origin, rackLineOfActionPoint, norm_mkPoint]
  congr 1
  unfold baseRadius
  linear_combination (s ^ 2 - pitchRadius g ^ 2) * Real.sin_sq_add_cos_sq g.pressureAngle

/-! ## 干渉点

作用線と基円の接点。ピッチ点からの距離は `r_p sin α`、深さは `r_p sin²α`。
工具の歯先線がこれより深いところで作用線を横切ると、工具は基円より内側の
「involute でない」領域まで削り込み、歯面の一部を削り取る（切下げ）。 -/

/-- 干渉点までのピッチ点からの距離 `r_p sin α`。 -/
noncomputable def interferenceDistance (g : GearProfile) : ℝ :=
  pitchRadius g * Real.sin g.pressureAngle

/-- 干渉点の深さ `r_p sin²α`。 -/
noncomputable def interferenceDepth (g : GearProfile) : ℝ :=
  pitchRadius g * Real.sin g.pressureAngle ^ 2

theorem rackDepth_interferencePoint (g : GearProfile) :
    rackDepth g (rackLineOfActionPoint g (interferenceDistance g)) = interferenceDepth g := by
  rw [rackDepth_rackLineOfActionPoint]
  unfold interferenceDistance interferenceDepth
  ring

/-- **干渉点は基円上にある。** -/
theorem dist_interferencePoint_origin (g : GearProfile) (hb : 0 ≤ baseRadius g) :
    dist2D (rackLineOfActionPoint g (interferenceDistance g)) origin = baseRadius g := by
  rw [dist_rackLineOfActionPoint_origin]
  unfold interferenceDistance
  rw [sub_self]
  simp [Real.sqrt_sq hb]

/-! ## 切下げ限界 -/

/-- 工具の切り込み深さ `m (1 - x)`（ピッチ線から歯先線まで。頂隙 `0.25 m` を
除いた、歯面を削る部分の深さ）。 -/
noncomputable def rackCutDepth (g : GearProfile) : ℝ := g.module * (1 - g.profileShift)

/-- 工具の歯先線が作用線を横切る位置（ピッチ点から測る）。 -/
noncomputable def rackCutDistance (g : GearProfile) : ℝ :=
  rackCutDepth g / Real.sin g.pressureAngle

theorem sin_pressureAngle_pos (g : GearProfile) : 0 < Real.sin g.pressureAngle :=
  Real.sin_pos_of_pos_of_lt_pi g.pressureAngle_pos
    (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos])

theorem rackDepth_rackCutDistance (g : GearProfile) :
    rackDepth g (rackLineOfActionPoint g (rackCutDistance g)) = rackCutDepth g := by
  rw [rackDepth_rackLineOfActionPoint, rackCutDistance,
    div_mul_cancel₀ _ (sin_pressureAngle_pos g).ne']

/-- **切下げが起きない条件**: 工具の歯先線が干渉点より浅いところで作用線を
横切ること。 -/
def NoUndercut (g : GearProfile) : Prop := rackCutDepth g ≤ interferenceDepth g

/-- 深さの条件は作用線上の位置の条件と同値。 -/
theorem noUndercut_iff_distance_le (g : GearProfile) :
    NoUndercut g ↔ rackCutDistance g ≤ interferenceDistance g := by
  have hs := sin_pressureAngle_pos g
  unfold NoUndercut rackCutDistance interferenceDistance interferenceDepth
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> nlinarith [h, hs]

/-- **切下げ限界歯数 `z ≥ 2 (1 - x) / sin²α`。**

歯車設計の古典的な公式。標準歯（`x = 0`）・`α = 20°` なら `z ≥ 17.097…`。 -/
theorem noUndercut_iff_teeth_ge (g : GearProfile) :
    NoUndercut g ↔ 2 * (1 - g.profileShift) / Real.sin g.pressureAngle ^ 2 ≤ (g.teeth : ℝ) := by
  have hs := sin_pressureAngle_pos g
  have hm := g.module_pos
  unfold NoUndercut rackCutDepth interferenceDepth pitchRadius
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [h, hs, hm, sq_nonneg (Real.sin g.pressureAngle)]

/-- 切下げ限界歯数。 -/
noncomputable def undercutTeethLimit (α x : ℝ) : ℝ := 2 * (1 - x) / Real.sin α ^ 2

theorem noUndercut_iff_undercutTeethLimit_le (g : GearProfile) :
    NoUndercut g ↔ undercutTeethLimit g.pressureAngle g.profileShift ≤ (g.teeth : ℝ) :=
  noUndercut_iff_teeth_ge g

/-- 正の転位は切下げ限界歯数を下げる（転位が切下げを防ぐ、という設計上の事実）。 -/
theorem undercutTeethLimit_antitone (α : ℝ) (hs : 0 < Real.sin α) {x y : ℝ} (h : x ≤ y) :
    undercutTeethLimit α y ≤ undercutTeethLimit α x := by
  have hs2 : 0 < Real.sin α ^ 2 := by positivity
  unfold undercutTeethLimit
  rw [div_le_div_iff_of_pos_right hs2]
  linarith

/-! ## 有効歯形の下端（フォーム円）

工具の歯先線が作用線を横切る点より内側には involute は作られない。その点の
半径がフォーム円半径で、切下げがなければ基円以上になる。 -/

/-- フォーム円半径（有効 involute 歯形の下端）。 -/
noncomputable def formRadius (g : GearProfile) : ℝ :=
  Real.sqrt (baseRadius g ^ 2 + (rackCutDistance g - interferenceDistance g) ^ 2)

theorem dist_formPoint_origin (g : GearProfile) :
    dist2D (rackLineOfActionPoint g (rackCutDistance g)) origin = formRadius g := by
  rw [dist_rackLineOfActionPoint_origin]
  rfl

/-- **フォーム円は基円の外側。** -/
theorem baseRadius_le_formRadius (g : GearProfile) (hb : 0 ≤ baseRadius g) :
    baseRadius g ≤ formRadius g := by
  unfold formRadius
  rw [show baseRadius g = Real.sqrt (baseRadius g ^ 2) from (Real.sqrt_sq hb).symm]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (rackCutDistance g - interferenceDistance g)]

/-- 切下げがちょうど限界のときフォーム円は基円に一致する。 -/
theorem formRadius_eq_baseRadius_iff (g : GearProfile) (hb : 0 ≤ baseRadius g) :
    formRadius g = baseRadius g ↔ rackCutDistance g = interferenceDistance g := by
  have hX : (0 : ℝ) ≤ baseRadius g ^ 2 + (rackCutDistance g - interferenceDistance g) ^ 2 := by
    positivity
  constructor
  · intro h
    have h2 : formRadius g ^ 2 = baseRadius g ^ 2 := by rw [h]
    rw [formRadius, Real.sq_sqrt hX] at h2
    have h3 : (rackCutDistance g - interferenceDistance g) ^ 2 = 0 := by linarith
    have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    linarith
  · intro h
    rw [formRadius, h, sub_self]
    simp [Real.sqrt_sq hb]

/-- フォーム点の、作用線上での位置（基円との接点から測る）。

`Meshing/ContactInterval.lean` の `flankRange₁` と同じ座標。 -/
noncomputable def formPos (g : GearProfile) : ℝ :=
  interferenceDistance g - rackCutDistance g

theorem formPos_nonneg (g : GearProfile) (h : NoUndercut g) : 0 ≤ formPos g := by
  have := (noUndercut_iff_distance_le g).mp h
  unfold formPos
  linarith

theorem formRadius_eq (g : GearProfile) :
    formRadius g = Real.sqrt (baseRadius g ^ 2 + formPos g ^ 2) := by
  unfold formRadius formPos
  congr 1
  ring

/-! ## トロコイド（歯元曲線）

工具の歯先角がピッチ線から深さ `h`、ピッチ線に沿う位置 `u` にあるとき、
転がり角 `φ` で歯車座標系に描く軌跡。工具が `r_p φ` 進む間に歯車が `φ` 回る。 -/

/-- 工具に固定された点が歯車座標系に描く軌跡（トロコイド）。 -/
noncomputable def trochoidPoint (g : GearProfile) (h u φ : ℝ) : Point2D :=
  rotatePoint (-φ) (mkPoint (pitchRadius g - h) (u + pitchRadius g * φ))

@[simp] theorem trochoidPoint_zero (g : GearProfile) (h u : ℝ) :
    trochoidPoint g h u 0 = mkPoint (pitchRadius g - h) u := by
  unfold trochoidPoint rotatePoint RigidTransform.rotation RigidTransform.apply
    RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint]

/-- トロコイド上の点の半径。 -/
theorem dist_trochoidPoint_origin (g : GearProfile) (h u φ : ℝ) :
    dist2D (trochoidPoint g h u φ) origin =
      Real.sqrt ((pitchRadius g - h) ^ 2 + (u + pitchRadius g * φ) ^ 2) := by
  rw [dist2D_origin, trochoidPoint, norm_rotatePoint, norm_mkPoint]

/-- **トロコイドは半径 `r_p - h` の円の外側にある。**

工具の歯先が届く最小半径がちょうど `r_p - h`。頂隙込みの工具歯先
（`h = m (1.25 - x)`）ではこれが歯底円半径 `r_d` に一致する。 -/
theorem dist_trochoidPoint_ge (g : GearProfile) (h u φ : ℝ) (hh : 0 ≤ pitchRadius g - h) :
    pitchRadius g - h ≤ dist2D (trochoidPoint g h u φ) origin := by
  rw [dist_trochoidPoint_origin, Real.le_sqrt hh (by positivity)]
  nlinarith [sq_nonneg (u + pitchRadius g * φ)]

/-- **トロコイドが最小半径に達するのはちょうど 1 点（工具の歯先がピッチ点の
真下に来る瞬間）。** -/
theorem dist_trochoidPoint_eq_iff (g : GearProfile) (h u φ : ℝ)
    (hh : 0 ≤ pitchRadius g - h) :
    dist2D (trochoidPoint g h u φ) origin = pitchRadius g - h ↔ u + pitchRadius g * φ = 0 := by
  have hX : (0 : ℝ) ≤ (pitchRadius g - h) ^ 2 + (u + pitchRadius g * φ) ^ 2 := by positivity
  rw [dist_trochoidPoint_origin]
  constructor
  · intro he
    have h2 : (pitchRadius g - h) ^ 2 + (u + pitchRadius g * φ) ^ 2 = (pitchRadius g - h) ^ 2 := by
      have hc := congrArg (fun y : ℝ => y ^ 2) he
      simpa [Real.sq_sqrt hX] using hc
    have h3 : (u + pitchRadius g * φ) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  · intro he
    rw [he]
    simp [Real.sqrt_sq hh]

/-- 頂隙込みの工具歯先深さ `m (1.25 - x)`。 -/
noncomputable def rackTipDepth (g : GearProfile) : ℝ := g.module * (1.25 - g.profileShift)

/-- **工具の歯先が届く最小半径は歯底円半径**（偏差 0 のとき）。

`dedendumRadius` の定義がラック創成と整合していることの確認。 -/
theorem pitchRadius_sub_rackTipDepth (g : GearProfile) (hd : g.dedendumOffset = 0) :
    pitchRadius g - rackTipDepth g = dedendumRadius g := by
  unfold rackTipDepth dedendumRadius
  rw [hd]
  ring

/-- **歯元のトロコイドは歯底円の外側にあり、1 点で接する。** -/
theorem dist_trochoidPoint_dedendum (g : GearProfile) (u φ : ℝ) (hd : g.dedendumOffset = 0)
    (hr : 0 ≤ dedendumRadius g) :
    dedendumRadius g ≤ dist2D (trochoidPoint g (rackTipDepth g) u φ) origin := by
  rw [← pitchRadius_sub_rackTipDepth g hd]
  exact dist_trochoidPoint_ge g _ u φ (by rw [pitchRadius_sub_rackTipDepth g hd]; exact hr)

end GearMesh2D
