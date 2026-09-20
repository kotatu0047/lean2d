import GearMesh2D.Geometry.OutlineBounds
import GearMesh2D.Geometry.InvoluteNormal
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

open GearProfile RigidTransform RealInnerProductSpace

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
theorem dist_interferencePoint_origin (g : GearProfile) :
    dist2D (rackLineOfActionPoint g (interferenceDistance g)) origin = baseRadius g := by
  have hb := (baseRadius_pos g).le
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

/-- 切下げを避けるための最小転位量 `x_min = 1 - z sin²α / 2`。

`α = 20°` なら `x_min = (17 - z)/17` に相当する。 -/
noncomputable def minProfileShift (g : GearProfile) : ℝ :=
  1 - (g.teeth : ℝ) * Real.sin g.pressureAngle ^ 2 / 2

/-- **切下げを避ける転位量の条件 `x ≥ x_min`。**

歯数が切下げ限界を下回っても、正の転位で切下げを避けられるという設計上の事実。 -/
theorem noUndercut_iff_minProfileShift_le (g : GearProfile) :
    NoUndercut g ↔ minProfileShift g ≤ g.profileShift := by
  have hs := sin_pressureAngle_pos g
  have hm := g.module_pos
  unfold NoUndercut rackCutDepth interferenceDepth pitchRadius minProfileShift
  constructor <;> intro h <;> nlinarith [h, hs, hm, sq_nonneg (Real.sin g.pressureAngle)]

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
theorem baseRadius_le_formRadius (g : GearProfile) :
    baseRadius g ≤ formRadius g := by
  have hb := (baseRadius_pos g).le
  unfold formRadius
  rw [show baseRadius g = Real.sqrt (baseRadius g ^ 2) from (Real.sqrt_sq hb).symm]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (rackCutDistance g - interferenceDistance g)]

/-- 切下げがちょうど限界のときフォーム円は基円に一致する。 -/
theorem formRadius_eq_baseRadius_iff (g : GearProfile) :
    formRadius g = baseRadius g ↔ rackCutDistance g = interferenceDistance g := by
  have hb := (baseRadius_pos g).le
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

/-! ## 創成定理

工具のフランクは直線で、その法線はつねに作用線に一致する（共通法線が 1 本の
直線に固定される = 共役作用）。転がり角 `φ` での接触点は作用線上の
`s = r_b φ` の位置にあり、歯車座標系に戻すと **involute 曲線そのもの** を描く。

これが「なぜ involute 歯形なのか」の答えで、`Geometry/Involute.lean` で
天下り的に定義した曲線が、ラック創成の帰結として得られることを示す。 -/

/-- 工具フランクの方向 `(cos α, sin α)`。 -/
noncomputable def rackFlankDir (g : GearProfile) : Point2D :=
  mkPoint (Real.cos g.pressureAngle) (Real.sin g.pressureAngle)

/-- ラック創成の作用線の方向 `(-sin α, cos α)`。 -/
noncomputable def rackLineOfActionDir (g : GearProfile) : Point2D :=
  mkPoint (-Real.sin g.pressureAngle) (Real.cos g.pressureAngle)

/-- **工具フランクは作用線と直交する**（作用線がフランクの法線）。 -/
theorem inner_rackFlankDir_rackLineOfActionDir (g : GearProfile) :
    ⟪rackFlankDir g, rackLineOfActionDir g⟫ = 0 := by
  unfold rackFlankDir rackLineOfActionDir
  rw [inner_mkPoint]
  ring

/-- 転がり角 `φ` での工具フランク（固定座標系）。ピッチ線とは `(r_p, r_p φ)` で交わる。 -/
noncomputable def rackFlankLine (g : GearProfile) (φ : ℝ) : Set Point2D :=
  lineThrough (mkPoint (pitchRadius g) (pitchRadius g * φ)) (rackFlankDir g)

/-- 転がり角 `φ` での接触点（固定座標系）。作用線上の `s = r_b φ` の位置。 -/
noncomputable def rackContactPoint (g : GearProfile) (φ : ℝ) : Point2D :=
  rackLineOfActionPoint g (baseRadius g * φ)

/-- 接触点は作用線上にある（定義より）。 -/
theorem rackContactPoint_mem_lineOfAction (g : GearProfile) (φ : ℝ) :
    rackContactPoint g φ = rackLineOfActionPoint g (baseRadius g * φ) := rfl

/-- **接触点は工具フランク上にもある。** -/
theorem rackContactPoint_mem_rackFlankLine (g : GearProfile) (φ : ℝ) :
    rackContactPoint g φ ∈ rackFlankLine g φ := by
  refine ⟨-(pitchRadius g * φ * Real.sin g.pressureAngle), ?_⟩
  unfold rackContactPoint rackLineOfActionPoint rackFlankDir baseRadius
  ext i
  fin_cases i
  · simp [mkPoint]
    ring
  · simp [mkPoint]
    linear_combination (pitchRadius g * φ) * Real.sin_sq_add_cos_sq g.pressureAngle

/-- `φ = 0` では接触点はピッチ点。 -/
@[simp] theorem rackContactPoint_zero (g : GearProfile) :
    rackContactPoint g 0 = mkPoint (pitchRadius g) 0 := by
  unfold rackContactPoint
  rw [mul_zero, rackLineOfActionPoint_zero]

/-- `R(α - t)` で回した involute 点の閉じた式。 -/
theorem rotatePoint_involutePoint_sub (r_b α t : ℝ) :
    rotatePoint (α - t) (involutePoint r_b t) =
      mkPoint (r_b * (Real.cos α + t * Real.sin α)) (r_b * (Real.sin α - t * Real.cos α)) := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
    involutePoint
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_sub, Real.sin_sub]
  · linear_combination (r_b * (Real.cos α + t * Real.sin α)) * Real.cos_sq_add_sin_sq t
  · linear_combination (r_b * (Real.sin α - t * Real.cos α)) * Real.cos_sq_add_sin_sq t

/-- 接触点の閉じた式 `r_b (cos α + t sin α, sin α - t cos α)`（`t = tan α - φ`）。 -/
theorem rackContactPoint_eq_mkPoint (g : GearProfile) (φ : ℝ) :
    rackContactPoint g φ =
      mkPoint (baseRadius g * (Real.cos g.pressureAngle +
          (Real.tan g.pressureAngle - φ) * Real.sin g.pressureAngle))
        (baseRadius g * (Real.sin g.pressureAngle -
          (Real.tan g.pressureAngle - φ) * Real.cos g.pressureAngle)) := by
  have hcos : Real.cos g.pressureAngle ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩).ne'
  have hs : Real.tan g.pressureAngle * Real.cos g.pressureAngle = Real.sin g.pressureAngle := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hx : pitchRadius g - baseRadius g * φ * Real.sin g.pressureAngle =
      baseRadius g * (Real.cos g.pressureAngle +
        (Real.tan g.pressureAngle - φ) * Real.sin g.pressureAngle) := by
    unfold baseRadius
    linear_combination (-(pitchRadius g * Real.sin g.pressureAngle)) * hs +
      (-(pitchRadius g)) * Real.sin_sq_add_cos_sq g.pressureAngle
  have hy : baseRadius g * φ * Real.cos g.pressureAngle =
      baseRadius g * (Real.sin g.pressureAngle -
        (Real.tan g.pressureAngle - φ) * Real.cos g.pressureAngle) := by
    unfold baseRadius
    linear_combination (pitchRadius g * Real.cos g.pressureAngle) * hs
  unfold rackContactPoint rackLineOfActionPoint
  rw [hx, hy]

/-- 固定座標系での接触点は、回した involute 点に一致する。 -/
theorem rackContactPoint_eq_rotatePoint_involutePoint (g : GearProfile) (φ : ℝ) :
    rackContactPoint g φ =
      rotatePoint (g.pressureAngle - (Real.tan g.pressureAngle - φ))
        (involutePoint (baseRadius g) (Real.tan g.pressureAngle - φ)) := by
  rw [rotatePoint_involutePoint_sub, rackContactPoint_eq_mkPoint]

/-- **創成定理: ラック創成で削られる歯面は involute である。**

転がり角 `φ` の接触点を歯車座標系に戻すと、基円半径 `r_b` の involute の
パラメータ `t = tan α - φ` の点（位相 `-inv α` の回転）になる。`φ` が
`0` から `tan α` まで動くと `t` は `tan α` から `0` まで動き、接触点は
ピッチ円から基円まで involute 歯面をなぞる。 -/
theorem rotatePoint_rackContactPoint (g : GearProfile) (φ : ℝ) :
    rotatePoint (-φ) (rackContactPoint g φ) =
      rotatePoint (-involuteFunction g.pressureAngle)
        (involutePoint (baseRadius g) (Real.tan g.pressureAngle - φ)) := by
  rw [rackContactPoint_eq_rotatePoint_involutePoint, rotatePoint_rotatePoint]
  congr 1
  unfold involuteFunction
  ring

/-- 接触点の半径は `r_b √(1 + (tan α - φ)²)`。 -/
theorem dist_rackContactPoint_origin (g : GearProfile) (φ : ℝ) :
    dist2D (rackContactPoint g φ) origin =
      baseRadius g * Real.sqrt (1 + (Real.tan g.pressureAngle - φ) ^ 2) := by
  have hb := (baseRadius_pos g).le
  rw [rackContactPoint_eq_rotatePoint_involutePoint, dist2D_origin, norm_rotatePoint,
    ← dist2D_origin]
  exact involutePoint_dist_origin _ _ (baseRadius_pos g)

/-- **`φ = 0`（ピッチ点での接触）に対応する involute パラメータは `t = tan α`。**

`Geometry/InvoluteRadius.lean` の `involuteParamAtRadius_pitchRadius` を
創成の側から再現したもの。 -/
theorem rackContactParam_at_pitch (g : GearProfile) :
    Real.tan g.pressureAngle - 0 = Real.tan g.pressureAngle := sub_zero _

/-- **`φ = tan α` では接触点は基円上**（involute の始点）。 -/
theorem dist_rackContactPoint_tan (g : GearProfile) :
    dist2D (rackContactPoint g (Real.tan g.pressureAngle)) origin = baseRadius g := by
  have hb := (baseRadius_pos g).le
  rw [dist_rackContactPoint_origin g _, sub_self]
  simp

/-! ## 歯廓との整合

`Geometry/ClosedTooth.lean` の左フランクは involute を `-ψ`（`ψ` は基円上の
半歯角）だけ回した位置に置いたものだった。それがラック創成の結果と一致する
ことを確かめる。 -/

/-- **創成された歯面は、歯廓の左フランクを与える。**

ラック創成の接触点を歯車座標系に戻し、さらに `-π/(2z)` 回すと、
`ClosedTooth.lean` の左フランク（involute を `-ψ = -(π/(2z) + inv α)` 回したもの）
にちょうど一致する。歯廓の構成がラック創成と整合している。 -/
theorem rotate_rackContactPoint_eq_flank (g : GearProfile) (t : ℝ) :
    rotatePoint (-(pitchHalfAngle g))
        (rotatePoint (-(Real.tan g.pressureAngle - t))
          (rackContactPoint g (Real.tan g.pressureAngle - t))) =
      rotatePoint (-toothHalfAngle g) (involutePoint (baseRadius g) t) := by
  rw [rotatePoint_rackContactPoint, rotatePoint_rotatePoint, sub_sub_cancel]
  congr 1
  unfold toothHalfAngle pitchHalfAngle
  ring

/-- 歯廓の左フランク上の点は、ラック創成の接触点の回転で書ける。 -/
theorem leftFlankγ_eq_rotate_rackContactPoint (g : GearProfile) (u : ℝ) (hu : u ≤ 4 / 5) :
    g.leftFlankγ u =
      rotatePoint (-(pitchHalfAngle g))
        (rotatePoint (-(Real.tan g.pressureAngle - (1 - u / (4 / 5)) * involuteTMax g))
          (rackContactPoint g
            (Real.tan g.pressureAngle - (1 - u / (4 / 5)) * involuteTMax g))) := by
  rw [rotate_rackContactPoint_eq_flank]
  simp only [leftFlankγ]
  rw [ite_eq_left hu]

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
