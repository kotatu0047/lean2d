import GearMesh2D.Geometry.InvoluteNormal
import GearMesh2D.Geometry.ClosedTooth
import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Meshing.Kinematics

/-!
# 作用線と接触点

`Meshing/ContactRatio.lean` は「接触点が作用線上を等速で動く」ことを区間モデルの
**仮定** として置いていた。ここではそれを involute の幾何から導出する。

## 筋道

`Geometry/InvoluteNormal.lean` により、involute の法線は常に自分の基円に接し、
接点は基円上の点 `F(t) = r_b (cos t, sin t)`、involute 点は `F(t)` から法線方向に
`r_b t` 戻った位置にある。歯車を角 `θ` だけ回すと接点は `F(t + θ)` に移る。

したがってパラメータ `t` と回転角 `θ` が `t + θ = -α_w` を満たすとき、法線の接点は
基円上の固定点 `F(-α_w)` になり、法線は **回転によらない 1 本の直線**（作用線）に
一致する。そのときの接触点は作用線上の位置

`s = r_b (α_w + θ)`

にあり、回転角に比例して動く。1 歯分 `2π/z` 回れば `s` は基礎円ピッチ
`p_b = 2π r_b / z` だけ進む。
-/

namespace GearMesh2D

open GearProfile RealInnerProductSpace

/-! ## 回転の線形性 -/

theorem rotatePoint_sub (θ : ℝ) (p q : Point2D) :
    rotatePoint θ (p - q) = rotatePoint θ p - rotatePoint θ q := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

theorem rotatePoint_smul (θ c : ℝ) (p : Point2D) :
    rotatePoint θ (c • p) = c • rotatePoint θ p := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

theorem rotatePoint_add (θ : ℝ) (p q : Point2D) :
    rotatePoint θ (p + q) = rotatePoint θ p + rotatePoint θ q := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

/-- 回転で基円上の接点は `F(t + θ)` に移る。 -/
theorem rotatePoint_involuteNormalFoot (r_b θ t : ℝ) :
    rotatePoint θ (involuteNormalFoot r_b t) = involuteNormalFoot r_b (t + θ) := by
  unfold involuteNormalFoot
  exact rotatePoint_circularArc θ r_b t

/-- 回転で法線方向は `n(t + θ)` に移る。 -/
theorem rotatePoint_involuteNormalDir (θ t : ℝ) :
    rotatePoint θ (involuteNormalDir t) = involuteNormalDir (t + θ) := by
  unfold rotatePoint involuteNormalDir RigidTransform.rotation RigidTransform.apply
    RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_add, Real.sin_add] <;> ring

/-- `rotate θ (F + c • n)` の分解。 -/
theorem rotatePoint_add_smul (θ c : ℝ) (F n : Point2D) :
    rotatePoint θ (F + c • n) = rotatePoint θ F + c • rotatePoint θ n := by
  rw [rotatePoint_add, rotatePoint_smul]

/-- 鏡像 involute は接点 `F(-t)` から法線方向に `r_b t` 進んだ位置。 -/
theorem mirrorInvolutePoint_eq_foot (r_b t : ℝ) :
    mirrorInvolutePoint r_b t =
      involuteNormalFoot r_b (-t) + (r_b * t) • involuteNormalDir (-t) := by
  unfold mirrorInvolutePoint involutePoint involuteNormalFoot involuteNormalDir circularArcPoint
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg] <;> ring

/-- **回転した鏡像 involute 点は、接点 `F(-t+θ)` から法線方向に `r_b t` 進んだ位置。** -/
theorem rotatePoint_mirrorInvolutePoint_eq (r_b θ t : ℝ) :
    rotatePoint θ (mirrorInvolutePoint r_b t) =
      involuteNormalFoot r_b (-t + θ) + (r_b * t) • involuteNormalDir (-t + θ) := by
  rw [mirrorInvolutePoint_eq_foot, rotatePoint_add_smul, rotatePoint_involuteNormalFoot,
    rotatePoint_involuteNormalDir]

/-- **回転した involute 点は、接点から法線方向に `r_b t` 戻った位置。** -/
theorem rotatePoint_involutePoint_eq (r_b θ t : ℝ) :
    rotatePoint θ (involutePoint r_b t) =
      involuteNormalFoot r_b (t + θ) - (r_b * t) • involuteNormalDir (t + θ) := by
  have hbase : involutePoint r_b t =
      involuteNormalFoot r_b t - (r_b * t) • involuteNormalDir t := by
    rw [involuteNormalFoot_eq]; module
  rw [hbase, rotatePoint_sub, rotatePoint_smul, rotatePoint_involuteNormalFoot,
    rotatePoint_involuteNormalDir]

/-! ## 直線の言い換え -/

theorem mem_lineThrough_self (p d : Point2D) : p ∈ lineThrough p d :=
  ⟨0, by simp⟩

/-- 直線上の点を通り同じ方向の直線は同じ集合。 -/
theorem lineThrough_eq_of_mem {p d q : Point2D} (h : q ∈ lineThrough p d) :
    lineThrough q d = lineThrough p d := by
  obtain ⟨c, rfl⟩ := h
  ext r
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨c + s, by module⟩
  · rintro ⟨s, rfl⟩; exact ⟨s - c, by module⟩

/-- **点から直線までの距離**: 直線上の点 `f` について `f - c` が方向と直交するなら、
距離は `‖f - c‖`（垂線の足の特徴づけ）。 -/
theorem infDist_of_foot {c p d f : Point2D} (hf : f ∈ lineThrough p d)
    (horth : ⟪f - c, d⟫ = 0) (_hd : ‖d‖ = 1) :
    Metric.infDist c (lineThrough p d) = ‖f - c‖ := by
  have hline : lineThrough p d = lineThrough f d := (lineThrough_eq_of_mem hf).symm
  have hne : (lineThrough p d).Nonempty := ⟨f, hf⟩
  refine le_antisymm ?_ ?_
  · calc Metric.infDist c (lineThrough p d) ≤ dist c f := Metric.infDist_le_dist_of_mem hf
      _ = ‖f - c‖ := by rw [dist_comm, dist_eq_norm]
  · rw [Metric.le_infDist hne, hline]
    rintro q ⟨s, rfl⟩
    have hdec : f + s • d - c = (f - c) + s • d := by module
    have ho : ⟪f - c, s • d⟫ = 0 := by rw [real_inner_smul_right, horth, mul_zero]
    have hpy := norm_add_sq_real (f - c) (s • d)
    rw [ho] at hpy
    have hsq : ‖f - c‖ ^ 2 ≤ ‖f + s • d - c‖ ^ 2 := by
      rw [hdec, hpy]
      nlinarith [norm_nonneg (s • d)]
    rw [dist_comm, dist_eq_norm]
    nlinarith [hsq, norm_nonneg (f - c), norm_nonneg (f + s • d - c)]

/-! ## 作用線

両基円の共通内接線。中心線に対して作用圧力角 `α_w` だけ傾く。 -/

/-- 作用線の方向（単位ベクトル）`(sin α_w, cos α_w)`。 -/
noncomputable def lineOfActionDir (αw : ℝ) : Point2D := involuteNormalDir (-αw)

/-- 作用線と歯車 1 の基円の接点 `F₁ = r₁ (cos α_w, -sin α_w)`。 -/
noncomputable def lineOfActionFoot₁ (r₁ αw : ℝ) : Point2D := involuteNormalFoot r₁ (-αw)

/-- 作用線と歯車 2 の基円の接点（中心 `c₂` から見て極角 `π - α_w`）。 -/
noncomputable def lineOfActionFoot₂ (c₂ : Point2D) (r₂ αw : ℝ) : Point2D :=
  c₂ + involuteNormalFoot r₂ (Real.pi - αw)

/-- 作用線。 -/
noncomputable def lineOfAction (r₁ αw : ℝ) : Set Point2D :=
  lineThrough (lineOfActionFoot₁ r₁ αw) (lineOfActionDir αw)

theorem norm_lineOfActionDir (αw : ℝ) : ‖lineOfActionDir αw‖ = 1 :=
  norm_involuteNormalDir _

/-- **作用線は歯車 1 の基円に接する。** -/
theorem infDist_center₁_lineOfAction (r₁ αw : ℝ) (h : 0 ≤ r₁) :
    Metric.infDist (0 : Point2D) (lineOfAction r₁ αw) = r₁ := by
  have hmem : lineOfActionFoot₁ r₁ αw ∈
      lineThrough (involutePoint r₁ (-αw)) (involuteNormalDir (-αw)) :=
    involuteNormalFoot_mem_normalLine r₁ (-αw)
  have hline : lineOfAction r₁ αw =
      lineThrough (involutePoint r₁ (-αw)) (involuteNormalDir (-αw)) :=
    lineThrough_eq_of_mem hmem
  rw [hline]
  exact infDist_origin_normalLine r₁ (-αw) h

/-- 歯車 2 の接点は作用線上、`F₁` から `a sin α_w` の位置にある。 -/
theorem lineOfActionFoot₂_eq (r₁ r₂ a αw : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    lineOfActionFoot₂ (mkPoint a 0) r₂ αw =
      lineOfActionFoot₁ r₁ αw + (a * Real.sin αw) • lineOfActionDir αw := by
  unfold lineOfActionFoot₂ lineOfActionFoot₁ lineOfActionDir
    involuteNormalFoot involuteNormalDir circularArcPoint
  ext i
  fin_cases i <;>
    simp [mkPoint, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]
  · linear_combination Real.cos αw * hcos - a * Real.sin_sq_add_cos_sq αw
  · linear_combination (-Real.sin αw) * hcos

/-- 歯車 2 の接点は作用線上にある。 -/
theorem lineOfActionFoot₂_mem (r₁ r₂ a αw : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    lineOfActionFoot₂ (mkPoint a 0) r₂ αw ∈ lineOfAction r₁ αw :=
  ⟨a * Real.sin αw, lineOfActionFoot₂_eq r₁ r₂ a αw hcos⟩

/-- **作用線は歯車 2 の基円にも接する。**

したがって作用線は両基円の共通接線。 -/
theorem infDist_center₂_lineOfAction (r₁ r₂ a αw : ℝ) (h₂ : 0 ≤ r₂)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    Metric.infDist (mkPoint a 0) (lineOfAction r₁ αw) = r₂ := by
  have hsub : lineOfActionFoot₂ (mkPoint a 0) r₂ αw - mkPoint a 0 =
      involuteNormalFoot r₂ (Real.pi - αw) := by
    unfold lineOfActionFoot₂; module
  have horth : ⟪lineOfActionFoot₂ (mkPoint a 0) r₂ αw - mkPoint a 0, lineOfActionDir αw⟫ = 0 := by
    rw [hsub]
    unfold involuteNormalFoot lineOfActionDir involuteNormalDir circularArcPoint
    rw [inner_mkPoint]
    simp [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]
    ring
  rw [lineOfAction, infDist_of_foot (lineOfActionFoot₂_mem r₁ r₂ a αw hcos) horth
    (norm_lineOfActionDir αw), hsub, norm_involuteNormalFoot r₂ _ h₂]

/-! ## 接触点（歯車 1 側）

involute のパラメータ `t` と回転角 `θ` が `t + θ = -α_w` を満たすとき、法線の接点は
基円上の固定点になり、法線は作用線に一致する。 -/

/-- 回転角 `θ` で法線が作用線に一致するフランクのパラメータ。

歯廓の右フランク（`rightFlankγ`）と同じ鏡像 involute を使う。 -/
noncomputable def contactParam (αw θ : ℝ) : ℝ := αw + θ

/-- 歯車 1 側の接触点。 -/
noncomputable def contactPoint (r₁ αw θ : ℝ) : Point2D :=
  rotatePoint θ (mirrorInvolutePoint r₁ (contactParam αw θ))

/-- 接触点の作用線上の位置（接点 `F₁` から測る）。 -/
noncomputable def contactPos (r₁ αw θ : ℝ) : ℝ := r₁ * (αw + θ)

/-- **接触点は作用線上の位置 `r₁ (α_w + θ)` にある。** -/
theorem contactPoint_eq (r₁ αw θ : ℝ) :
    contactPoint r₁ αw θ =
      lineOfActionFoot₁ r₁ αw + contactPos r₁ αw θ • lineOfActionDir αw := by
  unfold contactPoint contactParam contactPos lineOfActionFoot₁ lineOfActionDir
  rw [rotatePoint_mirrorInvolutePoint_eq, show -(αw + θ) + θ = -αw by ring]

theorem contactPoint_mem_lineOfAction (r₁ αw θ : ℝ) :
    contactPoint r₁ αw θ ∈ lineOfAction r₁ αw :=
  ⟨contactPos r₁ αw θ, contactPoint_eq r₁ αw θ⟩

/-- **接触点における歯車 1 の法線は作用線そのもの。回転角によらない。** -/
theorem contactNormal_eq_lineOfAction (r₁ αw θ : ℝ) :
    lineThrough (contactPoint r₁ αw θ) (lineOfActionDir αw) = lineOfAction r₁ αw :=
  lineThrough_eq_of_mem (contactPoint_mem_lineOfAction r₁ αw θ)

/-- **接触点は回転角に比例して作用線上を動く**（速さは基円半径 × 角速度）。 -/
theorem contactPos_sub (r₁ αw θ θ' : ℝ) :
    contactPos r₁ αw θ' - contactPos r₁ αw θ = r₁ * (θ' - θ) := by
  unfold contactPos; ring

/-- **1 歯分回ると接触点は基礎円ピッチだけ進む。**

`Meshing/ContactRatio.lean` が区間モデルで仮定していた性質の導出。 -/
theorem contactPos_add_toothPitchAngle (g : GearProfile) (αw θ : ℝ) :
    contactPos (baseRadius g) αw (θ + toothPitchAngle g) =
      contactPos (baseRadius g) αw θ + basePitch g := by
  have hz : (g.teeth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.teeth_pos.ne'
  rw [contactPos, contactPos, toothPitchAngle, basePitch_eq_baseCircumference_div_teeth]
  field_simp
  ring

/-! ## 接触点（歯車 2 側） -/

/-- 歯車 2 側の接触パラメータ。 -/
noncomputable def contactParam₂ (αw θ₂ : ℝ) : ℝ := θ₂ - Real.pi + αw

/-- 歯車 2 側の接触点。 -/
noncomputable def contactPoint₂ (c₂ : Point2D) (r₂ αw θ₂ : ℝ) : Point2D :=
  c₂ + rotatePoint θ₂ (mirrorInvolutePoint r₂ (contactParam₂ αw θ₂))

/-- 歯車 2 側の接触点の作用線上の位置（`F₁` から測る）。 -/
noncomputable def contactPos₂ (r₂ a αw θ₂ : ℝ) : ℝ :=
  a * Real.sin αw + r₂ * (Real.pi - αw - θ₂)

/-- 歯車 2 側の法線方向は作用線方向の逆向き（同じ直線）。 -/
theorem involuteNormalDir_pi_sub (αw : ℝ) :
    involuteNormalDir (Real.pi - αw) = -lineOfActionDir αw := by
  unfold lineOfActionDir involuteNormalDir
  ext i
  fin_cases i <;>
    simp [mkPoint, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_neg]

/-- **歯車 2 側の接触点も作用線上の `contactPos₂` の位置にある。** -/
theorem contactPoint₂_eq (r₁ r₂ a αw θ₂ : ℝ) (hcos : a * Real.cos αw = r₁ + r₂) :
    contactPoint₂ (mkPoint a 0) r₂ αw θ₂ =
      lineOfActionFoot₁ r₁ αw + contactPos₂ r₂ a αw θ₂ • lineOfActionDir αw := by
  have hF₂ := lineOfActionFoot₂_eq r₁ r₂ a αw hcos
  unfold contactPoint₂ contactParam₂ contactPos₂
  rw [rotatePoint_mirrorInvolutePoint_eq,
    show -(θ₂ - Real.pi + αw) + θ₂ = Real.pi - αw by ring, involuteNormalDir_pi_sub]
  have hfoot : mkPoint a 0 + involuteNormalFoot r₂ (Real.pi - αw) =
      lineOfActionFoot₂ (mkPoint a 0) r₂ αw := rfl
  rw [show mkPoint a 0 + (involuteNormalFoot r₂ (Real.pi - αw) +
      (r₂ * (θ₂ - Real.pi + αw)) • -lineOfActionDir αw) =
      (mkPoint a 0 + involuteNormalFoot r₂ (Real.pi - αw)) -
        (r₂ * (θ₂ - Real.pi + αw)) • lineOfActionDir αw by module,
    hfoot, hF₂]
  module

theorem contactPoint₂_mem_lineOfAction (r₁ r₂ a αw θ₂ : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    contactPoint₂ (mkPoint a 0) r₂ αw θ₂ ∈ lineOfAction r₁ αw :=
  ⟨contactPos₂ r₂ a αw θ₂, contactPoint₂_eq r₁ r₂ a αw θ₂ hcos⟩

/-- **両歯車の接触点における法線はどちらも作用線に一致する（共通法線）。** -/
theorem common_normal_eq_lineOfAction (r₁ r₂ a αw θ₁ θ₂ : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    lineThrough (contactPoint r₁ αw θ₁) (lineOfActionDir αw) = lineOfAction r₁ αw ∧
      lineThrough (contactPoint₂ (mkPoint a 0) r₂ αw θ₂) (lineOfActionDir αw) =
        lineOfAction r₁ αw :=
  ⟨contactNormal_eq_lineOfAction r₁ αw θ₁,
    lineThrough_eq_of_mem (contactPoint₂_mem_lineOfAction r₁ r₂ a αw θ₂ hcos)⟩

/-! ## 接触条件から伝達比へ

両側の接触点が一致するという条件は `r₁ θ₁ + r₂ θ₂` が一定であることと同値。
そこから角速度比が基円半径の比（= 歯数比）に等しいことが **導かれる**。 -/

theorem baseRadius_pos (g : GearProfile) : 0 < baseRadius g := by
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  exact mul_pos (pitchRadius_pos g) hcos

/-- 基円半径の比は歯数比（同一モジュール・同一圧力角）。 -/
theorem baseRadius_ratio (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hα : g₁.pressureAngle = g₂.pressureAngle) :
    baseRadius g₂ / baseRadius g₁ = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  have hz₁ : (0 : ℝ) < (g₁.teeth : ℝ) := by exact_mod_cast g₁.teeth_pos
  have hm₁ := g₁.module_pos
  unfold baseRadius pitchRadius
  rw [← hα, ← hm]
  field_simp

/-- **接触条件**: 両側の接触点が一致する ⟺ `r₁ θ₁ + r₂ θ₂` が一定。 -/
theorem contact_iff (r₁ r₂ a αw θ₁ θ₂ : ℝ) :
    contactPos r₁ αw θ₁ = contactPos₂ r₂ a αw θ₂ ↔
      r₁ * θ₁ + r₂ * θ₂ = a * Real.sin αw + r₂ * (Real.pi - αw) - r₁ * αw := by
  unfold contactPos contactPos₂
  constructor <;> intro h <;> linarith

/-- **接触が保たれるなら、回転角の変化は基円半径に反比例する。** -/
theorem contact_angle_relation (r₁ r₂ a αw θ₁ θ₂ θ₁' θ₂' : ℝ)
    (h : contactPos r₁ αw θ₁ = contactPos₂ r₂ a αw θ₂)
    (h' : contactPos r₁ αw θ₁' = contactPos₂ r₂ a αw θ₂') :
    r₁ * (θ₁' - θ₁) + r₂ * (θ₂' - θ₂) = 0 := by
  rw [contact_iff] at h h'
  linarith

/-- **接触の維持から伝達比が導かれる。**

`Meshing/Transmission.lean` では角速度比を歯数比として定義し、
`Meshing/Kinematics.lean` ではすべりなし条件から導いたが、ここでは
**involute 歯面が接触し続けること** から同じ比が出る。 -/
theorem angularRatio_of_contact (g₁ g₂ : GearProfile) (a αw θ₁ θ₂ θ₁' θ₂' : ℝ)
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle)
    (h : contactPos (baseRadius g₁) αw θ₁ = contactPos₂ (baseRadius g₂) a αw θ₂)
    (h' : contactPos (baseRadius g₁) αw θ₁' = contactPos₂ (baseRadius g₂) a αw θ₂')
    (hne : θ₂' ≠ θ₂) :
    |θ₁' - θ₁| / |θ₂' - θ₂| = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  have hr₁ := baseRadius_pos g₁
  have hr₂ := baseRadius_pos g₂
  have key := contact_angle_relation _ _ a αw θ₁ θ₂ θ₁' θ₂' h h'
  have habs : baseRadius g₁ * |θ₁' - θ₁| = baseRadius g₂ * |θ₂' - θ₂| := by
    have heq : baseRadius g₁ * (θ₁' - θ₁) = -(baseRadius g₂ * (θ₂' - θ₂)) := by linarith
    have := congrArg abs heq
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos hr₁, abs_of_pos hr₂] at this
  have hd : |θ₂' - θ₂| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [← baseRadius_ratio g₁ g₂ hm hα,
    div_eq_div_iff hd hr₁.ne']
  linarith [habs]

/-- 導かれた比は `angularVelocityRatio` と一致する。 -/
theorem angularRatio_of_contact_eq (g₁ g₂ : GearProfile) (a αw θ₁ θ₂ θ₁' θ₂' : ℝ)
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle)
    (h : contactPos (baseRadius g₁) αw θ₁ = contactPos₂ (baseRadius g₂) a αw θ₂)
    (h' : contactPos (baseRadius g₁) αw θ₁' = contactPos₂ (baseRadius g₂) a αw θ₂')
    (hne : θ₂' ≠ θ₂) :
    |θ₁' - θ₁| / |θ₂' - θ₂| = angularVelocityRatio g₁ g₂ :=
  angularRatio_of_contact g₁ g₂ a αw θ₁ θ₂ θ₁' θ₂' hm hα h h' hne

/-! ## かみあい長さの導出

フランクのパラメータ域 `t ∈ [0, t_max]` が、作用線上で覆う区間に対応する。
その共通部分の長さが `Meshing/ContactRatio.lean` のかみあい長さ。 -/

/-- **`approachLength g = r_b t_max`**。

`√(r_a² - r_b²)` が、基円の接点から歯先までフランクが作用線上で覆う長さに等しい。 -/
theorem approachLength_eq_baseRadius_mul_involuteTMax (g : GearProfile)
    (hb : 0 < baseRadius g) :
    approachLength g = baseRadius g * involuteTMax g := by
  unfold approachLength involuteTMax
  rw [show baseRadius g * Real.sqrt ((addendumRadius g / baseRadius g) ^ 2 - 1) =
      Real.sqrt (baseRadius g ^ 2 * ((addendumRadius g / baseRadius g) ^ 2 - 1)) from by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]]
  congr 1
  field_simp

theorem contactPos_eq_mul (r αw θ : ℝ) : contactPos r αw θ = r * contactParam αw θ := rfl

theorem contactPos₂_eq_sub (r₂ a αw θ₂ : ℝ) :
    contactPos₂ r₂ a αw θ₂ = a * Real.sin αw - r₂ * contactParam₂ αw θ₂ := by
  unfold contactPos₂ contactParam₂; ring

/-- 歯車 1 のフランクが作用線上で覆う区間 `[0, √(r_a²-r_b²)]`。 -/
noncomputable def flankRange₁ (g : GearProfile) : Set ℝ := Set.Icc 0 (approachLength g)

/-- 歯車 2 のフランクが作用線上で覆う区間（接点 `F₂` から `F₁` 側へ）。 -/
noncomputable def flankRange₂ (g : GearProfile) (a αw : ℝ) : Set ℝ :=
  Set.Icc (a * Real.sin αw - approachLength g) (a * Real.sin αw)

/-- **パラメータが定義域内なら接触位置は `flankRange₁` に入る。** -/
theorem contactPos_mem_flankRange₁ (g : GearProfile) (αw θ : ℝ) (hb : 0 < baseRadius g)
    (h0 : 0 ≤ contactParam αw θ) (h1 : contactParam αw θ ≤ involuteTMax g) :
    contactPos (baseRadius g) αw θ ∈ flankRange₁ g := by
  rw [flankRange₁, approachLength_eq_baseRadius_mul_involuteTMax g hb, contactPos_eq_mul]
  exact ⟨by positivity, by nlinarith [hb, h1]⟩

/-- **パラメータが定義域内なら接触位置は `flankRange₂` に入る。** -/
theorem contactPos₂_mem_flankRange₂ (g : GearProfile) (a αw θ₂ : ℝ) (hb : 0 < baseRadius g)
    (h0 : 0 ≤ contactParam₂ αw θ₂) (h1 : contactParam₂ αw θ₂ ≤ involuteTMax g) :
    contactPos₂ (baseRadius g) a αw θ₂ ∈ flankRange₂ g a αw := by
  rw [flankRange₂, approachLength_eq_baseRadius_mul_involuteTMax g hb, contactPos₂_eq_sub]
  exact ⟨by nlinarith [hb, h1], by nlinarith [hb, h0]⟩

/-- 接触区間は両フランクが覆う区間の共通部分。 -/
theorem flankRange_inter (g₁ g₂ : GearProfile) (a αw : ℝ) :
    flankRange₁ g₁ ∩ flankRange₂ g₂ a αw =
      Set.Icc (max 0 (a * Real.sin αw - approachLength g₂))
        (min (approachLength g₁) (a * Real.sin αw)) := by
  unfold flankRange₁ flankRange₂
  rw [Set.Icc_inter_Icc]

/-- **かみあい長さは接触区間の長さに等しい。**

`ContactRatio.lean` の `lengthOfAction` が、両フランクが作用線上で同時に
かみ合っている区間の長さであることの確認。前提は接触が両基円の接点の間で
始まり終わること（歯先干渉がないこと）。 -/
theorem lengthOfAction_eq_contactInterval_length (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h₁ : approachLength g₁ ≤ a * Real.sin αw)
    (h₂ : approachLength g₂ ≤ a * Real.sin αw) :
    min (approachLength g₁) (a * Real.sin αw) -
        max 0 (a * Real.sin αw - approachLength g₂) =
      lengthOfAction g₁ g₂ a αw := by
  rw [min_eq_left h₁, max_eq_right (by linarith : (0:ℝ) ≤ a * Real.sin αw - approachLength g₂)]
  unfold lengthOfAction
  ring

end GearMesh2D
