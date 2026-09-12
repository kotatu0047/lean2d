import GearMesh2D.Meshing.Transmission
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 剛体回転の運動学

`Meshing/Transmission.lean` では角速度比 `|ω₁|/|ω₂|` を歯数比として
**定義**していた。ここでは SE(2) の回転運動からピッチ点の周速度を微分で
求め、すべりなし条件（rolling contact）から同じ比が **導出** されることを示す。

* `orbit` — 角速度 `ω` で回る材料点の軌跡（`RigidTransform.rotation` の適用）
* `orbitVelocity` — その速度ベクトル（各成分が軌跡の時間微分）
* `norm_orbitVelocity` — 周速度の大きさは `|ω| r`
* `rollingContact` — ピッチ点での接線速度が逆向き・同大きさ
* `angularVelocityRatio_of_rollingContact` — すべりなし ⇒ `|ω₁|/|ω₂| = z₂/z₁`
-/

namespace GearMesh2D

open GearProfile

/-! ## 回転する材料点の軌跡と速度 -/

/-- 角速度 `ω` で原点周りに回る剛体の、時刻 `t` における姿勢。 -/
noncomputable def spin (ω t : ℝ) : RigidTransform :=
  RigidTransform.rotation (ω * t)

/-- 半径 `r`、初期極角 `φ` の材料点が角速度 `ω` で回るときの軌跡。 -/
noncomputable def orbit (r ω φ t : ℝ) : Point2D :=
  circularArcPoint r (ω * t + φ)

/-- 軌跡は SE(2) の回転を初期位置に適用したものに等しい。 -/
theorem orbit_eq_spin_apply (r ω φ t : ℝ) :
    orbit r ω φ t = (spin ω t).apply (circularArcPoint r φ) := by
  unfold orbit spin circularArcPoint RigidTransform.rotation RigidTransform.apply
    RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_add, Real.sin_add] <;> ring

theorem orbit_zero (r ω φ : ℝ) : orbit r ω φ 0 = circularArcPoint r φ := by
  simp [orbit]

/-- 軌跡の速度ベクトル `(-ω r sin(ωt+φ), ω r cos(ωt+φ))`。 -/
noncomputable def orbitVelocity (r ω φ t : ℝ) : Point2D :=
  mkPoint (-(ω * r) * Real.sin (ω * t + φ)) (ω * r * Real.cos (ω * t + φ))

theorem hasDerivAt_orbit_fst (r ω φ t : ℝ) :
    HasDerivAt (fun s => orbit r ω φ s 0) (orbitVelocity r ω φ t 0) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * s + φ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
  have hcos := (hlin.cos).const_mul r
  have hfun : (fun s : ℝ => orbit r ω φ s 0) = fun s : ℝ => r * Real.cos (ω * s + φ) := by
    funext s; simp [orbit, circularArcPoint, mkPoint]
  have hval : orbitVelocity r ω φ t 0 = r * (-Real.sin (ω * t + φ) * ω) := by
    simp [orbitVelocity, mkPoint]; ring
  rw [hfun, hval]
  exact hcos

theorem hasDerivAt_orbit_snd (r ω φ t : ℝ) :
    HasDerivAt (fun s => orbit r ω φ s 1) (orbitVelocity r ω φ t 1) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * s + φ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
  have hsin := (hlin.sin).const_mul r
  have hfun : (fun s : ℝ => orbit r ω φ s 1) = fun s : ℝ => r * Real.sin (ω * s + φ) := by
    funext s; simp [orbit, circularArcPoint, mkPoint]
  have hval : orbitVelocity r ω φ t 1 = r * (Real.cos (ω * t + φ) * ω) := by
    simp [orbitVelocity, mkPoint]; ring
  rw [hfun, hval]
  exact hsin

/-- 周速度の大きさは `|ω| r`（剛体回転の基本式）。 -/
theorem norm_orbitVelocity (r ω φ t : ℝ) (hr : 0 ≤ r) :
    ‖orbitVelocity r ω φ t‖ = |ω| * r := by
  unfold orbitVelocity
  rw [norm_mkPoint]
  have htrig : Real.cos (ω * t + φ) ^ 2 + Real.sin (ω * t + φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have habs : (|ω| * r) ^ 2 = ω ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
  have hsq : (-(ω * r) * Real.sin (ω * t + φ)) ^ 2 + (ω * r * Real.cos (ω * t + φ)) ^ 2
      = (|ω| * r) ^ 2 := by
    rw [habs]
    nlinarith [htrig]
  rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg ω) hr)]

/-! ## すべりなし条件（rolling contact） -/

/-- ピッチ点でのすべりなし条件。

外歯車ペアではピッチ点で接線速度が逆向き・同大きさになる。 -/
def rollingContact (g₁ g₂ : GearProfile) (ω₁ ω₂ : ℝ) : Prop :=
  ω₁ * pitchRadius g₁ + ω₂ * pitchRadius g₂ = 0

theorem pitchRadius_pos (g : GearProfile) : 0 < pitchRadius g :=
  lt_of_le_of_ne (pitchRadius_nonneg g) (Ne.symm (pitchRadius_ne_zero g))

/-- すべりなしなら、両歯車のピッチ点の周速度の大きさが等しい。 -/
theorem norm_orbitVelocity_eq_of_rollingContact (g₁ g₂ : GearProfile) (ω₁ ω₂ φ₁ φ₂ t : ℝ)
    (h : rollingContact g₁ g₂ ω₁ ω₂) :
    ‖orbitVelocity (pitchRadius g₁) ω₁ φ₁ t‖ = ‖orbitVelocity (pitchRadius g₂) ω₂ φ₂ t‖ := by
  rw [norm_orbitVelocity _ _ _ _ (pitchRadius_nonneg g₁),
    norm_orbitVelocity _ _ _ _ (pitchRadius_nonneg g₂)]
  have h' : ω₁ * pitchRadius g₁ = -(ω₂ * pitchRadius g₂) := by
    unfold rollingContact at h; linarith
  have := congrArg abs h'
  rwa [abs_neg, abs_mul, abs_mul, abs_of_pos (pitchRadius_pos g₁),
    abs_of_pos (pitchRadius_pos g₂)] at this

/-- すべりなしの外歯車ペアは互いに逆向きに回る。 -/
theorem rollingContact_opposite_sign (g₁ g₂ : GearProfile) (ω₁ ω₂ : ℝ)
    (h : rollingContact g₁ g₂ ω₁ ω₂) (hω₁ : ω₁ ≠ 0) :
    ω₁ * ω₂ < 0 := by
  have hr₁ := pitchRadius_pos g₁
  have hr₂ := pitchRadius_pos g₂
  have h' : ω₂ * pitchRadius g₂ = -(ω₁ * pitchRadius g₁) := by
    unfold rollingContact at h; linarith
  have hsq : 0 < ω₁ ^ 2 := by positivity
  have key : ω₁ * ω₂ * pitchRadius g₂ = -(ω₁ ^ 2 * pitchRadius g₁) := by
    linear_combination ω₁ * h'
  nlinarith [key, mul_pos hsq hr₁, hr₂]

/-! ## 角速度比の導出 -/

/-- **すべりなし条件から角速度比が導かれる**（歯数比として定義するのではなく導出）。 -/
theorem angularVelocityRatio_of_rollingContact (g₁ g₂ : GearProfile) (ω₁ ω₂ : ℝ)
    (hm : g₁.module = g₂.module) (h : rollingContact g₁ g₂ ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = angularVelocityRatio g₁ g₂ := by
  have hr₁ := pitchRadius_pos g₁
  have hr₂ := pitchRadius_pos g₂
  have hspeed : |ω₁| * pitchRadius g₁ = |ω₂| * pitchRadius g₂ := by
    have h' : ω₁ * pitchRadius g₁ = -(ω₂ * pitchRadius g₂) := by
      unfold rollingContact at h; linarith
    have := congrArg abs h'
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos hr₁, abs_of_pos hr₂] at this
  rw [angularVelocityRatio_eq_pitch_radius_ratio g₁ g₂ hm,
    div_eq_div_iff (abs_pos.mpr hω₂).ne' hr₁.ne']
  linarith [hspeed]

/-- 運動学から得られる伝達比は設計上の歯数比に一致する。 -/
theorem transmission_ratio_from_kinematics (g₁ g₂ : GearProfile) (ω₁ ω₂ : ℝ)
    (hm : g₁.module = g₂.module) (h : rollingContact g₁ g₂ ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  rw [angularVelocityRatio_of_rollingContact g₁ g₂ ω₁ ω₂ hm h hω₂]
  rfl

/-- ピッチ点接触する標準設計ペアには、すべりなし条件を満たす角速度の組が存在する。 -/
theorem exists_rollingContact (g₁ g₂ : GearProfile) (ω₁ : ℝ) :
    ∃ ω₂, rollingContact g₁ g₂ ω₁ ω₂ := by
  refine ⟨-(ω₁ * pitchRadius g₁) / pitchRadius g₂, ?_⟩
  unfold rollingContact
  field_simp [(pitchRadius_pos g₂).ne']
  ring

/-! ## 運動学を含む伝達条件

`correctTransmission` は角速度比を歯数比として定義するだけだったが、
`kinematicTransmission` はさらに「すべりなしで回る任意の角速度の組が
実際に歯数比の関係を満たす」ことを要求する。 -/

/-- 運動学まで含めた伝達条件。 -/
def kinematicTransmission (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  correctTransmission g₁ g₂ a ∧
    ∀ ω₁ ω₂ : ℝ, rollingContact g₁ g₂ ω₁ ω₂ → ω₂ ≠ 0 →
      |ω₁| / |ω₂| = (g₂.teeth : ℝ) / (g₁.teeth : ℝ)

theorem kinematicTransmission.correctTransmission {g₁ g₂ : GearProfile} {a : ℝ}
    (h : kinematicTransmission g₁ g₂ a) : correctTransmission g₁ g₂ a := h.1

/-- ノミナル標準歯車ペアは運動学的伝達条件を満たす。 -/
theorem kinematicTransmission_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    kinematicTransmission g₁ g₂ (standardCenterDistance g₁ g₂) :=
  ⟨correctTransmission_standard g₁ g₂ h h₁ h₂ h₃ h₄,
    fun _ _ hroll hω₂ => transmission_ratio_from_kinematics g₁ g₂ _ _ h.module_eq hroll hω₂⟩

/-! ## 具体例 -/

namespace Example

/-- 具体例: 20×40 ペアがすべりなしで回るとき、角速度比は運動学から `2 : 1`。 -/
theorem angularVelocityRatio_gear20_gear40_kinematic (ω₁ ω₂ : ℝ)
    (h : rollingContact gear20 gear40 ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = 2 := by
  rw [transmission_ratio_from_kinematics gear20 gear40 ω₁ ω₂ rfl h hω₂]
  norm_num [gear20, gear40]

/-- 具体例: 20 歯同士なら角速度比は `1 : 1`。 -/
theorem angularVelocityRatio_gear20_kinematic (ω₁ ω₂ : ℝ)
    (h : rollingContact gear20 gear20 ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = 1 := by
  rw [transmission_ratio_from_kinematics gear20 gear20 ω₁ ω₂ rfl h hω₂]
  norm_num [gear20]

/-- 具体例: 外歯車ペアは互いに逆向きに回る。 -/
theorem opposite_rotation_gear20_gear40 (ω₁ ω₂ : ℝ)
    (h : rollingContact gear20 gear40 ω₁ ω₂) (hω₁ : ω₁ ≠ 0) :
    ω₁ * ω₂ < 0 :=
  rollingContact_opposite_sign gear20 gear40 ω₁ ω₂ h hω₁

/-- 具体例: 20×40 ペアは運動学的伝達条件を満たす。 -/
theorem kinematicTransmission_gear20_gear40 :
    kinematicTransmission gear20 gear40 (standardCenterDistance gear20 gear40) :=
  kinematicTransmission_standard gear20 gear40 standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

end Example

end GearMesh2D
