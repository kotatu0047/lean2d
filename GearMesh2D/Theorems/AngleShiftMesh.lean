import GearMesh2D.Geometry.InvoluteFunction
import GearMesh2D.Meshing.Region
import GearMesh2D.Meshing.Kinematics
import GearMesh2D.Geometry.InvoluteNormal

/-!
# 角度転位歯車（`x₁ + x₂ ≠ 0`）

`Theorems/ProfileShiftMesh.lean` は転位量の和が 0 の場合（標準歯・高さ転位）に
限っていた。ここでは和が 0 でない一般の転位歯車を扱う。

## モデル

`Geometry/InvoluteFunction.lean` の作用圧力角 `α_w` と作用中心距離
`a_w = a₀ cos α / cos α_w` を使う。中心距離が `a₀` から `a_w` に広がるので、
頂隙を保つには歯先を詰める必要がある。歯車設計の標準どおり

* 中心距離増加係数 `y = (a_w - a₀) / m`
* 歯末のたけ減少係数 `Δy = (x₁ + x₂) - y`

とし、歯頂円半径を `r_a = r_p + m (1 + x - Δy)` にする。

## 主な結果

* `radialGap_shifted` — **頂隙は転位量によらず `0.25 m`**
* `noCoreOverlap_shifted` — 作用中心距離での領域レベル非干渉
* `workingPitchRadius_add` — 作用ピッチ円は作用中心距離で外接する
* `angularVelocityRatio_of_rollingContactWorking` — 伝達比は歯数比のまま

噛み合い述語 `NoRadialInterference` は標準中心距離 `a₀` に固定されているため、角度転位では
使わず、領域レベルの非干渉（`noCoreOverlap`）で噛み合いを述べる。
-/

namespace GearMesh2D

open GearProfile Real Set

/-! ## 中心距離増加係数と歯末のたけ減少係数 -/

/-- 中心距離増加係数 `y = (a_w - a₀) / m`。 -/
noncomputable def centerDistanceIncrement (g₁ g₂ : GearProfile) (αw : ℝ) : ℝ :=
  (workingCenterDistance g₁ g₂ αw - standardCenterDistance g₁ g₂) / g₁.module

/-- 歯末のたけ減少係数 `Δy = (x₁ + x₂) - y`。 -/
noncomputable def addendumShorteningFactor (g₁ g₂ : GearProfile) (αw : ℝ) : ℝ :=
  (g₁.profileShift + g₂.profileShift) - centerDistanceIncrement g₁ g₂ αw

theorem module_mul_centerDistanceIncrement (g₁ g₂ : GearProfile) (αw : ℝ) :
    g₁.module * centerDistanceIncrement g₁ g₂ αw =
      workingCenterDistance g₁ g₂ αw - standardCenterDistance g₁ g₂ := by
  have hm0 : g₁.module ≠ 0 := g₁.module_pos.ne'
  unfold centerDistanceIncrement
  field_simp

/-- 転位量の和が 0 なら歯末のたけ減少は不要（`Δy = 0`）。

`ProfileShiftMesh.lean` が `Δy = 0` を前提にしていることの正当化。 -/
theorem addendumShorteningFactor_eq_zero (g₁ g₂ : GearProfile) {αw : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw)
    (hx : g₁.profileShift + g₂.profileShift = 0) :
    addendumShorteningFactor g₁ g₂ αw = 0 := by
  unfold addendumShorteningFactor centerDistanceIncrement
  rw [hx, workingCenterDistance_eq_standard g₁ g₂ h hx]
  simp

/-! ## 整合した転位ペア -/

/-- 角度転位ペアの整合条件。

作用圧力角が転位量から決まり、両歯車が同じ歯末のたけ減少 `Δy` を持つ。 -/
structure ShiftedPair (g₁ g₂ : GearProfile) (αw : ℝ) : Prop where
  /-- 同一モジュール。 -/
  module_eq : g₁.module = g₂.module
  /-- 同一圧力角。 -/
  pressureAngle_eq : g₁.pressureAngle = g₂.pressureAngle
  /-- `α_w` は転位量から決まる作用圧力角。 -/
  working : IsWorkingPressureAngle g₁ g₂ αw
  /-- 歯車 1 の歯先は `m Δy` だけ詰めてある。 -/
  shortening₁ : g₁.addendumShortening = addendumShorteningFactor g₁ g₂ αw
  /-- 歯車 2 の歯先も同じだけ詰めてある。 -/
  shortening₂ : g₂.addendumShortening = addendumShorteningFactor g₁ g₂ αw

theorem pitchRadius_add (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module) :
    pitchRadius g₁ + pitchRadius g₂ = standardCenterDistance g₁ g₂ := by
  unfold pitchRadius standardCenterDistance
  rw [← hm]
  ring

/-! ## 頂隙 -/

/-- **角度転位ペアでも頂隙は `0.25 m`。**

歯末のたけ減少 `Δy` が中心距離の増加をちょうど打ち消すので、転位量に
よらず標準の頂隙が保たれる。 -/
theorem radialGap_shifted (g₁ g₂ : GearProfile) (αw : ℝ) (h : ShiftedPair g₁ g₂ αw)
    (h₁ : g₁.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    radialGap g₁ g₂ (workingCenterDistance g₁ g₂ αw) = 0.25 * g₁.module := by
  have hp := pitchRadius_add g₁ g₂ h.module_eq
  have hΔ := module_mul_centerDistanceIncrement g₁ g₂ αw
  unfold radialGap addendumRadius dedendumRadius
  rw [h₁, h₄, h.shortening₁, ← h.module_eq]
  unfold addendumShorteningFactor
  linarith [hp, hΔ]

/-- 逆向きの頂隙も `0.25 m`。 -/
theorem radialGap_shifted' (g₁ g₂ : GearProfile) (αw : ℝ) (h : ShiftedPair g₁ g₂ αw)
    (h₂ : g₁.dedendumOffset = 0) (h₃ : g₂.addendumOffset = 0) :
    radialGap g₂ g₁ (workingCenterDistance g₁ g₂ αw) = 0.25 * g₁.module := by
  have hp := pitchRadius_add g₁ g₂ h.module_eq
  have hΔ := module_mul_centerDistanceIncrement g₁ g₂ αw
  unfold radialGap addendumRadius dedendumRadius
  rw [h₂, h₃, h.shortening₂, ← h.module_eq]
  unfold addendumShorteningFactor
  linarith [hp, hΔ]

/-! ## 領域レベルの非干渉 -/

/-- **角度転位ペアは作用中心距離で領域レベルに非干渉。** -/
theorem noCoreOverlap_shifted (g₁ g₂ : GearProfile) (αw : ℝ) (c₁ c₂ : Point2D)
    (h : ShiftedPair g₁ g₂ αw)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0)
    (hdist : dist c₁ c₂ = workingCenterDistance g₁ g₂ αw) :
    noCoreOverlap g₁ g₂ c₁ c₂ := by
  have hgap₁ := radialGap_shifted g₁ g₂ αw h h₁ h₄
  have hgap₂ := radialGap_shifted' g₁ g₂ αw h h₂ h₃
  unfold radialGap at hgap₁ hgap₂
  refine noCoreOverlap_of_radial_gap g₁ g₂ c₁ c₂ ?_ ?_ <;> rw [hdist] <;>
    linarith [g₁.module_pos]

/-- **角度転位ペアでも、一方の全歯外郭は他方の芯に届かない。** -/
theorem fullGearOutline_disjoint_rootCore_shifted (g₁ g₂ : GearProfile) (αw : ℝ)
    (c₂ : Point2D) (hc : ClosedToothHypotheses g₁) (hd₁ : 0 ≤ dedendumRadius g₁)
    (h : ShiftedPair g₁ g₂ αw)
    (h₁ : g₁.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0)
    (hdist : dist (RigidTransform.origin : Point2D) c₂ = workingCenterDistance g₁ g₂ αw) :
    Disjoint (fullGearOutlineCurve g₁).image (rootCore g₂ c₂) := by
  have hsub := fullGearOutline_image_subset_tipEnvelope g₁ hc hd₁
  have hgap := radialGap_shifted g₁ g₂ αw h h₁ h₄
  unfold radialGap at hgap
  refine Set.disjoint_of_subset_left hsub (disjoint_closedBall_of_add_lt_dist ?_)
  rw [hdist]
  linarith [g₁.module_pos]

/-- **角度転位ペアは作用中心距離で噛み合う**（中心距離を固定しない `NoRadialInterference`）。

`NoRadialInterference` は標準中心距離に固定されているため使えないが、頂隙が両方向とも
`0.25 m > 0` なので `NoRadialInterference` は成り立つ。 -/
theorem noRadialInterference_shifted (g₁ g₂ : GearProfile) (αw : ℝ) (h : ShiftedPair g₁ g₂ αw)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    NoRadialInterference g₁ g₂ (workingCenterDistance g₁ g₂ αw) := by
  have hgap₁ := radialGap_shifted g₁ g₂ αw h h₁ h₄
  have hgap₂ := radialGap_shifted' g₁ g₂ αw h h₂ h₃
  exact ⟨by rw [hgap₁]; linarith [g₁.module_pos], by rw [hgap₂]; linarith [g₁.module_pos]⟩

/-! ## なぜ `noTipInterference` では足りないか -/

/-- **作用中心距離では `noTipInterference` は `y ≤ 1/2` と同値になる。**

`noTipInterference` は歯頂-歯根の隙間の **和** に関する条件で、その閾値は
`a + a₀` である。中心距離が `a₀` のときは各方向の条件の和（`2a`）と一致するが、
`a_w > a₀` では閾値のほうが小さくなるため、両方向とも頂隙 `0.25 m` を
確保している正常なペアでも `y > 1/2` なら成り立たなくなる。

角度転位で `NoRadialInterference`（各方向を個別に要求）を使うのはこのため。 -/
theorem noTipInterference_working_iff (g₁ g₂ : GearProfile) (αw : ℝ)
    (h : ShiftedPair g₁ g₂ αw)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    noTipInterference g₁ g₂ (workingCenterDistance g₁ g₂ αw) ↔
      centerDistanceIncrement g₁ g₂ αw ≤ 1 / 2 := by
  have hm0 : (0 : ℝ) < g₁.module := g₁.module_pos
  have hp := pitchRadius_add g₁ g₂ h.module_eq
  have hy := module_mul_centerDistanceIncrement g₁ g₂ αw
  unfold noTipInterference standardDedendumDepth addendumRadius
  rw [h₁, h₂, h₃, h₄, h.shortening₁, h.shortening₂, ← h.module_eq]
  unfold addendumShorteningFactor
  constructor <;> intro hcond <;> nlinarith [hp, hy, hm0, hcond]

/-! ## 作用ピッチ円と伝達比 -/

/-- 作用ピッチ円半径 `r_w = r_p cos α / cos α_w`。 -/
noncomputable def workingPitchRadius (g : GearProfile) (αw : ℝ) : ℝ :=
  pitchRadius g * Real.cos g.pressureAngle / Real.cos αw

/-- **作用ピッチ円は作用中心距離で外接する**（`r_w1 + r_w2 = a_w`）。 -/
theorem workingPitchRadius_add (g₁ g₂ : GearProfile) (αw : ℝ)
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle) :
    workingPitchRadius g₁ αw + workingPitchRadius g₂ αw = workingCenterDistance g₁ g₂ αw := by
  unfold workingPitchRadius workingCenterDistance
  rw [← hα, ← pitchRadius_add g₁ g₂ hm]
  ring

theorem workingPitchRadius_pos (g : GearProfile) {αw : ℝ} (hαw : αw ∈ Ico 0 (π / 2)) :
    0 < workingPitchRadius g αw := by
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hcosw : 0 < Real.cos αw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαw.1, Real.pi_pos], hαw.2⟩
  unfold workingPitchRadius
  exact div_pos (mul_pos (pitchRadius_pos g) hcos) hcosw

/-- 作用ピッチ円半径の比は歯数比（転位しても伝達比は変わらない）。 -/
theorem workingPitchRadius_ratio (g₁ g₂ : GearProfile) {αw : ℝ}
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle)
    (hαw : αw ∈ Ico 0 (π / 2)) :
    workingPitchRadius g₂ αw / workingPitchRadius g₁ αw = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  have hcosw : 0 < Real.cos αw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαw.1, Real.pi_pos], hαw.2⟩
  have hz₁ : (0 : ℝ) < (g₁.teeth : ℝ) := by exact_mod_cast g₁.teeth_pos
  have hz₂ : (0 : ℝ) < (g₂.teeth : ℝ) := by exact_mod_cast g₂.teeth_pos
  have hm0 : g₁.module ≠ 0 := g₁.module_pos.ne'
  unfold workingPitchRadius pitchRadius
  rw [← hα, ← hm]
  field_simp

/-- **伝達比は基円半径の比だけで決まる。**

`Geometry/InvoluteNormal.lean` が示すとおり、involute の法線は常に基円に接する。
基円半径は中心距離に依存しないので、作用中心距離が `a₀` から `a_w` に変わっても
（＝中心距離に誤差があっても）伝達比は変わらない。involute 歯形が使われる最大の
理由。 -/
theorem workingPitchRadius_ratio_eq_baseRadius_ratio (g₁ g₂ : GearProfile) {αw : ℝ}
    (hα : g₁.pressureAngle = g₂.pressureAngle) (hαw : αw ∈ Ico 0 (π / 2)) :
    workingPitchRadius g₂ αw / workingPitchRadius g₁ αw = baseRadius g₂ / baseRadius g₁ := by
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  have hcosw : 0 < Real.cos αw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαw.1, Real.pi_pos], hαw.2⟩
  have hp₁ := pitchRadius_pos g₁
  unfold workingPitchRadius baseRadius
  rw [← hα]
  field_simp

/-- 作用ピッチ点でのすべりなし条件。 -/
def rollingContactWorking (g₁ g₂ : GearProfile) (αw ω₁ ω₂ : ℝ) : Prop :=
  ω₁ * workingPitchRadius g₁ αw + ω₂ * workingPitchRadius g₂ αw = 0

/-- **角度転位ペアでも、すべりなし条件から角速度比 `z₂ / z₁` が導かれる。** -/
theorem angularVelocityRatio_of_rollingContactWorking (g₁ g₂ : GearProfile) {αw ω₁ ω₂ : ℝ}
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle)
    (hαw : αw ∈ Ico 0 (π / 2))
    (h : rollingContactWorking g₁ g₂ αw ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  have hr₁ := workingPitchRadius_pos g₁ hαw
  have hr₂ := workingPitchRadius_pos g₂ hαw
  have hspeed : |ω₁| * workingPitchRadius g₁ αw = |ω₂| * workingPitchRadius g₂ αw := by
    have h' : ω₁ * workingPitchRadius g₁ αw = -(ω₂ * workingPitchRadius g₂ αw) := by
      unfold rollingContactWorking at h; linarith
    have := congrArg abs h'
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos hr₁, abs_of_pos hr₂] at this
  rw [← workingPitchRadius_ratio g₁ g₂ hm hα hαw,
    div_eq_div_iff (abs_pos.mpr hω₂).ne' hr₁.ne']
  linarith [hspeed]

/-- 角度転位ペアも外歯車どうしなので互いに逆向きに回る。 -/
theorem rollingContactWorking_opposite_sign (g₁ g₂ : GearProfile) {αw ω₁ ω₂ : ℝ}
    (hαw : αw ∈ Ico 0 (π / 2))
    (h : rollingContactWorking g₁ g₂ αw ω₁ ω₂) (hω₁ : ω₁ ≠ 0) :
    ω₁ * ω₂ < 0 := by
  have hr₁ := workingPitchRadius_pos g₁ hαw
  have hr₂ := workingPitchRadius_pos g₂ hαw
  have h' : ω₂ * workingPitchRadius g₂ αw = -(ω₁ * workingPitchRadius g₁ αw) := by
    unfold rollingContactWorking at h; linarith
  have hsq : 0 < ω₁ ^ 2 := by positivity
  have key : ω₁ * ω₂ * workingPitchRadius g₂ αw =
      -(ω₁ ^ 2 * workingPitchRadius g₁ αw) := by linear_combination ω₁ * h'
  nlinarith [key, mul_pos hsq hr₁, hr₂]

/-! ## 整合した転位ペアの構成 -/

@[simp] theorem addendumShorteningFactor_withAddendumShortening (g₁ g₂ : GearProfile)
    (Δ₁ Δ₂ αw : ℝ) (k₁ k₂) (v₁) (v₂) :
    addendumShorteningFactor (g₁.withAddendumShortening Δ₁ k₁ v₁)
        (g₂.withAddendumShortening Δ₂ k₂ v₂) αw =
      addendumShorteningFactor g₁ g₂ αw := by
  unfold addendumShorteningFactor centerDistanceIncrement workingCenterDistance
    standardCenterDistance
  simp

@[simp] theorem isWorkingPressureAngle_withAddendumShortening (g₁ g₂ : GearProfile)
    (Δ₁ Δ₂ αw : ℝ) (k₁ k₂) (v₁) (v₂) :
    IsWorkingPressureAngle (g₁.withAddendumShortening Δ₁ k₁ v₁)
        (g₂.withAddendumShortening Δ₂ k₂ v₂) αw ↔
      IsWorkingPressureAngle g₁ g₂ αw := by
  unfold IsWorkingPressureAngle
  simp

/-- **任意の歯車ペアと作用圧力角から、整合した角度転位ペアを構成する。**

標準の歯末のたけ減少 `Δy` を両歯車に施せば `ShiftedPair` になる。 -/
theorem shiftedPair_withAddendumShortening (g₁ g₂ : GearProfile) {αw : ℝ}
    (hm : g₁.module = g₂.module) (hα : g₁.pressureAngle = g₂.pressureAngle)
    (hw : IsWorkingPressureAngle g₁ g₂ αw)
    (k₁ : g₁.dedendumOffset - g₁.addendumOffset <
      g₁.module * (2.25 - addendumShorteningFactor g₁ g₂ αw))
    (k₂ : g₂.dedendumOffset - g₂.addendumOffset <
      g₂.module * (2.25 - addendumShorteningFactor g₁ g₂ αw)) (v₁) (v₂) :
    ShiftedPair (g₁.withAddendumShortening (addendumShorteningFactor g₁ g₂ αw) k₁ v₁)
      (g₂.withAddendumShortening (addendumShorteningFactor g₁ g₂ αw) k₂ v₂) αw where
  module_eq := by simpa using hm
  pressureAngle_eq := by simpa using hα
  working := by simpa using hw
  shortening₁ := by simp
  shortening₂ := by simp

/-! ## 転位量の和が 0 の場合との整合 -/

/-- 転位量の和が 0 なら作用ピッチ円は通常のピッチ円に一致する。 -/
theorem workingPitchRadius_eq_pitchRadius (g₁ g₂ : GearProfile) {αw : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw)
    (hx : g₁.profileShift + g₂.profileShift = 0) :
    workingPitchRadius g₁ αw = pitchRadius g₁ := by
  have hαw : αw = g₁.pressureAngle := workingPressureAngle_eq_pressureAngle g₁ g₂ h hx
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  unfold workingPitchRadius
  rw [hαw]
  field_simp

/-! ## 具体例: `m = 2`, `α = 20°`、`x₁ = x₂ = 0.3` の角度転位ペア

転位量の和が `0.6 ≠ 0` なので中心距離が広がる。作用圧力角 `α_w` は
involute 関数の逆解なので閉じた式では書けないが、存在は中間値の定理で示せる。 -/

namespace Example

open GearProfile

/-- `tan(π/9) ≤ 16π/135`（`sin x < x` と `cos(π/9) ≥ 15/16` から）。 -/
theorem tan_pressureAngle20_le : Real.tan pressureAngle20 ≤ 16 * π / 135 := by
  have hc : (15 : ℝ) / 16 ≤ Real.cos pressureAngle20 :=
    cos_pressureAngle20_ge_fifteen_sixteenths
  have hcpos : 0 < Real.cos pressureAngle20 := by linarith
  have hs : Real.sin pressureAngle20 < pressureAngle20 := Real.sin_lt pressureAngle20_pos
  have hpi := Real.pi_pos
  have hkey : (0 : ℝ) ≤ 16 * π / 135 * (Real.cos pressureAngle20 - 15 / 16) :=
    mul_nonneg (by positivity) (by linarith)
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]
  have hval : 16 * π / 135 * (15 / 16) = pressureAngle20 := by
    unfold pressureAngle20; ring
  nlinarith [hkey, hs, hval]

/-- `inv(π/9) ≤ π/135`。 -/
theorem involuteFunction_pressureAngle20_le :
    involuteFunction pressureAngle20 ≤ π / 135 := by
  have h := tan_pressureAngle20_le
  unfold involuteFunction pressureAngle20 at *
  linarith

/-- `inv(π/6) ≥ 1/20`（`√3 < 1.733` と `π < 3.1416` から）。 -/
theorem involuteFunction_pi_div_six_ge : (1 : ℝ) / 20 ≤ involuteFunction (π / 6) := by
  have h3 : Real.sqrt 3 < 1.733 := by
    rw [show (1.733 : ℝ) = Real.sqrt (1.733 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (1 : ℝ) / 1.733 ≤ 1 / Real.sqrt 3 :=
    one_div_le_one_div_of_le h3pos h3.le
  have hpi : π < 3.1416 := Real.pi_lt_d4
  unfold involuteFunction
  rw [Real.tan_pi_div_six]
  norm_num at hinv ⊢
  linarith

/-- `x = 0.3` を与えた 20 歯（歯末のたけ減少はこれから決める）。 -/
noncomputable def gear20_x03 : GearProfile := gear20.withProfileShift 0.3 (by norm_num [gear20])

/-- `x = 0.3` を与えた 40 歯。転位量の和は `0.6`。 -/
noncomputable def gear40_x03 : GearProfile := gear40.withProfileShift 0.3 (by norm_num [gear40])

theorem profileShift_sum_x03 : gear20_x03.profileShift + gear40_x03.profileShift = 0.6 := by
  norm_num [gear20_x03, gear40_x03, gear20, gear40]

/-- **具体例: 20×40 に `x = 0.3` ずつ与えたペアの作用圧力角が `[0, π/6]` に存在する。**

目標値は `inv(π/9) + 0.02 tan(π/9) ≤ 1.32 π/135 ≈ 0.031` で、
`inv(π/6) ≥ 0.05` より小さいので中間値の定理が使える。 -/
theorem exists_workingPressureAngle_x03 :
    ∃ αw, IsWorkingPressureAngle gear20_x03 gear40_x03 αw ∧ αw ∈ Set.Icc 0 (π / 6) := by
  have hpi := Real.pi_pos
  have hpi4 : π < 3.1416 := Real.pi_lt_d4
  refine exists_workingPressureAngle gear20_x03 gear40_x03 (by positivity)
    (by linarith) (by norm_num [gear20_x03, gear40_x03, gear20, gear40]) ?_
  have hα : gear20_x03.pressureAngle = pressureAngle20 := rfl
  have hz : (gear20_x03.teeth : ℝ) + (gear40_x03.teeth : ℝ) = 60 := by
    norm_num [gear20_x03, gear40_x03, gear20, gear40]
  have hx : gear20_x03.profileShift + gear40_x03.profileShift = 0.6 := profileShift_sum_x03
  rw [hα, hz, hx]
  have htan := tan_pressureAngle20_le
  have hinv := involuteFunction_pressureAngle20_le
  have hsix := involuteFunction_pi_div_six_ge
  have htan0 : 0 ≤ Real.tan pressureAngle20 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two pressureAngle20_pos pressureAngle20_lt).le
  -- `inv(π/9) + 0.02 tan(π/9) ≤ π/135 + 0.32 π/135 = 1.32 π/135 < 1/20 ≤ inv(π/6)`
  nlinarith [hinv, htan, hsix, htan0, hpi4]

/-- 具体例: 角度転位ペアの頂隙も `0.25 m = 0.5` mm。 -/
theorem radialGap_x03 {αw : ℝ}
    (hw : IsWorkingPressureAngle gear20_x03 gear40_x03 αw)
    (k₁ : gear20_x03.dedendumOffset - gear20_x03.addendumOffset <
      gear20_x03.module * (2.25 - addendumShorteningFactor gear20_x03 gear40_x03 αw))
    (k₂ : gear40_x03.dedendumOffset - gear40_x03.addendumOffset <
      gear40_x03.module * (2.25 - addendumShorteningFactor gear20_x03 gear40_x03 αw))
    (v₁) (v₂) :
    radialGap (gear20_x03.withAddendumShortening _ k₁ v₁)
        (gear40_x03.withAddendumShortening _ k₂ v₂)
        (workingCenterDistance (gear20_x03.withAddendumShortening _ k₁ v₁)
          (gear40_x03.withAddendumShortening _ k₂ v₂) αw) = 0.5 := by
  have hpair := shiftedPair_withAddendumShortening gear20_x03 gear40_x03
    (rfl : gear20_x03.module = gear40_x03.module) (rfl : _ = gear40_x03.pressureAngle)
    hw k₁ k₂ v₁ v₂
  rw [radialGap_shifted _ _ αw hpair rfl rfl]
  norm_num [gear20_x03, gear20]

/-- 具体例: 角度転位ペアが作用中心距離で噛み合う。 -/
theorem meshes_x03 {αw : ℝ}
    (hw : IsWorkingPressureAngle gear20_x03 gear40_x03 αw)
    (k₁ : gear20_x03.dedendumOffset - gear20_x03.addendumOffset <
      gear20_x03.module * (2.25 - addendumShorteningFactor gear20_x03 gear40_x03 αw))
    (k₂ : gear40_x03.dedendumOffset - gear40_x03.addendumOffset <
      gear40_x03.module * (2.25 - addendumShorteningFactor gear20_x03 gear40_x03 αw))
    (v₁) (v₂) :
    NoRadialInterference (gear20_x03.withAddendumShortening _ k₁ v₁)
      (gear40_x03.withAddendumShortening _ k₂ v₂)
      (workingCenterDistance (gear20_x03.withAddendumShortening _ k₁ v₁)
        (gear40_x03.withAddendumShortening _ k₂ v₂) αw) :=
  noRadialInterference_shifted _ _ αw
    (shiftedPair_withAddendumShortening gear20_x03 gear40_x03 rfl rfl hw k₁ k₂ v₁ v₂)
    rfl rfl rfl rfl

/-- 具体例: 角度転位でも中心距離は標準中心距離より広がる（`a_w ≥ a₀ = 60` mm）。 -/
theorem standardCenterDistance_le_working_x03 {αw : ℝ}
    (hw : IsWorkingPressureAngle gear20_x03 gear40_x03 αw) :
    standardCenterDistance gear20_x03 gear40_x03 ≤
      workingCenterDistance gear20_x03 gear40_x03 αw :=
  standardCenterDistance_le_workingCenterDistance gear20_x03 gear40_x03 hw
    (by norm_num [gear20_x03, gear40_x03, gear20, gear40])

end Example

end GearMesh2D
