import GearMesh2D.Geometry.RackGeneration
import GearMesh2D.Meshing.ContactRatio

/-!
# ラックとピニオンのかみ合い

`Geometry/RackGeneration.lean` で作ったラック創成の幾何は、そのまま
**ラックとピニオンのかみ合い** の幾何でもある（工具のフランクを相手の歯面と
読み替えるだけ）。ここではラック相手のかみ合いを扱う。

* 頂隙: ラックの歯先線と歯車の歯底円、歯車の歯先円とラックの歯底線
* かみあい長さ: 作用線のうち、ラックの歯先線と歯車の歯先円で切り取られる区間
* かみあい率: `ε = L_a / p_b`

ラックの歯先線は作用線を `s = rackCutDistance`（ピッチ点から）で横切り、
歯車の歯先円は `s = r_p sin α - √(r_a² - r_b²)` で横切るので、かみあい長さは

`L_a = √(r_a² - r_b²) - (r_p sin α - m(1-x)/sin α) = approachLength g - formPos g`

になる。
-/

namespace GearMesh2D

open GearProfile

/-! ## ラックの半径位置 -/

/-- ラックの歯先線の半径位置（歯車中心から最も近い位置）。 -/
noncomputable def rackTipRadius (g : GearProfile) : ℝ :=
  pitchRadius g - rackCutDepth g

/-- ラックの歯底線の半径位置（全歯たけ `2.25 m` 分だけ外側）。 -/
noncomputable def rackRootRadius (g : GearProfile) : ℝ :=
  rackTipRadius g + 2.25 * g.module

/-- ラックの歯先と歯車の歯底の隙間（頂隙）。 -/
noncomputable def rackRadialGap (g : GearProfile) : ℝ :=
  rackTipRadius g - dedendumRadius g

/-- 歯車の歯先とラックの歯底の隙間（頂隙）。 -/
noncomputable def rackRadialGap' (g : GearProfile) : ℝ :=
  rackRootRadius g - addendumRadius g

/-- **標準歯ではラック側の頂隙は `0.25 m`。** -/
theorem rackRadialGap_standard (g : GearProfile) (hd : g.dedendumOffset = 0) :
    rackRadialGap g = 0.25 * g.module := by
  unfold rackRadialGap rackTipRadius rackCutDepth dedendumRadius
  rw [hd]
  ring

/-- **標準歯では歯車側の頂隙も `0.25 m`。** -/
theorem rackRadialGap'_standard (g : GearProfile) (ha : g.addendumOffset = 0)
    (hΔ : g.addendumShortening = 0) :
    rackRadialGap' g = 0.25 * g.module := by
  unfold rackRadialGap' rackRootRadius rackTipRadius rackCutDepth addendumRadius
  rw [ha, hΔ]
  ring

/-- ラックとかみ合う（両方向の頂隙が非負）。 -/
def RackMeshes (g : GearProfile) : Prop :=
  0 ≤ rackRadialGap g ∧ 0 ≤ rackRadialGap' g

/-- **標準歯車はラックとかみ合う。** -/
theorem rackMeshes_standard (g : GearProfile) (ha : g.addendumOffset = 0)
    (hd : g.dedendumOffset = 0) (hΔ : g.addendumShortening = 0) :
    RackMeshes g := by
  constructor
  · rw [rackRadialGap_standard g hd]
    linarith [g.module_pos]
  · rw [rackRadialGap'_standard g ha hΔ]
    linarith [g.module_pos]

/-! ## かみあい長さとかみあい率 -/

/-- ラックとのかみあい長さ `L_a = √(r_a² - r_b²) - formPos`。 -/
noncomputable def rackLengthOfAction (g : GearProfile) : ℝ :=
  approachLength g - formPos g

/-- ラックとのかみあい率 `ε = L_a / p_b`。 -/
noncomputable def rackContactRatio (g : GearProfile) : ℝ :=
  rackLengthOfAction g / basePitch g

theorem one_le_rackContactRatio_iff (g : GearProfile) :
    1 ≤ rackContactRatio g ↔ basePitch g ≤ rackLengthOfAction g := by
  unfold rackContactRatio
  rw [le_div_iff₀ (basePitch_pos g), one_mul]

/-- かみあい長さは、作用線のうち歯車の歯先円とラックの歯先線に挟まれた区間の長さ。 -/
theorem rackLengthOfAction_eq (g : GearProfile) :
    rackLengthOfAction g =
      rackCutDistance g - (interferenceDistance g - approachLength g) := by
  unfold rackLengthOfAction formPos
  ring

/-- **ラックかみあい率が 1 以上なら、作用線上のどの位置でも接触している歯対がある。** -/
theorem exists_contact_of_one_le_rackContactRatio (g : GearProfile)
    (h : 1 ≤ rackContactRatio g) (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval (basePitch g) (rackLengthOfAction g) k :=
  exists_mem_contactInterval (basePitch_pos g) ((one_le_rackContactRatio_iff g).mp h) t

/-- **ラックとのかみあいでも、1 歯分回ると接触点は基礎円ピッチだけ進む。** -/
theorem rack_contactPointParam_add_toothPitchAngle (g : GearProfile) (θ : ℝ) :
    contactPointParam g (θ + toothPitchAngle g) = contactPointParam g θ + basePitch g :=
  contactPointParam_add_toothPitchAngle g θ

/-- **ラックかみあい率が 1 以上なら、どの回転角でも接触が途切れない。** -/
theorem exists_rack_contact_at_angle (g : GearProfile) (h : 1 ≤ rackContactRatio g) (θ : ℝ) :
    ∃ k : ℤ, contactPointParam g θ ∈ contactInterval (basePitch g) (rackLengthOfAction g) k :=
  exists_contact_of_one_le_rackContactRatio g h (contactPointParam g θ)

end GearMesh2D
