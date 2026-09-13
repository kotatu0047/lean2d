import GearMesh2D.Meshing.Region
import GearMesh2D.Meshing.Transmission

/-!
# 内歯車（インターナルギヤ）とのかみ合い

外歯車ペアでは中心距離が半径の **和**、内歯車ペアでは **差** になる。
内歯車では歯が内側を向くので、歯先円が歯底円より小さい:

* 歯先円 `r_a = r_p - m (1 + x - Δy) - δ_a`（内向き）
* 歯底円 `r_d = r_p + m (1.25 - x) - δ_d`
* 中心距離 `a = m (z₂ - z₁) / 2 = r_p2 - r_p1`

頂隙は外歯車ペアと同じく標準で `0.25 m`。ただし条件は「和 ≤ 中心距離」ではなく
「中心距離 + 半径 ≤ 相手の半径」の形になる。
-/

namespace GearMesh2D

open GearProfile Metric

/-! ## 内歯車の半径 -/

/-- 内歯車としての歯先円半径（歯は内向きに出る）。 -/
noncomputable def internalAddendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g - (g.module * (1 + g.profileShift - g.addendumShortening) + g.addendumOffset)

/-- 内歯車としての歯底円半径。 -/
noncomputable def internalDedendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g + (g.module * (1.25 - g.profileShift) - g.dedendumOffset)

theorem internalAddendumRadius_lt_internalDedendumRadius (g : GearProfile) :
    internalAddendumRadius g < internalDedendumRadius g := by
  unfold internalAddendumRadius internalDedendumRadius
  nlinarith [g.tooth_profile_valid, g.module_pos]

/-- 内歯ペアの標準中心距離 `a = m (z₂ - z₁) / 2`。 -/
noncomputable def internalCenterDistance (g₁ g₂ : GearProfile) : ℝ :=
  g₁.module * ((g₂.teeth : ℝ) - (g₁.teeth : ℝ)) / 2

theorem internalCenterDistance_eq_sub_pitchRadius (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module) :
    internalCenterDistance g₁ g₂ = pitchRadius g₂ - pitchRadius g₁ := by
  unfold internalCenterDistance pitchRadius
  rw [hm]
  ring

/-! ## 頂隙 -/

/-- ピニオンの歯先と内歯車の歯底の隙間。 -/
noncomputable def internalRadialGap (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  internalDedendumRadius g₂ - (a + addendumRadius g₁)

/-- 内歯車の歯先とピニオンの歯底の隙間。 -/
noncomputable def internalRadialGap' (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  internalAddendumRadius g₂ - (a + dedendumRadius g₁)

/-- **標準の内歯ペアでは、ピニオン歯先側の頂隙は `0.25 m`。** -/
theorem internalRadialGap_standard (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0) (hΔ : g₁.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0) :
    internalRadialGap g₁ g₂ (internalCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  rw [internalRadialGap, internalCenterDistance_eq_sub_pitchRadius g₁ g₂ hm]
  unfold internalDedendumRadius addendumRadius
  rw [ha₁, hd₂, hΔ, ← hm]
  linear_combination (-g₁.module) * hx

/-- **内歯車の歯先側の頂隙も `0.25 m`。** -/
theorem internalRadialGap'_standard (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0) (hΔ : g₂.addendumShortening = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0) :
    internalRadialGap' g₁ g₂ (internalCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  rw [internalRadialGap', internalCenterDistance_eq_sub_pitchRadius g₁ g₂ hm]
  unfold internalAddendumRadius dedendumRadius
  rw [ha₂, hd₁, hΔ, ← hm]
  linear_combination (-g₁.module) * hx

/-- 内歯ペアが中心距離 `a` でかみ合う。 -/
def InternalMeshes (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  0 ≤ internalRadialGap g₁ g₂ a ∧ 0 ≤ internalRadialGap' g₁ g₂ a

/-- **標準の内歯ペアは標準中心距離でかみ合う。** -/
theorem internalMeshes_standard (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0) :
    InternalMeshes g₁ g₂ (internalCenterDistance g₁ g₂) := by
  constructor
  · rw [internalRadialGap_standard g₁ g₂ hm hx hΔ₁ ha₁ hd₂]
    linarith [g₁.module_pos]
  · rw [internalRadialGap'_standard g₁ g₂ hm hx hΔ₂ ha₂ hd₁]
    linarith [g₁.module_pos]

/-! ## 領域レベルの非干渉

内歯車の材料は歯先円の **外側** にある。ピニオンの材料が内歯車の歯底円の外側に
届かず、内歯車の材料がピニオンの芯に届かないことを示す。 -/

/-- 内歯車の材料が確実に存在する領域（歯底円の外側）。 -/
noncomputable def internalRootRegion (g : GearProfile) (c : Point2D) : Set Point2D :=
  {p | internalDedendumRadius g ≤ dist p c}

/-- 内歯車の材料が収まる領域（歯先円の外側）。 -/
noncomputable def internalTipRegion (g : GearProfile) (c : Point2D) : Set Point2D :=
  {p | internalAddendumRadius g ≤ dist p c}

theorem internalRootRegion_subset_internalTipRegion (g : GearProfile) (c : Point2D) :
    internalRootRegion g c ⊆ internalTipRegion g c := fun _ hp =>
  le_trans (internalAddendumRadius_lt_internalDedendumRadius g).le hp

/-- **ピニオンの歯頂包絡は内歯車の芯（歯底円の外側）に届かない。** -/
theorem tipEnvelope_disjoint_internalRootRegion (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    {a : ℝ} (hdist : dist c₁ c₂ = a) (h : 0 < internalRadialGap g₁ g₂ a) :
    Disjoint (tipEnvelope g₁ c₁) (internalRootRegion g₂ c₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h₁ : dist p c₁ ≤ addendumRadius g₁ := by
    simpa [tipEnvelope, mem_closedBall] using hp₁
  have h₂ : internalDedendumRadius g₂ ≤ dist p c₂ := hp₂
  have htri : dist p c₂ ≤ dist p c₁ + dist c₁ c₂ := dist_triangle p c₁ c₂
  rw [hdist] at htri
  unfold internalRadialGap at h
  linarith

/-- **内歯車の材料はピニオンの芯に届かない。** -/
theorem rootCore_disjoint_internalTipRegion (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    {a : ℝ} (hdist : dist c₁ c₂ = a) (h : 0 < internalRadialGap' g₁ g₂ a) :
    Disjoint (rootCore g₁ c₁) (internalTipRegion g₂ c₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h₁ : dist p c₁ ≤ dedendumRadius g₁ := by
    simpa [rootCore, mem_closedBall] using hp₁
  have h₂ : internalAddendumRadius g₂ ≤ dist p c₂ := hp₂
  have htri : dist p c₂ ≤ dist p c₁ + dist c₁ c₂ := dist_triangle p c₁ c₂
  rw [hdist] at htri
  unfold internalRadialGap' at h
  linarith

/-- **標準の内歯ペアは領域レベルでも非干渉。** -/
theorem internal_noCoreOverlap_standard (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    (hm : g₁.module = g₂.module) (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (hdist : dist c₁ c₂ = internalCenterDistance g₁ g₂) :
    Disjoint (tipEnvelope g₁ c₁) (internalRootRegion g₂ c₂) ∧
      Disjoint (rootCore g₁ c₁) (internalTipRegion g₂ c₂) := by
  have hg₁ : 0 < internalRadialGap g₁ g₂ (internalCenterDistance g₁ g₂) := by
    rw [internalRadialGap_standard g₁ g₂ hm hx hΔ₁ ha₁ hd₂]
    linarith [g₁.module_pos]
  have hg₂ : 0 < internalRadialGap' g₁ g₂ (internalCenterDistance g₁ g₂) := by
    rw [internalRadialGap'_standard g₁ g₂ hm hx hΔ₂ ha₂ hd₁]
    linarith [g₁.module_pos]
  exact ⟨tipEnvelope_disjoint_internalRootRegion g₁ g₂ c₁ c₂ hdist hg₁,
    rootCore_disjoint_internalTipRegion g₁ g₂ c₁ c₂ hdist hg₂⟩

/-! ## 伝達比

内歯ペアでも角速度比の大きさは歯数比。外歯ペアと違って回転方向は同じになるが、
ここでは大きさのみを扱う。 -/

theorem internal_angularVelocityRatio (g₁ g₂ : GearProfile) :
    angularVelocityRatio g₁ g₂ = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := rfl

end GearMesh2D
