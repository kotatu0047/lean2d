import GearMesh2D.Extrusion.Point3D
import GearMesh2D.Meshing.Region

/-!
# 平歯車の立体と 3D 非干渉

平歯車は 2D 歯廓を軸方向に押し出した立体なので、3D の干渉判定は
**断面（2D）の干渉判定にそのまま帰着する**。ここではそれを点集合として証明し、
`Meshing/Region.lean` の 2D の非干渉定理を 3D に持ち上げる。
-/

namespace GearMesh2D

open GearProfile RigidTransform Metric

/-- 2D 領域を `[0, b]` に押し出した立体（歯幅 `b`）。 -/
def extrudeSet (A : Set Point2D) (b : ℝ) : Set Point3D :=
  {q | ∃ p ∈ A, ∃ z ∈ Set.Icc (0 : ℝ) b, q = extrude p z}

theorem mem_extrudeSet {A : Set Point2D} {b : ℝ} {q : Point3D} :
    q ∈ extrudeSet A b ↔ ∃ p ∈ A, ∃ z ∈ Set.Icc (0 : ℝ) b, q = extrude p z := Iff.rfl

theorem extrude_mem_extrudeSet {A : Set Point2D} {b : ℝ} {p : Point2D} (hp : p ∈ A)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) : extrude p z ∈ extrudeSet A b :=
  ⟨p, hp, z, hz, rfl⟩

theorem extrudeSet_mono {A B : Set Point2D} (h : A ⊆ B) (b : ℝ) :
    extrudeSet A b ⊆ extrudeSet B b := by
  rintro q ⟨p, hp, z, hz, rfl⟩
  exact ⟨p, h hp, z, hz, rfl⟩

/-- **断面が交わらなければ立体も交わらない。** -/
theorem extrudeSet_disjoint {A B : Set Point2D} (h : Disjoint A B) (b : ℝ) :
    Disjoint (extrudeSet A b) (extrudeSet B b) := by
  rw [Set.disjoint_left] at h ⊢
  rintro q ⟨p, hp, z, hz, rfl⟩ ⟨p', hp', z', hz', heq⟩
  obtain ⟨rfl, rfl⟩ := extrude_eq_iff.mp heq
  exact h hp hp'

/-- **逆も成り立つ**（歯幅が非負なら、立体の非干渉と断面の非干渉は同値）。 -/
theorem extrudeSet_disjoint_iff (A B : Set Point2D) {b : ℝ} (hb : 0 ≤ b) :
    Disjoint (extrudeSet A b) (extrudeSet B b) ↔ Disjoint A B := by
  refine ⟨fun h => ?_, fun h => extrudeSet_disjoint h b⟩
  rw [Set.disjoint_left] at h ⊢
  intro p hp hp'
  exact h (extrude_mem_extrudeSet hp ⟨le_rfl, hb⟩) (extrude_mem_extrudeSet hp' ⟨le_rfl, hb⟩)

/-! ## 歯車の立体 -/

/-- 歯幅 `b` の平歯車の外郭立体（全歯外郭の押し出し）。 -/
noncomputable def gearOutlineSolid (g : GearProfile) (b : ℝ) : Set Point3D :=
  extrudeSet (fullGearOutlineCurve g).image b

/-- 歯幅 `b` の平歯車の芯（歯底円の内側）。 -/
noncomputable def rootCoreSolid (g : GearProfile) (c : Point2D) (b : ℝ) : Set Point3D :=
  extrudeSet (rootCore g c) b

/-- 歯幅 `b` の平歯車の歯頂包絡。 -/
noncomputable def tipEnvelopeSolid (g : GearProfile) (c : Point2D) (b : ℝ) : Set Point3D :=
  extrudeSet (tipEnvelope g c) b

theorem rootCoreSolid_subset_tipEnvelopeSolid (g : GearProfile) (c : Point2D) (b : ℝ) :
    rootCoreSolid g c b ⊆ tipEnvelopeSolid g c b :=
  extrudeSet_mono (rootCore_subset_tipEnvelope g c) b

/-- 3D の領域レベル非干渉。 -/
def noCoreOverlap3D (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) (b : ℝ) : Prop :=
  Disjoint (tipEnvelopeSolid g₁ c₁ b) (rootCoreSolid g₂ c₂ b) ∧
    Disjoint (rootCoreSolid g₁ c₁ b) (tipEnvelopeSolid g₂ c₂ b)

/-- **3D の非干渉は 2D の非干渉と同値**（歯幅が非負のとき）。

平歯車では 3D の判定が断面の判定にそのまま帰着する。 -/
theorem noCoreOverlap3D_iff (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) {b : ℝ} (hb : 0 ≤ b) :
    noCoreOverlap3D g₁ g₂ c₁ c₂ b ↔ noCoreOverlap g₁ g₂ c₁ c₂ := by
  unfold noCoreOverlap3D noCoreOverlap tipEnvelopeSolid rootCoreSolid
  rw [extrudeSet_disjoint_iff _ _ hb, extrudeSet_disjoint_iff _ _ hb]

/-- **標準歯ペアは 3D でも領域レベルで非干渉。** -/
theorem noCoreOverlap3D_standard (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) {b : ℝ}
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0)
    (hdist : dist c₁ c₂ = standardCenterDistance g₁ g₂) :
    noCoreOverlap3D g₁ g₂ c₁ c₂ b := by
  have h := noCoreOverlap_standard g₁ g₂ c₁ c₂ hm hx hΔ₁ hΔ₂ h₁ h₂ h₃ h₄ hdist
  exact ⟨extrudeSet_disjoint h.1 b, extrudeSet_disjoint h.2 b⟩

/-- **平歯車の外郭立体は相手の芯の立体と交わらない。**

`Meshing/Region.lean` の 2D の主定理をそのまま 3D に持ち上げたもの。 -/
theorem gearOutlineSolid_disjoint_rootCoreSolid (g₁ g₂ : GearProfile) (c₂ : Point2D) (b : ℝ)
    (h₁ : ClosedToothHypotheses g₁) (hd₁ : 0 ≤ dedendumRadius g₁)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance g₁ g₂) :
    Disjoint (gearOutlineSolid g₁ b) (rootCoreSolid g₂ c₂ b) :=
  extrudeSet_disjoint
    (fullGearOutline_disjoint_rootCore g₁ g₂ c₂ h₁ hd₁ hm hx hΔ₁ ha₁ hd₂ hdist) b

/-- 外郭立体は歯頂包絡の立体に含まれる。 -/
theorem gearOutlineSolid_subset_tipEnvelopeSolid (g : GearProfile) (b : ℝ)
    (h : ClosedToothHypotheses g) (hd0 : 0 ≤ dedendumRadius g) :
    gearOutlineSolid g b ⊆ tipEnvelopeSolid g origin b :=
  extrudeSet_mono (fullGearOutline_image_subset_tipEnvelope g h hd0) b

end GearMesh2D
