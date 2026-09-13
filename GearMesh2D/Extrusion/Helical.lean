import GearMesh2D.Extrusion.Solid

/-!
# はすば歯車（ねじれ歯車）の立体

平歯車が「2D 歯廓の押し出し」なのに対し、はすば歯車は「高さに比例して回しながら
押し出したもの」。ねじれ率を `k`（単位高さあたりの回転 [rad/mm]）とすると、
高さ `z` の断面は 2D 歯廓を `k z` だけ回した形になる。

歯頂包絡・芯はどちらも **中心まわりの円板** なので回転で不変であり、
したがって **はすばにしても領域レベルの非干渉はそのまま成り立つ**。
-/

namespace GearMesh2D

open GearProfile RigidTransform Metric

/-! ## 中心まわりの回転 -/

/-- 中心 `c` のまわりの回転。 -/
noncomputable def rotateAbout (c : Point2D) (θ : ℝ) (p : Point2D) : Point2D :=
  c + rotatePoint θ (p - c)

theorem rotateAbout_sub (c : Point2D) (θ : ℝ) (p : Point2D) :
    rotateAbout c θ p - c = rotatePoint θ (p - c) := by
  unfold rotateAbout
  module

/-- 中心のまわりの回転は中心からの距離を変えない。 -/
theorem dist_rotateAbout (c : Point2D) (θ : ℝ) (p : Point2D) :
    dist (rotateAbout c θ p) c = dist p c := by
  rw [dist_eq_norm, dist_eq_norm, rotateAbout_sub, norm_rotatePoint]

/-- **中心のまわりの閉球は回転で不変。** -/
theorem rotateAbout_mem_closedBall {c p : Point2D} {r : ℝ} (θ : ℝ)
    (h : p ∈ closedBall c r) : rotateAbout c θ p ∈ closedBall c r := by
  rw [mem_closedBall, dist_rotateAbout]
  exact mem_closedBall.mp h

/-! ## はすば立体 -/

/-- ねじれ率 `k` で高さ `[0, b]` にねじりながら押し出した立体。 -/
def helicalSolid (c : Point2D) (k : ℝ) (A : Set Point2D) (b : ℝ) : Set Point3D :=
  {q | ∃ p ∈ A, ∃ z ∈ Set.Icc (0 : ℝ) b, q = extrude (rotateAbout c (k * z) p) z}

@[simp] theorem rotateAbout_zero (c p : Point2D) : rotateAbout c 0 p = p := by
  unfold rotateAbout rotatePoint RigidTransform.rotation RigidTransform.apply
    RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint]

/-- ねじれ率 0 は普通の押し出し。 -/
theorem helicalSolid_zero (c : Point2D) (A : Set Point2D) (b : ℝ) :
    helicalSolid c 0 A b = extrudeSet A b := by
  ext q
  constructor
  · rintro ⟨p, hp, z, hz, rfl⟩
    rw [zero_mul, rotateAbout_zero]
    exact ⟨p, hp, z, hz, rfl⟩
  · rintro ⟨p, hp, z, hz, rfl⟩
    exact ⟨p, hp, z, hz, by rw [zero_mul, rotateAbout_zero]⟩

/-- **高さ `z` の断面は、2D 領域を `k z` だけ回したもの。** -/
theorem helicalSolid_section (c : Point2D) (k : ℝ) (A : Set Point2D) {b z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) b) :
    {p : Point2D | extrude p z ∈ helicalSolid c k A b} = rotateAbout c (k * z) '' A := by
  ext p
  constructor
  · rintro ⟨p', hp', z', hz', heq⟩
    obtain ⟨rfl, rfl⟩ := extrude_eq_iff.mp heq
    exact ⟨p', hp', rfl⟩
  · rintro ⟨p', hp', rfl⟩
    exact ⟨p', hp', z, hz, rfl⟩

/-- 回転で不変な領域なら、はすば立体は押し出し立体に含まれる。 -/
theorem helicalSolid_subset_extrudeSet {c : Point2D} {k : ℝ} {A : Set Point2D} {b : ℝ}
    (hA : ∀ θ : ℝ, ∀ p ∈ A, rotateAbout c θ p ∈ A) :
    helicalSolid c k A b ⊆ extrudeSet A b := by
  rintro q ⟨p, hp, z, hz, rfl⟩
  exact ⟨rotateAbout c (k * z) p, hA (k * z) p hp, z, hz, rfl⟩

/-- **はすばにしても領域レベルの非干渉は保たれる。**

歯頂包絡・芯は中心まわりの円板なので、どの高さの断面も同じ円板であり、
2D の非干渉がそのまま効く。ねじれ率は左右で符号が違ってよい。 -/
theorem helicalSolid_disjoint {c₁ c₂ : Point2D} {k₁ k₂ : ℝ} {A B : Set Point2D} {b : ℝ}
    (hA : ∀ θ : ℝ, ∀ p ∈ A, rotateAbout c₁ θ p ∈ A)
    (hB : ∀ θ : ℝ, ∀ p ∈ B, rotateAbout c₂ θ p ∈ B)
    (h : Disjoint A B) :
    Disjoint (helicalSolid c₁ k₁ A b) (helicalSolid c₂ k₂ B b) :=
  Set.disjoint_of_subset (helicalSolid_subset_extrudeSet hA)
    (helicalSolid_subset_extrudeSet hB) (extrudeSet_disjoint h b)

/-! ## はすば歯車への適用 -/

/-- はすば歯車の歯頂包絡の立体。 -/
noncomputable def helicalTipEnvelopeSolid (g : GearProfile) (c : Point2D) (k b : ℝ) :
    Set Point3D :=
  helicalSolid c k (tipEnvelope g c) b

/-- はすば歯車の芯の立体。 -/
noncomputable def helicalRootCoreSolid (g : GearProfile) (c : Point2D) (k b : ℝ) :
    Set Point3D :=
  helicalSolid c k (rootCore g c) b

theorem tipEnvelope_rotateAbout_invariant (g : GearProfile) (c : Point2D) :
    ∀ θ : ℝ, ∀ p ∈ tipEnvelope g c, rotateAbout c θ p ∈ tipEnvelope g c :=
  fun θ _ hp => rotateAbout_mem_closedBall θ hp

theorem rootCore_rotateAbout_invariant (g : GearProfile) (c : Point2D) :
    ∀ θ : ℝ, ∀ p ∈ rootCore g c, rotateAbout c θ p ∈ rootCore g c :=
  fun θ _ hp => rotateAbout_mem_closedBall θ hp

/-- はすばペアの領域レベル非干渉。 -/
def helicalNoCoreOverlap (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) (k₁ k₂ b : ℝ) : Prop :=
  Disjoint (helicalTipEnvelopeSolid g₁ c₁ k₁ b) (helicalRootCoreSolid g₂ c₂ k₂ b) ∧
    Disjoint (helicalRootCoreSolid g₁ c₁ k₁ b) (helicalTipEnvelopeSolid g₂ c₂ k₂ b)

/-- **2D の非干渉があれば、はすばペアも 3D で非干渉。** -/
theorem helicalNoCoreOverlap_of_noCoreOverlap (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    (k₁ k₂ b : ℝ) (h : noCoreOverlap g₁ g₂ c₁ c₂) :
    helicalNoCoreOverlap g₁ g₂ c₁ c₂ k₁ k₂ b :=
  ⟨helicalSolid_disjoint (tipEnvelope_rotateAbout_invariant g₁ c₁)
      (rootCore_rotateAbout_invariant g₂ c₂) h.1,
    helicalSolid_disjoint (rootCore_rotateAbout_invariant g₁ c₁)
      (tipEnvelope_rotateAbout_invariant g₂ c₂) h.2⟩

/-- 回転不変な領域に含まれていれば、ねじっても押し出し立体に収まる。 -/
theorem helicalSolid_subset_extrudeSet_of_subset {c : Point2D} {k : ℝ} {A B : Set Point2D}
    {b : ℝ} (hAB : A ⊆ B) (hB : ∀ θ : ℝ, ∀ p ∈ B, rotateAbout c θ p ∈ B) :
    helicalSolid c k A b ⊆ extrudeSet B b := by
  rintro q ⟨p, hp, z, hz, rfl⟩
  exact ⟨rotateAbout c (k * z) p, hB (k * z) p (hAB hp), z, hz, rfl⟩

/-- はすば歯車の外郭立体（実際の歯廓をねじって押し出したもの）。 -/
noncomputable def helicalOutlineSolid (g : GearProfile) (c : Point2D) (k b : ℝ) : Set Point3D :=
  helicalSolid c k (fullGearOutlineCurve g).image b

/-- はすば歯車の外郭立体は歯頂包絡の押し出しに収まる。 -/
theorem helicalOutlineSolid_subset (g : GearProfile) (k b : ℝ)
    (h : ClosedToothHypotheses g) (hd0 : 0 ≤ dedendumRadius g) :
    helicalOutlineSolid g origin k b ⊆ extrudeSet (tipEnvelope g origin) b :=
  helicalSolid_subset_extrudeSet_of_subset
    (fullGearOutline_image_subset_tipEnvelope g h hd0)
    (tipEnvelope_rotateAbout_invariant g origin)

/-- **はすば歯車の外郭立体も相手の芯と交わらない。**

歯廓そのものをねじって押し出した立体についての非干渉。ねじれ角は任意。 -/
theorem helicalOutlineSolid_disjoint_helicalRootCoreSolid (g₁ g₂ : GearProfile) (c₂ : Point2D)
    (k₁ k₂ b : ℝ) (h₁ : ClosedToothHypotheses g₁) (hd₁ : 0 ≤ dedendumRadius g₁)
    (hdisj : Disjoint (tipEnvelope g₁ origin) (rootCore g₂ c₂)) :
    Disjoint (helicalOutlineSolid g₁ origin k₁ b) (helicalRootCoreSolid g₂ c₂ k₂ b) :=
  Set.disjoint_of_subset (helicalOutlineSolid_subset g₁ k₁ b h₁ hd₁)
    (helicalSolid_subset_extrudeSet (rootCore_rotateAbout_invariant g₂ c₂))
    (extrudeSet_disjoint hdisj b)

/-- **標準歯のはすばペアは 3D で非干渉。**

ねじれ角によらず頂隙 `0.25 m` が保たれる。 -/
theorem helicalNoCoreOverlap_standard (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) (k₁ k₂ b : ℝ)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0)
    (hdist : dist c₁ c₂ = standardCenterDistance g₁ g₂) :
    helicalNoCoreOverlap g₁ g₂ c₁ c₂ k₁ k₂ b :=
  helicalNoCoreOverlap_of_noCoreOverlap g₁ g₂ c₁ c₂ k₁ k₂ b
    (noCoreOverlap_standard g₁ g₂ c₁ c₂ hm hx hΔ₁ hΔ₂ h₁ h₂ h₃ h₄ hdist)

end GearMesh2D
