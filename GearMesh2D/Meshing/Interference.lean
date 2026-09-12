import GearMesh2D.Tolerance.Deviation

/-!
# 非干渉条件

歯頂同士・歯頂-歯根の干渉を距離不等式で表現する（プロトタイプ簡略版）。
-/

namespace GearMesh2D

open GearProfile

/-- 標準歯根深さ（`x = 0` + 偏差）。 -/
noncomputable def standardDedendumDepth (g : GearProfile) : ℝ :=
  1.25 * g.module - g.dedendumOffset

/-- 2 歯車が中心距離 `a` で歯頂干渉を起こさない（十分条件）。 -/
def noTipInterference (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  addendumRadius g₁ + addendumRadius g₂ ≤
    a + standardDedendumDepth g₁ + standardDedendumDepth g₂

theorem standard_dedendum_depth_eq (g : GearProfile) :
    pitchRadius g - dedendumRadius g = standardDedendumDepth g := by
  simp [standardDedendumDepth, pitchRadius, dedendumRadius]
  ring

/-- ノミナル形状（偏差 0）同士の非干渉。 -/
theorem noTipInterference_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    noTipInterference g₁ g₂ (standardCenterDistance g₁ g₂) := by
  unfold noTipInterference standardDedendumDepth standardCenterDistance
  simp only [addendumRadius, pitchRadius, h₁, h₂, h₃, h₄]
  rw [hm]
  ring_nf
  nlinarith [g₁.module_pos]

/-- 噛み合い余裕（クリアランス）。 -/
noncomputable def meshClearance (g₁ g₂ : GearProfile) : ℝ :=
  standardDedendumDepth g₁ + standardDedendumDepth g₂ +
    standardCenterDistance g₁ g₂ - (addendumRadius g₁ + addendumRadius g₂)

/-- 公差 `L` 以内の形状でも非干渉が保たれるための臨界公差。 -/
noncomputable def L_max (g₁ g₂ : GearProfile) : ℝ :=
  max 0 (meshClearance g₁ g₂ / 2)

theorem L_max_nonneg (g₁ g₂ : GearProfile) : 0 ≤ L_max g₁ g₂ := by
  unfold L_max
  exact le_max_left _ _

/-- 公差が `L_max` 以内なら、摂動後も非干渉が保たれる。 -/
theorem noTipInterference_of_tolerance
    (g₁ g₂ g₁' g₂' : GearProfile) (a : ℝ) (L : ℝ)
    (hL : L ≤ L_max g₁ g₂)
    (h_nom : noTipInterference g₁ g₂ (standardCenterDistance g₁ g₂))
    (h_a : standardCenterDistance g₁ g₂ - L ≤ a)
    (h_couple :
      addendumRadius g₁' + addendumRadius g₂' - standardDedendumDepth g₁' -
          standardDedendumDepth g₂' =
        addendumRadius g₁ + addendumRadius g₂ - standardDedendumDepth g₁ -
          standardDedendumDepth g₂) :
    noTipInterference g₁' g₂' a := by
  unfold noTipInterference at h_nom ⊢
  have hclear : 0 ≤ meshClearance g₁ g₂ := by
    simp [meshClearance]
    linarith [h_nom]
  have hL' : L ≤ meshClearance g₁ g₂ / 2 := by
    unfold L_max at hL
    rcases le_max_iff.mp hL with h | h
    · linarith [hclear]
    · exact h
  have hkey :
      addendumRadius g₁ + addendumRadius g₂ -
        standardDedendumDepth g₁ - standardDedendumDepth g₂ ≤ a := by
    have h1 : addendumRadius g₁ + addendumRadius g₂ -
        standardDedendumDepth g₁ - standardDedendumDepth g₂ =
        standardCenterDistance g₁ g₂ - meshClearance g₁ g₂ := by
      simp [meshClearance]
      ring
    rw [h1]
    linarith [h_a, hL']
  linarith [h_couple, hkey]

end GearMesh2D
