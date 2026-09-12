import GearMesh2D.Meshing.Transmission
import GearMesh2D.Tolerance.Clearance
import GearMesh2D.Theorems.ToleranceMesh

/-!
# 伝達比付き噛み合い定理（Phase 3）
-/

namespace GearMesh2D

open GearProfile

/-- 公差内でもピッチ点接触と伝達比が保たれる。 -/
theorem tolerance_preserves_transmission
    (g₁ g₂ g₁' g₂' : GearProfile) (L : ℝ)
    (h_tol1 : within_tolerance g₁' g₁ L)
    (h_tol2 : within_tolerance g₂' g₂ L)
    (hL₀ : 0 ≤ L)
    (h_L : L ≤ L_max g₁ g₂)
    (h_nom : correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂))
    (h_couple :
      addendumRadius g₁' + addendumRadius g₂' - standardDedendumDepth g₁' -
          standardDedendumDepth g₂' =
        addendumRadius g₁ + addendumRadius g₂ - standardDedendumDepth g₁ -
          standardDedendumDepth g₂) :
    correctTransmission g₁' g₂' (actualCenterDistance g₁' g₂') := by
  rcases h_nom with ⟨h_contact, _⟩
  rcases h_contact with ⟨h_mesh, _, h_conj⟩
  have h_mesh' := tolerance_implies_mesh g₁ g₂ g₁' g₂' L h_tol1 h_tol2 hL₀ h_L h_mesh h_couple
  have h_a : actualCenterDistance g₁' g₂' = standardCenterDistance g₁ g₂ :=
    actualCenterDistance_eq_standard h_tol1 h_tol2
  have hm₁ : g₁'.module = g₁.module := h_tol1.module_eq
  have hz₁ : g₁'.teeth = g₁.teeth := h_tol1.teeth_eq
  have hα₁ : g₁'.pressureAngle = g₁.pressureAngle := h_tol1.pressureAngle_eq
  have hz₂ : g₂'.teeth = g₂.teeth := h_tol2.teeth_eq
  have hα₂ : g₂'.pressureAngle = g₂.pressureAngle := h_tol2.pressureAngle_eq
  have h_std : standardCenterDistance g₁' g₂' = standardCenterDistance g₁ g₂ := by
    unfold standardCenterDistance
    simp [hm₁, hz₁, hz₂]
  refine ⟨?_, ?_⟩
  · rw [h_a]
    refine ⟨?_, ?_, ?_⟩
    · rw [h_a] at h_mesh'
      exact h_mesh'
    · exact h_std.symm
    · rcases h_conj with ⟨hα, h_ratio_base⟩
      refine ⟨hα₁.trans hα |>.trans hα₂.symm, ?_⟩
      rw [baseRadius_div_pitchRadius g₁', baseRadius_div_pitchRadius g₂', hα₁, hα, hα₂]
  · unfold angularVelocityRatio
    rw [hz₁, hz₂]

namespace Example

open Example (gear20 gear20_addendumOffset gear20_dedendumOffset gear40 gear40_addendumOffset
  gear40_dedendumOffset standard_design_gear20 standard_design_gear20_gear40
  L_max_gear20 L_max_gear20_gear40 nominal_meshes_gear20)
open Example (gear20_actual gear40_actual within_tolerance_gear20 within_tolerance_gear40
  clearance_coupling_gear20_gear40)

theorem correctTransmission_gear20 :
    correctTransmission gear20 gear20 (GearProfile.standardCenterDistance gear20 gear20) :=
  correctTransmission_standard gear20 gear20 standard_design_gear20
    gear20_addendumOffset gear20_dedendumOffset
    gear20_addendumOffset gear20_dedendumOffset

/-- 20 歯 × 40 歯ペア: 角速度比 `|ω₁|/|ω₂| = z₂/z₁ = 2`。 -/
theorem angularVelocityRatio_gear20_gear40 :
    angularVelocityRatio gear20 gear40 = 2 := by
  unfold angularVelocityRatio gear20 gear40
  norm_num

theorem correctTransmission_gear20_gear40 :
    correctTransmission gear20 gear40 (GearProfile.standardCenterDistance gear20 gear40) :=
  correctTransmission_standard gear20 gear40 standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset
    gear40_addendumOffset gear40_dedendumOffset

theorem tolerance_preserves_transmission_gear20_gear40 :
    correctTransmission gear20_actual gear40_actual
      (actualCenterDistance gear20_actual gear40_actual) := by
  have h_nom := correctTransmission_gear20_gear40
  exact tolerance_preserves_transmission gear20 gear40 gear20_actual gear40_actual 0.1
    within_tolerance_gear20 within_tolerance_gear40 (by norm_num)
    (by rw [L_max_gear20_gear40]; norm_num) h_nom clearance_coupling_gear20_gear40

/-- 半径オフセット付き実形状: `δ_a = 0.04`, `δ_d = -0.04`（クリアランス保存）。 -/
noncomputable def gear20_offset : GearProfile :=
  gear20.withShapeOffsets 0.04 (-0.04) (by norm_num [gear20])

theorem within_tolerance_gear20_offset :
    within_tolerance gear20_offset gear20 0.1 := by
  unfold gear20_offset GearProfile.withShapeOffsets gear20
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [abs_le]
  · norm_num [abs_le]
  · intro t _ht
    simp only [dist2D_self]
    norm_num

/-- オフセット例: `δ_a = 0.04`, `δ_d = -0.04` なら設計歯厚は `+0.08` mm。 -/
theorem designToothThickness_gear20_offset :
    GearProfile.designToothThickness gear20_offset -
      GearProfile.designToothThickness gear20 = 0.08 := by
  simp [gear20_offset, gear20, GearProfile.withShapeOffsets,
    GearProfile.designToothThickness, GearProfile.nominalToothThickness,
    GearProfile.toothThicknessOffset]
  norm_num

theorem within_tolerance_tooth_thickness_gear20_offset :
    |GearProfile.designToothThickness gear20_offset -
        GearProfile.designToothThickness gear20| ≤ 2 * 0.1 :=
  within_tolerance_tooth_thickness_offset_bound within_tolerance_gear20_offset

/-- オフセット `δ_d = -δ_a` ならクリアランス保存。 -/
theorem clearance_coupling_gear20_offset :
    addendumRadius gear20_offset + addendumRadius gear20_offset
      - standardDedendumDepth gear20_offset - standardDedendumDepth gear20_offset =
      addendumRadius gear20 + addendumRadius gear20
        - standardDedendumDepth gear20 - standardDedendumDepth gear20 := by
  rw [clearance_coupling_iff]
  exact clearanceSignature_preserved gear20 0.04 (-0.04)
    gear20_addendumOffset gear20_dedendumOffset rfl (by norm_num [gear20])

theorem tolerance_preserves_transmission_gear20_offset :
    correctTransmission gear20_offset gear20_offset
      (actualCenterDistance gear20_offset gear20_offset) := by
  have h_nom := correctTransmission_gear20
  exact tolerance_preserves_transmission gear20 gear20 gear20_offset gear20_offset 0.1
    within_tolerance_gear20_offset within_tolerance_gear20_offset (by norm_num)
    (by rw [L_max_gear20]; norm_num) h_nom clearance_coupling_gear20_offset

end Example

end GearMesh2D
