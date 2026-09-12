import GearMesh2D.Theorems.NominalMesh

/-!
# 公差から噛み合いを導く主定理
-/

namespace GearMesh2D

open GearProfile

/-- 公差内なら噛み合いが保たれる（プロトタイプ主定理）。

`h_couple₁` / `h_couple₂` は各方向の頂隙が実形状でも保存されることを表す。
歯頂円が伸びた分だけ相手の歯底円が深くなるような偏差の組み合わせなら成り立つ。 -/
theorem tolerance_implies_mesh
    (g₁ g₂ g₁' g₂' : GearProfile) (L : ℝ)
    (h_tol1 : within_tolerance g₁' g₁ L)
    (h_tol2 : within_tolerance g₂' g₂ L)
    (hL₀ : 0 ≤ L)
    (h_L : L ≤ L_max g₁ g₂)
    (h_nom : Meshes g₁ g₂ (GearProfile.standardCenterDistance g₁ g₂))
    (h_couple₁ : addendumRadius g₁' + dedendumRadius g₂' =
      addendumRadius g₁ + dedendumRadius g₂)
    (h_couple₂ : addendumRadius g₂' + dedendumRadius g₁' =
      addendumRadius g₂ + dedendumRadius g₁) :
    Meshes g₁' g₂' (actualCenterDistance g₁' g₂') := by
  have h_a_eq : actualCenterDistance g₁' g₂' = GearProfile.standardCenterDistance g₁ g₂ :=
    actualCenterDistance_eq_standard h_tol1 h_tol2
  obtain ⟨hL₁, hL₂⟩ := le_radialGap_of_le_L_max h_L h_nom.1 h_nom.2
  rw [h_a_eq]
  exact ⟨radialGap_nonneg_of_tolerance g₁ g₂ g₁' g₂' _ _ L hL₁ (by linarith) h_couple₁,
    radialGap_nonneg_of_tolerance g₂ g₁ g₂' g₁' _ _ L hL₂ (by linarith) h_couple₂⟩

namespace Example

open Example (gear20 gear40 gear20_addendumOffset gear20_dedendumOffset
  L_max_gear20 L_max_gear20_gear40 nominal_meshes_gear20 nominal_meshes_gear20_gear40)

/-- 公差 0.1 mm 以内の実形状（曲線一致、半径偏差 0）。 -/
noncomputable def gear20_actual : GearProfile := gear20
noncomputable def gear40_actual : GearProfile := gear40

theorem within_tolerance_gear20 :
    within_tolerance gear20_actual gear20 0.1 := by
  unfold gear20_actual
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [abs_le]
  · norm_num [abs_le]
  · intro t _ht
    simp only [dist2D_self]
    norm_num

theorem within_tolerance_gear40 :
    within_tolerance gear40_actual gear40 0.1 := by
  unfold gear40_actual
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [abs_le]
  · norm_num [abs_le]
  · intro t _ht
    simp only [dist2D_self]
    norm_num

theorem clearance_coupling_gear20 :
    GearProfile.addendumRadius gear20_actual + GearProfile.dedendumRadius gear20_actual =
      GearProfile.addendumRadius gear20 + GearProfile.dedendumRadius gear20 := rfl

theorem clearance_coupling_gear20_gear40 :
    GearProfile.addendumRadius gear20_actual + GearProfile.dedendumRadius gear40_actual =
      GearProfile.addendumRadius gear20 + GearProfile.dedendumRadius gear40 := rfl

theorem clearance_coupling_gear40_gear20 :
    GearProfile.addendumRadius gear40_actual + GearProfile.dedendumRadius gear20_actual =
      GearProfile.addendumRadius gear40 + GearProfile.dedendumRadius gear20 := rfl

/-- 具体例: 公称歯厚 `s₀ = π m / 2 = π` mm（`m = 2`）。 -/
theorem designToothThickness_gear20 :
    GearProfile.designToothThickness gear20 = Real.pi := by
  unfold GearProfile.designToothThickness GearProfile.nominalToothThickness
    GearProfile.toothThicknessOffset
  simp [gear20]

/-- 具体例: 公差 `L = 0.1` なら設計歯厚の偏差は `≤ 2L = 0.2` mm。 -/
theorem within_tolerance_tooth_thickness_gear20 :
    |GearProfile.designToothThickness gear20_actual - GearProfile.designToothThickness gear20| ≤
      2 * 0.1 :=
  within_tolerance_tooth_thickness_offset_bound within_tolerance_gear20

/-- 具体例: `L = 0.1 ≤ L_max = 0.5` なら公差内で噛み合う。 -/
theorem tolerance_implies_mesh_gear20 :
    Meshes gear20_actual gear20_actual
      (actualCenterDistance gear20_actual gear20_actual) := by
  exact tolerance_implies_mesh gear20 gear20 gear20_actual gear20_actual 0.1
    within_tolerance_gear20 within_tolerance_gear20 (by norm_num)
    (by rw [L_max_gear20]; norm_num) nominal_meshes_gear20 clearance_coupling_gear20
    clearance_coupling_gear20

/-- 具体例: 20×40 ペアも公差 0.1 mm 以内で噛み合う。 -/
theorem tolerance_implies_mesh_gear20_gear40 :
    Meshes gear20_actual gear40_actual
      (actualCenterDistance gear20_actual gear40_actual) := by
  exact tolerance_implies_mesh gear20 gear40 gear20_actual gear40_actual 0.1
    within_tolerance_gear20 within_tolerance_gear40 (by norm_num)
    (by rw [L_max_gear20_gear40]; norm_num) nominal_meshes_gear20_gear40
    clearance_coupling_gear20_gear40 clearance_coupling_gear40_gear20

end Example

end GearMesh2D
