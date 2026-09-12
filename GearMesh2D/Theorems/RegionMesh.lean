import GearMesh2D.Meshing.Region
import GearMesh2D.Theorems.ClosedToothMesh

/-!
# 領域レベルの非干渉（具体例）

`Meshing/Region.lean` の領域レベル非干渉を `gear20` / `gear40` に適用する。

半径の不等式（`noTipInterference`）ではなく、構成した全歯外郭が相手の芯と
**点集合として交わらない** ことを示す。
-/

namespace GearMesh2D

open GearProfile RigidTransform

namespace Example

/-! ## 半径の具体値 -/

/-- `gear20` の歯底円半径は `20 - 2.5 = 17.5` mm。 -/
theorem dedendumRadius_gear20 : dedendumRadius gear20 = 17.5 := by
  simp [dedendumRadius, pitchRadius, gear20]
  norm_num

/-- `gear40` の歯底円半径は `40 - 2.5 = 37.5` mm。 -/
theorem dedendumRadius_gear40 : dedendumRadius gear40 = 37.5 := by
  simp [dedendumRadius, pitchRadius, gear40]
  norm_num

/-- `gear20` の歯頂円半径は `20 + 2 = 22` mm。 -/
theorem addendumRadius_gear20 : addendumRadius gear20 = 22 := by
  simp [addendumRadius, pitchRadius, gear20]
  norm_num

theorem dedendumRadius_gear20_nonneg : 0 ≤ dedendumRadius gear20 := by
  rw [dedendumRadius_gear20]; norm_num

theorem dedendumRadius_gear40_nonneg : 0 ≤ dedendumRadius gear40 := by
  rw [dedendumRadius_gear40]; norm_num

/-- `gear20` では歯底円が基円の内側（`17.5 ≤ 20 cos 20° ≈ 18.79`）。 -/
theorem dedendumRadius_le_baseRadius_gear20 :
    dedendumRadius gear20 ≤ baseRadius gear20 := by
  rw [dedendumRadius_gear20]
  have h := cos_pressureAngle20_ge_fifteen_sixteenths
  simp only [baseRadius, pitchRadius, gear20]
  norm_num
  linarith

/-- `gear40` では歯底円が基円の内側（`37.5 ≤ 40 cos 20° ≈ 37.59`）。 -/
theorem dedendumRadius_le_baseRadius_gear40 :
    dedendumRadius gear40 ≤ baseRadius gear40 := by
  rw [dedendumRadius_gear40]
  have h := cos_pressureAngle20_ge_fifteen_sixteenths
  simp only [baseRadius, pitchRadius, gear40]
  norm_num
  linarith

/-! ## 歯廓の半径範囲 -/

/-- 具体例: `gear20` の 1 歯分歯廓は歯頂円 `r_a = 22` mm の内側。 -/
theorem closedTooth_norm_le_gear20 {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    ‖(closedToothCurve gear20).γ s‖ ≤ 22 := by
  rw [← addendumRadius_gear20]
  exact closedTooth_norm_le gear20 closedToothHypotheses_gear20
    dedendumRadius_gear20_nonneg hs0 hs4

/-- 具体例: `gear20` の 1 歯分歯廓は歯底円 `r_d = 17.5` mm の外側。 -/
theorem closedTooth_norm_ge_gear20 {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    (17.5 : ℝ) ≤ ‖(closedToothCurve gear20).γ s‖ := by
  rw [← dedendumRadius_gear20]
  exact closedTooth_norm_ge gear20 closedToothHypotheses_gear20
    dedendumRadius_gear20_nonneg dedendumRadius_le_baseRadius_gear20 hs0 hs4

/-- 具体例: `gear40` の 1 歯分歯廓も歯底円と歯頂円の間に収まる。 -/
theorem closedTooth_norm_ge_gear40 {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    (37.5 : ℝ) ≤ ‖(closedToothCurve gear40).γ s‖ := by
  rw [← dedendumRadius_gear40]
  exact closedTooth_norm_ge gear40 closedToothHypotheses_gear40
    dedendumRadius_gear40_nonneg dedendumRadius_le_baseRadius_gear40 hs0 hs4

/-! ## 領域レベルの非干渉 -/

/-- 具体例: `gear20` の全歯外郭は歯頂包絡 `‖p‖ ≤ 22` に含まれる。 -/
theorem fullGearOutline_subset_tipEnvelope_gear20 :
    (fullGearOutlineCurve gear20).image ⊆ tipEnvelope gear20 origin :=
  fullGearOutline_image_subset_tipEnvelope gear20 closedToothHypotheses_gear20
    dedendumRadius_gear20_nonneg

/-- **具体例: 標準中心距離 60 mm に置いた 20×40 ペアでは、`gear20` の全歯外郭が
`gear40` の芯と交わらない。** 頂隙は `0.25 m = 0.5` mm。 -/
theorem fullGearOutline_disjoint_rootCore_gear20_gear40 (c₂ : Point2D)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance gear20 gear40) :
    Disjoint (fullGearOutlineCurve gear20).image (rootCore gear40 c₂) :=
  fullGearOutline_disjoint_rootCore gear20 gear40 c₂ closedToothHypotheses_gear20
    dedendumRadius_gear20_nonneg rfl (by norm_num [gear20, gear40]) rfl
    gear20_addendumOffset gear40_dedendumOffset hdist

/-- 具体例: 逆向き（`gear40` の外郭と `gear20` の芯）も交わらない。 -/
theorem fullGearOutline_disjoint_rootCore_gear40_gear20 (c₂ : Point2D)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance gear40 gear20) :
    Disjoint (fullGearOutlineCurve gear40).image (rootCore gear20 c₂) :=
  fullGearOutline_disjoint_rootCore gear40 gear20 c₂ closedToothHypotheses_gear40
    dedendumRadius_gear40_nonneg rfl (by norm_num [gear20, gear40]) rfl
    gear40_addendumOffset gear20_dedendumOffset hdist

/-- 具体例: 標準の 20×40 ペアは標準中心距離で `MeshesAt` を満たす。

角度転位の `meshesAt_x03` と同じ述語で述べられる。 -/
theorem meshesAt_gear20_gear40 :
    MeshesAt gear20 gear40 (standardCenterDistance gear20 gear40) :=
  meshesAt_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

/-- 具体例: 20×40 ペアの頂隙は `0.25 m = 0.5` mm。 -/
theorem radialGap_gear20_gear40 :
    radialGap gear20 gear40 (standardCenterDistance gear20 gear40) = 0.5 := by
  rw [radialGap_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl
    gear20_addendumOffset gear40_dedendumOffset]
  norm_num [gear20]

end Example

end GearMesh2D
