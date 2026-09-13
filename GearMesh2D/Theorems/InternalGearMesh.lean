import GearMesh2D.Meshing.InternalMesh
import GearMesh2D.Theorems.NominalMesh

/-!
# 内歯車の具体例

`gear20` をピニオン、`gear40` を内歯車（リングギヤ）として組んだ例。
中心距離は `m (z₂ - z₁)/2 = 20` mm、頂隙は両方向とも `0.25 m = 0.5` mm。
-/

namespace GearMesh2D

open GearProfile

namespace Example

/-- 具体例: 内歯ペアの中心距離は `20` mm（外歯ペアの `60` mm と対照的）。 -/
theorem internalCenterDistance_gear20_gear40 :
    internalCenterDistance gear20 gear40 = 20 := by
  norm_num [internalCenterDistance, gear20, gear40]

/-- 具体例: ピニオン歯先側の頂隙は `0.5` mm。 -/
theorem internalRadialGap_gear20_gear40 :
    internalRadialGap gear20 gear40 (internalCenterDistance gear20 gear40) = 0.5 := by
  rw [internalRadialGap_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl
    gear20_addendumOffset gear40_dedendumOffset]
  norm_num [gear20]

/-- 具体例: 内歯車歯先側の頂隙も `0.5` mm。 -/
theorem internalRadialGap'_gear20_gear40 :
    internalRadialGap' gear20 gear40 (internalCenterDistance gear20 gear40) = 0.5 := by
  rw [internalRadialGap'_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl
    gear40_addendumOffset gear20_dedendumOffset]
  norm_num [gear20]

/-- **具体例: 20 歯ピニオンと 40 歯の内歯車はかみ合う。** -/
theorem internalMeshes_gear20_gear40 :
    InternalMeshes gear20 gear40 (internalCenterDistance gear20 gear40) :=
  internalMeshes_standard gear20 gear40 rfl (by norm_num [gear20, gear40]) rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

/-- **具体例: 内歯ペアも領域レベルで非干渉。** -/
theorem internal_noCoreOverlap_gear20_gear40 (c₁ c₂ : Point2D)
    (hdist : dist c₁ c₂ = internalCenterDistance gear20 gear40) :
    Disjoint (tipEnvelope gear20 c₁) (internalRootRegion gear40 c₂) ∧
      Disjoint (rootCore gear20 c₁) (internalTipRegion gear40 c₂) :=
  internal_noCoreOverlap_standard gear20 gear40 c₁ c₂ rfl (by norm_num [gear20, gear40])
    rfl rfl gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset
    gear40_dedendumOffset hdist

end Example

end GearMesh2D
