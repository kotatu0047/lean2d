import GearMesh2D.Meshing.RackMesh
import GearMesh2D.Theorems.UndercutMesh

/-!
# ラックとピニオンの具体例

`Meshing/RackMesh.lean` をテストケース `gear20` に適用する。
-/

namespace GearMesh2D

open GearProfile

namespace Example

/-- 具体例: `gear20` とラックの頂隙は `0.25 m = 0.5` mm。 -/
theorem rackRadialGap_gear20 : rackRadialGap gear20 = 0.5 := by
  rw [rackRadialGap_standard gear20 gear20_dedendumOffset]
  norm_num [gear20]

/-- 具体例: 歯車側の頂隙も `0.5` mm。 -/
theorem rackRadialGap'_gear20 : rackRadialGap' gear20 = 0.5 := by
  rw [rackRadialGap'_standard gear20 gear20_addendumOffset (by norm_num [gear20])]
  norm_num [gear20]

/-- **具体例: `gear20` はラックとかみ合う。** -/
theorem rackMeshes_gear20 : RackMeshes gear20 :=
  rackMeshes_standard gear20 gear20_addendumOffset gear20_dedendumOffset
    (by norm_num [gear20])

/-- **具体例: `gear20` とラックのかみあい率は 1 以上**（実際は `≈ 1.77`）。 -/
theorem one_le_rackContactRatio_gear20 : 1 ≤ rackContactRatio gear20 := by
  rw [one_le_rackContactRatio_iff, rackLengthOfAction]
  linarith [basePitch_gear20_le, approachLength_gear20_ge, formPos_gear20_le]

/-- **具体例: ラックとかみ合う `gear20` は、どの回転角でも接触が途切れない。** -/
theorem exists_rack_contact_at_angle_gear20 (θ : ℝ) :
    ∃ k : ℤ, contactPointParam gear20 θ ∈
      contactInterval (basePitch gear20) (rackLengthOfAction gear20) k :=
  exists_rack_contact_at_angle gear20 one_le_rackContactRatio_gear20 θ

end Example

end GearMesh2D
