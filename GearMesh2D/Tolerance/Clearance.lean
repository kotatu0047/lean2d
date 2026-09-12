import GearMesh2D.Tolerance.Deviation
import GearMesh2D.Meshing.Interference

/-!
# クリアランス保存と `h_couple` の対応
-/

namespace GearMesh2D

open GearProfile

theorem clearance_coupling_iff (g₁ g₂ g₁' g₂' : GearProfile) :
    (addendumRadius g₁' + addendumRadius g₂' - standardDedendumDepth g₁' -
        standardDedendumDepth g₂' =
      addendumRadius g₁ + addendumRadius g₂ - standardDedendumDepth g₁ -
        standardDedendumDepth g₂) ↔
      clearanceSignature g₁' g₂' = clearanceSignature g₁ g₂ := by
  unfold clearanceSignature clearanceContribution standardDedendumDepth
  constructor <;> intro h <;> linarith

end GearMesh2D
