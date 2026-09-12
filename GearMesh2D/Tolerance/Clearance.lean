import GearMesh2D.Tolerance.Deviation
import GearMesh2D.Meshing.Interference

/-!
# クリアランス保存と `h_couple` の対応

`tolerance_implies_mesh` が要求するのは **各方向** の頂隙の保存で、それは
`r_a + r_d` の保存と同値（`radialGap_coupling_iff`）。

`clearanceSignature` は旧・和形式の条件（`noTipInterference`）に対応する量で、
`clearance_coupling_iff` がその対応を与える。各方向の保存のほうが強い。
-/

namespace GearMesh2D

open GearProfile

/-- **各方向の頂隙の保存は `r_a + r_d` の保存と同値。**

`tolerance_implies_mesh` の `h_couple₁` / `h_couple₂` が何を言っているかの
言い換え。 -/
theorem radialGap_coupling_iff (g₁ g₂ g₁' g₂' : GearProfile) (a : ℝ) :
    radialGap g₁' g₂' a = radialGap g₁ g₂ a ↔
      addendumRadius g₁' + dedendumRadius g₂' = addendumRadius g₁ + dedendumRadius g₂ := by
  unfold radialGap
  constructor <;> intro h <;> linarith

/-- 和形式の結合条件と `clearanceSignature` の対応（旧条件との橋渡し）。 -/
theorem clearance_coupling_iff (g₁ g₂ g₁' g₂' : GearProfile) :
    (addendumRadius g₁' + addendumRadius g₂' - standardDedendumDepth g₁' -
        standardDedendumDepth g₂' =
      addendumRadius g₁ + addendumRadius g₂ - standardDedendumDepth g₁ -
        standardDedendumDepth g₂) ↔
      clearanceSignature g₁' g₂' = clearanceSignature g₁ g₂ := by
  unfold clearanceSignature clearanceContribution standardDedendumDepth
  constructor <;> intro h <;> linarith

end GearMesh2D
