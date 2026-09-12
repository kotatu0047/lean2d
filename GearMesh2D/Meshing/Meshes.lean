import GearMesh2D.Meshing.CenterDistance
import GearMesh2D.Meshing.Interference

/-!
# 噛み合い述語 `Meshes`

マイルストーン 1: 中心距離条件 + 非干渉条件。
-/

namespace GearMesh2D

/-- 標準設計パラメータが有効範囲内にある。 -/
def standard_design (g₁ g₂ : GearProfile) : Prop :=
  0 < g₁.module ∧ 0 < g₂.module ∧
  g₁.module = g₂.module ∧
  17 ≤ g₁.teeth ∧ 17 ≤ g₂.teeth ∧
  g₁.pressureAngle = g₂.pressureAngle

/-- 2 歯車が中心距離 `a` で噛み合う（プロトタイプ版）。 -/
def Meshes (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  centerDistanceInRange a (GearProfile.standardCenterDistanceBounds g₁ g₂ 0 (by norm_num)) ∧
  noTipInterference g₁ g₂ a

/-- 公差付きプロファイルが中心距離 `a` で噛み合う。 -/
def MeshesWithTolerance (g₁ g₂ : GearProfile) (a : ℝ) (δ : ℝ) (hδ : 0 ≤ δ) : Prop :=
  centerDistanceInRange a (GearProfile.standardCenterDistanceBounds g₁ g₂ δ hδ) ∧
  noTipInterference g₁ g₂ a

theorem Meshes_iff_MeshesWithTolerance_zero (g₁ g₂ : GearProfile) (a : ℝ) :
    Meshes g₁ g₂ a ↔ MeshesWithTolerance g₁ g₂ a 0 (by norm_num) := by
  simp [Meshes, MeshesWithTolerance, GearProfile.standardCenterDistanceBounds]

end GearMesh2D
