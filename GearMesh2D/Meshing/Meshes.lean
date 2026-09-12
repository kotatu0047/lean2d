import GearMesh2D.Meshing.CenterDistance
import GearMesh2D.Meshing.Interference

/-!
# 噛み合い述語 `Meshes`

マイルストーン 1: 中心距離条件 + 非干渉条件。
-/

namespace GearMesh2D

/-- 標準設計パラメータが有効範囲内にある。

歯切り量については **転位量の和が 0**（標準歯 `x₁ = x₂ = 0` または高さ転位
`x₂ = -x₁`）に限定する。この場合に限り作用中心距離が標準中心距離
`a₀ = m (z₁ + z₂) / 2` と厳密に一致し、噛み合い条件をそのまま適用できる。
`x₁ + x₂ ≠ 0` の一般の転位歯車では作用圧力角を involute 関数の逆解で
求める必要があり、本プロトタイプでは扱わない。 -/
def standard_design (g₁ g₂ : GearProfile) : Prop :=
  0 < g₁.module ∧ 0 < g₂.module ∧
  g₁.module = g₂.module ∧
  17 ≤ g₁.teeth ∧ 17 ≤ g₂.teeth ∧
  g₁.pressureAngle = g₂.pressureAngle ∧
  g₁.profileShift + g₂.profileShift = 0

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
