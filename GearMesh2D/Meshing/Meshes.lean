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
`a₀ = m (z₁ + z₂) / 2` と厳密に一致し（`workingCenterDistance_eq_standard`）、
歯末のたけ減少 `Δy` も不要になる。`x₁ + x₂ ≠ 0` の角度転位は
`Theorems/AngleShiftMesh.lean` で別途扱う。 -/
structure standard_design (g₁ g₂ : GearProfile) : Prop where
  /-- 歯車 1 のモジュールは正。 -/
  module_pos₁ : 0 < g₁.module
  /-- 歯車 2 のモジュールは正。 -/
  module_pos₂ : 0 < g₂.module
  /-- 同一モジュール。 -/
  module_eq : g₁.module = g₂.module
  /-- 歯車 1 は切下げ限界以上の歯数。 -/
  teeth₁ : 17 ≤ g₁.teeth
  /-- 歯車 2 は切下げ限界以上の歯数。 -/
  teeth₂ : 17 ≤ g₂.teeth
  /-- 同一圧力角。 -/
  pressureAngle_eq : g₁.pressureAngle = g₂.pressureAngle
  /-- 転位量の和は 0。 -/
  profileShift_sum : g₁.profileShift + g₂.profileShift = 0
  /-- 歯車 1 に歯末のたけ減少はない。 -/
  addendumShortening₁ : g₁.addendumShortening = 0
  /-- 歯車 2 に歯末のたけ減少はない。 -/
  addendumShortening₂ : g₂.addendumShortening = 0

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
