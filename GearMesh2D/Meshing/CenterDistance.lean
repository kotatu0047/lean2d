import GearMesh2D.Tolerance.Deviation

/-!
# 中心距離条件

実中心距離が許容範囲内にあることの定義。
-/

namespace GearMesh2D

/-- 中心距離 `a` が許容範囲 `[bounds.aMin, bounds.aMax]` 内にある。 -/
def centerDistanceInRange (a : ℝ) (bounds : GearProfile.CenterDistanceBounds) : Prop :=
  bounds.aMin ≤ a ∧ a ≤ bounds.aMax

/-- 標準中心距離は常に標準許容範囲（公差 0）内にある。 -/
theorem standard_center_distance_in_range (g₁ g₂ : GearProfile) :
    centerDistanceInRange (GearProfile.standardCenterDistance g₁ g₂)
      (GearProfile.standardCenterDistanceBounds g₁ g₂ 0 (by norm_num)) := by
  constructor <;>
    simp [GearProfile.standardCenterDistanceBounds, GearProfile.standardCenterDistance]

end GearMesh2D
