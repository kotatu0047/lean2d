import GearMesh2D.Basic.Real

/-!
# SE(2) 剛体変換

2 次元平面内の回転と平行移動。
-/

namespace GearMesh2D

/-- 2 次元剛体変換（回転 + 平行移動）。 -/
structure RigidTransform where
  /-- 回転角 [rad]。 -/
  θ : ℝ
  /-- 平行移動ベクトル。 -/
  translation : Point2D

namespace RigidTransform

variable (T : RigidTransform)

/-- 点 `p` に剛体変換を適用する。 -/
noncomputable def apply (p : Point2D) : Point2D :=
  mkPoint
    (Real.cos T.θ * p 0 - Real.sin T.θ * p 1 + T.translation 0)
    (Real.sin T.θ * p 0 + Real.cos T.θ * p 1 + T.translation 1)

/-- 原点。 -/
noncomputable def origin : Point2D := mkPoint 0 0

/-- 恒等変換。 -/
noncomputable def identity : RigidTransform :=
  { θ := 0, translation := origin }

theorem identity_apply (p : Point2D) : identity.apply p = p := by
  ext i
  fin_cases i <;> simp [apply, identity, origin, mkPoint, Real.cos_zero, Real.sin_zero]

/-- 回転のみの変換。 -/
noncomputable def rotation (θ : ℝ) : RigidTransform :=
  { θ := θ, translation := origin }

theorem rotation_zero_apply (p : Point2D) : (rotation 0).apply p = p := by
  ext i
  fin_cases i <;> simp [rotation, apply, Real.cos_zero, Real.sin_zero, origin, mkPoint]

/-- 平行移動のみの変換。 -/
noncomputable def translate (v : Point2D) : RigidTransform :=
  { θ := 0, translation := v }

end RigidTransform

end GearMesh2D
