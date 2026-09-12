import GearMesh2D.Meshing.Meshes
import GearMesh2D.Theorems.NominalMesh

/-!
# 接触条件（弱い版）

ピッチ円上での接触・共役条件の簡略モデル（Phase 3）。
-/

namespace GearMesh2D

open GearProfile

/-- ピッチ円が標準中心距離で外接している。 -/
def pitchCirclesTangent (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  a = standardCenterDistance g₁ g₂

/-- 2 歯車の圧力角・基円/ピッチ比が一致する（共役の前提）。 -/
def conjugateInvolutePair (g₁ g₂ : GearProfile) : Prop :=
  g₁.pressureAngle = g₂.pressureAngle ∧
  g₁.baseRadius / g₁.pitchRadius = g₂.baseRadius / g₂.pitchRadius

theorem pitchRadius_ne_zero (g : GearProfile) : pitchRadius g ≠ 0 := by
  unfold pitchRadius
  apply div_ne_zero
  · exact mul_ne_zero (ne_of_gt g.module_pos) (Nat.cast_ne_zero.mpr g.teeth_pos.ne')
  · norm_num

theorem baseRadius_div_pitchRadius (g : GearProfile) :
    baseRadius g / pitchRadius g = Real.cos g.pressureAngle := by
  rw [div_eq_iff (pitchRadius_ne_zero g)]
  unfold baseRadius pitchRadius
  ring

theorem conjugateInvolutePair_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂) :
    conjugateInvolutePair g₁ g₂ := by
  rcases h with ⟨_, _, _, _, _, hα, _⟩
  refine ⟨hα, ?_⟩
  rw [baseRadius_div_pitchRadius g₁, baseRadius_div_pitchRadius g₂, hα]

/-- ピッチ点で接触可能（`Meshes` + ピッチ円外接 + 共役ペア）。 -/
def pitchPointContact (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  Meshes g₁ g₂ a ∧ pitchCirclesTangent g₁ g₂ a ∧ conjugateInvolutePair g₁ g₂

theorem pitchPointContact_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    pitchPointContact g₁ g₂ (standardCenterDistance g₁ g₂) := by
  refine ⟨nominal_meshes g₁ g₂ h h₁ h₂ h₃ h₄, rfl, conjugateInvolutePair_standard g₁ g₂ h⟩

end GearMesh2D
