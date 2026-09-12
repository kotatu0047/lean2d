import GearMesh2D.Meshing.Contact

/-!
# 伝達比条件

剛体回転モデル上の角速度比（Phase 3）。
-/

namespace GearMesh2D

open GearProfile

/-- 歯数比 `z₁ : z₂` から得られる角速度比 `|ω₁| / |ω₂| = z₂ / z₁`。 -/
noncomputable def angularVelocityRatio (g₁ g₂ : GearProfile) : ℝ :=
  (g₂.teeth : ℝ) / (g₁.teeth : ℝ)

/-- ピッチ円上の線速度一致: `ω₁ r_{p1} = - ω₂ r_{p2}` の絶対値比。 -/
theorem angularVelocityRatio_eq_pitch_radius_ratio (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module) :
    angularVelocityRatio g₁ g₂ = pitchRadius g₂ / pitchRadius g₁ := by
  rw [eq_comm, div_eq_iff (pitchRadius_ne_zero g₁)]
  unfold angularVelocityRatio pitchRadius
  rw [hm]
  field_simp [Nat.cast_ne_zero.mpr g₁.teeth_pos.ne', Nat.cast_ne_zero.mpr g₂.teeth_pos.ne']

/-- 同一モジュールのペアでは角速度比 = 歯数比。 -/
theorem angularVelocityRatio_eq_teeth_ratio (g₁ g₂ : GearProfile)
    (_hm : g₁.module = g₂.module) :
    angularVelocityRatio g₁ g₂ = (g₂.teeth : ℝ) / (g₁.teeth : ℝ) := by
  unfold angularVelocityRatio
  rfl

/-- ピッチ点接触かつ標準設計なら、設計通りの伝達比が成り立つ。 -/
def correctTransmission (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  pitchPointContact g₁ g₂ a ∧
  angularVelocityRatio g₁ g₂ = (g₂.teeth : ℝ) / (g₁.teeth : ℝ)

theorem correctTransmission_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂) := by
  constructor
  · exact pitchPointContact_standard g₁ g₂ h h₁ h₂ h₃ h₄
  · unfold angularVelocityRatio
    rfl

end GearMesh2D
