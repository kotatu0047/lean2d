import GearMesh2D.Geometry.GearProfile
import Mathlib.Algebra.Order.Ring.Abs

/-!
# 公差モデル

ノミナル形状と実形状の法線方向偏差の上界。
-/

namespace GearMesh2D

/-- 実プロファイル `g'` がノミナル `g` の公差 `L` 以内にある。

設計パラメータ（`m, z, α, x, Δy`）は一致し、形状偏差と曲線偏差が `L` 以内。
-/
structure within_tolerance (g' g : GearProfile) (L : ℝ) : Prop where
  /-- モジュールは設計どおり。 -/
  module_eq : g'.module = g.module
  /-- 歯数は設計どおり。 -/
  teeth_eq : g'.teeth = g.teeth
  /-- 圧力角は設計どおり。 -/
  pressureAngle_eq : g'.pressureAngle = g.pressureAngle
  /-- 歯切り量係数は設計どおり。 -/
  profileShift_eq : g'.profileShift = g.profileShift
  /-- 歯末のたけ減少係数は設計どおり。 -/
  addendumShortening_eq : g'.addendumShortening = g.addendumShortening
  /-- 歯頂半径偏差は公差以内。 -/
  addendumOffset_le : |g'.addendumOffset - g.addendumOffset| ≤ L
  /-- 歯底半径偏差は公差以内。 -/
  dedendumOffset_le : |g'.dedendumOffset - g.dedendumOffset| ≤ L
  /-- 歯廓曲線の偏差は公差以内。 -/
  curve_le : curveWithinTolerance g'.toothCurve g.toothCurve L

theorem within_tolerance_addendum_bound {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    g'.addendumRadius ≤ g.addendumRadius + L := by
  rcases h with ⟨hm, hz, _, hx, hΔ, h_a, _, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_a' := abs_le.mp h_a
  unfold GearProfile.addendumRadius
  rw [hm, hx, hΔ, hp]
  linarith [h_a'.2]

theorem within_tolerance_addendum_bound' {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    g.addendumRadius - L ≤ g'.addendumRadius := by
  rcases h with ⟨hm, hz, _, hx, hΔ, h_a, _, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_a' := abs_le.mp h_a
  unfold GearProfile.addendumRadius
  rw [hm, hx, hΔ, hp]
  linarith [h_a'.1]

theorem within_tolerance_dedendum_bound {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    g.dedendumRadius - L ≤ g'.dedendumRadius := by
  rcases h with ⟨hm, hz, _, hx, _, _, h_d, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_d' := abs_le.mp h_d
  unfold GearProfile.dedendumRadius
  rw [hm, hx, hp]
  linarith [h_d'.1]

theorem within_tolerance_dedendum_bound' {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    g'.dedendumRadius ≤ g.dedendumRadius + L := by
  rcases h with ⟨hm, hz, _, hx, _, _, h_d, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_d' := abs_le.mp h_d
  unfold GearProfile.dedendumRadius
  rw [hm, hx, hp]
  linarith [h_d'.2]

theorem within_tolerance_dedendum_offset_le {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    g'.dedendumOffset ≤ g.dedendumOffset + L := by
  rcases h with ⟨_, _, _, _, _, _, h_d, _⟩
  linarith [abs_le.mp h_d |>.2]

theorem within_tolerance_module_eq {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) : g'.module = g.module := h.1

/-- 1 歯車のクリアランス寄与 `r_a - depth`（`depth = m (1.25 - x) - δ_d`）。 -/
noncomputable def clearanceContribution (g : GearProfile) : ℝ :=
  GearProfile.addendumRadius g - (g.module * (1.25 - g.profileShift) - g.dedendumOffset)

/-- オフセットが `δ_d = -δ_a` かつノミナル偏差 0 ならクリアランス寄与を保存する。 -/
theorem clearanceContribution_preserved (g : GearProfile) (δ_a δ_d : ℝ)
    (h₀ : g.addendumOffset = 0) (h₁ : g.dedendumOffset = 0)
    (h : δ_d = -δ_a) (h_valid : δ_d - δ_a < g.module * (2.25 - g.addendumShortening)) :
    clearanceContribution (g.withShapeOffsets δ_a δ_d h_valid) = clearanceContribution g := by
  dsimp [clearanceContribution, GearProfile.withShapeOffsets,
    GearProfile.addendumRadius, GearProfile.pitchRadius]
  simp [h₀, h₁, h]

/-- 2 歯車のクリアランス和（`noTipInterference_of_tolerance` の `h_couple`）。 -/
noncomputable def clearanceSignature (g₁ g₂ : GearProfile) : ℝ :=
  clearanceContribution g₁ + clearanceContribution g₂

theorem clearanceSignature_preserved (g : GearProfile) (δ_a δ_d : ℝ)
    (h₀ : g.addendumOffset = 0) (h₁ : g.dedendumOffset = 0)
    (h : δ_d = -δ_a) (h_valid : δ_d - δ_a < g.module * (2.25 - g.addendumShortening)) :
    clearanceSignature (g.withShapeOffsets δ_a δ_d h_valid)
      (g.withShapeOffsets δ_a δ_d h_valid) =
      clearanceSignature g g := by
  simp [clearanceSignature, clearanceContribution_preserved g δ_a δ_d h₀ h₁ h h_valid]

/-- 公差から導かれる中心距離の許容幅（両歯車の偏差の和）。 -/
noncomputable def centerDistanceToleranceBudget (L₁ L₂ : ℝ) : ℝ :=
  L₁ + L₂

/-- 実中心距離（設計パラメータが一致すれば標準中心距離と同じ）。 -/
noncomputable def actualCenterDistance (g₁ g₂ : GearProfile) : ℝ :=
  GearProfile.standardCenterDistance g₁ g₂

theorem actualCenterDistance_eq_standard {g₁ g₁' g₂ g₂' : GearProfile} {L : ℝ}
    (h₁ : within_tolerance g₁' g₁ L) (h₂ : within_tolerance g₂' g₂ L) :
    actualCenterDistance g₁' g₂' = GearProfile.standardCenterDistance g₁ g₂ := by
  rcases h₁ with ⟨hm₁, hz₁, _, _, _, _, _, _⟩
  rcases h₂ with ⟨hm₂, hz₂, _, _, _, _, _, _⟩
  unfold actualCenterDistance GearProfile.standardCenterDistance
  simp [hm₁, hz₁, hz₂]

/-! ## 歯厚誤差の上界 -/

/-- 半径オフセット公差が歯厚に与える上界 `|Δδ_a| + |Δδ_d| ≤ 2L`。 -/
noncomputable def toothThicknessOffsetBudget (L : ℝ) : ℝ := 2 * L

/-- 歯廓曲線の偏差が実測歯厚に与える寄与の上界（両フランク各 `(π/2) L`）。

値は `Tolerance/ToothThickness.lean` の `measuredToothThickness_deviation_le` で
幾何から導出したもの。ピッチ円上の交点が距離 `L` 以内で動くとき、周方向の弧長の
ずれは `(π/2) L` 以下（Jordan の不等式）で、左右 2 フランク分を足して `π L`。 -/
noncomputable def curveToothThicknessBudget (L : ℝ) : ℝ := Real.pi * L

/-- オフセット + 曲線の合成歯厚誤差上界 `(2 + π) L`。 -/
noncomputable def toothThicknessTotalBudget (L : ℝ) : ℝ :=
  toothThicknessOffsetBudget L + curveToothThicknessBudget L

theorem toothThicknessOffsetBudget_eq (L : ℝ) :
    toothThicknessOffsetBudget L = 2 * L := rfl

theorem curveToothThicknessBudget_eq (L : ℝ) :
    curveToothThicknessBudget L = Real.pi * L := rfl

theorem toothThicknessTotalBudget_eq (L : ℝ) :
    toothThicknessTotalBudget L = (2 + Real.pi) * L := by
  unfold toothThicknessTotalBudget toothThicknessOffsetBudget curveToothThicknessBudget
  ring

theorem within_tolerance_tooth_thickness_offset_bound {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    |GearProfile.designToothThickness g' - GearProfile.designToothThickness g| ≤
      toothThicknessOffsetBudget L := by
  rcases h with ⟨hm, _, _, _, _, h_a, h_d, _⟩
  have h_eq : g'.designToothThickness - g.designToothThickness =
      g'.addendumOffset - g.addendumOffset - (g'.dedendumOffset - g.dedendumOffset) := by
    rw [GearProfile.designToothThickness_eq, GearProfile.designToothThickness_eq]
    unfold GearProfile.nominalToothThickness
    rw [hm]
    ring
  rw [h_eq, toothThicknessOffsetBudget_eq, two_mul]
  set A := g'.addendumOffset - g.addendumOffset
  set B := g'.dedendumOffset - g.dedendumOffset
  have h_tri : |A - B| ≤ |A| + |B| := by
    calc
      |A - B| = |A + -B| := by rw [sub_eq_add_neg]
      _ ≤ |A| + |-B| := abs_add_le A (-B)
      _ = |A| + |B| := by rw [abs_neg]
  simpa [A, B] using h_tri.trans (add_le_add h_a h_d)

theorem within_tolerance_design_tooth_thickness_le {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    GearProfile.designToothThickness g' ≤
      GearProfile.designToothThickness g + toothThicknessOffsetBudget L := by
  have := within_tolerance_tooth_thickness_offset_bound h
  linarith [abs_le.mp this |>.2]

theorem within_tolerance_design_tooth_thickness_ge {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    GearProfile.designToothThickness g - toothThicknessOffsetBudget L ≤
      GearProfile.designToothThickness g' := by
  have := within_tolerance_tooth_thickness_offset_bound h
  linarith [abs_le.mp this |>.1]

theorem within_tolerance_tooth_thickness_total_bound {g' g : GearProfile} {L : ℝ}
    (h : within_tolerance g' g L) :
    |GearProfile.designToothThickness g' - GearProfile.designToothThickness g| +
        curveToothThicknessBudget L ≤
      toothThicknessTotalBudget L := by
  have h_offset := within_tolerance_tooth_thickness_offset_bound h
  dsimp [toothThicknessTotalBudget, toothThicknessOffsetBudget, curveToothThicknessBudget]
  dsimp [toothThicknessOffsetBudget] at h_offset
  linarith [h_offset]

theorem curveToothThicknessBudget_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ curveToothThicknessBudget L := by
  unfold curveToothThicknessBudget
  positivity

end GearMesh2D
