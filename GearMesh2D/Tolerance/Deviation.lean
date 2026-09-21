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
structure within_tolerance (g' g : GearProfile) (L_radial L_profile : ℝ) : Prop where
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
  /-- 設計上の歯厚減少は設計どおり（誤差ではなく設計値）。 -/
  toothThinning_eq : g'.toothThinning = g.toothThinning
  /-- 歯頂半径偏差は半径方向の公差以内。 -/
  addendumOffset_le : |g'.addendumOffset - g.addendumOffset| ≤ L_radial
  /-- 歯底半径偏差は半径方向の公差以内。 -/
  dedendumOffset_le : |g'.dedendumOffset - g.dedendumOffset| ≤ L_radial
  /-- 歯廓曲線の偏差は歯形公差以内。 -/
  curve_le : curveWithinTolerance g'.toothCurve g.toothCurve L_profile

theorem within_tolerance_addendum_bound {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) :
    g'.addendumRadius ≤ g.addendumRadius + Lr := by
  rcases h with ⟨hm, hz, _, hx, hΔ, _, h_a, _, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_a' := abs_le.mp h_a
  unfold GearProfile.addendumRadius
  rw [hm, hx, hΔ, hp]
  linarith [h_a'.2]

theorem within_tolerance_addendum_bound' {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) :
    g.addendumRadius - Lr ≤ g'.addendumRadius := by
  rcases h with ⟨hm, hz, _, hx, hΔ, _, h_a, _, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_a' := abs_le.mp h_a
  unfold GearProfile.addendumRadius
  rw [hm, hx, hΔ, hp]
  linarith [h_a'.1]

theorem within_tolerance_dedendum_bound {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) :
    g.dedendumRadius - Lr ≤ g'.dedendumRadius := by
  rcases h with ⟨hm, hz, _, hx, _, _, _, h_d, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_d' := abs_le.mp h_d
  unfold GearProfile.dedendumRadius
  rw [hm, hx, hp]
  linarith [h_d'.1]

theorem within_tolerance_dedendum_bound' {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) :
    g'.dedendumRadius ≤ g.dedendumRadius + Lr := by
  rcases h with ⟨hm, hz, _, hx, _, _, _, h_d, _⟩
  have hp : GearProfile.pitchRadius g' = GearProfile.pitchRadius g := by
    simp [GearProfile.pitchRadius, hm, hz]
  have h_d' := abs_le.mp h_d
  unfold GearProfile.dedendumRadius
  rw [hm, hx, hp]
  linarith [h_d'.2]

theorem within_tolerance_dedendum_offset_le {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) :
    g'.dedendumOffset ≤ g.dedendumOffset + Lr := by
  rcases h with ⟨_, _, _, _, _, _, _, h_d, _⟩
  linarith [abs_le.mp h_d |>.2]

theorem within_tolerance_module_eq {g' g : GearProfile} {Lr Lp : ℝ}
    (h : within_tolerance g' g Lr Lp) : g'.module = g.module := h.1

/-- 1 歯車のクリアランス寄与 `r_a - depth`（`depth = m (1.25 - x) - δ_d`）。 -/
noncomputable def clearanceContribution (g : GearProfile) : ℝ :=
  GearProfile.addendumRadius g - (g.module * (1.25 - g.profileShift) - g.dedendumOffset)

/-- オフセットが `δ_d = -δ_a` かつノミナル偏差 0 ならクリアランス寄与を保存する。 -/
theorem clearanceContribution_preserved (g : GearProfile) (δ_a δ_d : ℝ)
    (h₀ : g.addendumOffset = 0) (h₁ : g.dedendumOffset = 0)
    (h : δ_d = -δ_a) (h_valid : δ_d - δ_a < g.module * (2.25 - g.addendumShortening)) (h_add) :
    clearanceContribution (g.withShapeOffsets δ_a δ_d h_valid h_add)
      = clearanceContribution g := by
  dsimp [clearanceContribution, GearProfile.withShapeOffsets,
    GearProfile.addendumRadius, GearProfile.pitchRadius]
  simp [h₀, h₁, h]

/-- 2 歯車のクリアランス和（`noTipInterference_of_tolerance` の `h_couple`）。 -/
noncomputable def clearanceSignature (g₁ g₂ : GearProfile) : ℝ :=
  clearanceContribution g₁ + clearanceContribution g₂

theorem clearanceSignature_preserved (g : GearProfile) (δ_a δ_d : ℝ)
    (h₀ : g.addendumOffset = 0) (h₁ : g.dedendumOffset = 0)
    (h : δ_d = -δ_a) (h_valid : δ_d - δ_a < g.module * (2.25 - g.addendumShortening)) (h_add) :
    clearanceSignature (g.withShapeOffsets δ_a δ_d h_valid h_add)
      (g.withShapeOffsets δ_a δ_d h_valid h_add) =
      clearanceSignature g g := by
  simp [clearanceSignature,
    clearanceContribution_preserved g δ_a δ_d h₀ h₁ h h_valid h_add]

/-- 実中心距離（設計パラメータが一致すれば標準中心距離と同じ）。 -/
noncomputable def actualCenterDistance (g₁ g₂ : GearProfile) : ℝ :=
  GearProfile.standardCenterDistance g₁ g₂

theorem actualCenterDistance_eq_standard {g₁ g₁' g₂ g₂' : GearProfile} {Lr₁ Lp₁ Lr₂ Lp₂ : ℝ}
    (h₁ : within_tolerance g₁' g₁ Lr₁ Lp₁) (h₂ : within_tolerance g₂' g₂ Lr₂ Lp₂) :
    actualCenterDistance g₁' g₂' = GearProfile.standardCenterDistance g₁ g₂ := by
  rcases h₁ with ⟨hm₁, hz₁, _, _, _, _, _, _, _⟩
  rcases h₂ with ⟨hm₂, hz₂, _, _, _, _, _, _, _⟩
  unfold actualCenterDistance GearProfile.standardCenterDistance
  simp [hm₁, hz₁, hz₂]

/-! ## 歯厚誤差の上界 -/

/-- 歯廓曲線の偏差が実測歯厚に与える寄与の上界（両フランク各 `(π/2) L`）。

値は `Tolerance/ToothThickness.lean` の `measuredToothThickness_deviation_le` で
幾何から導出したもの。ピッチ円上の交点が距離 `L` 以内で動くとき、周方向の弧長の
ずれは `(π/2) L` 以下（Jordan の不等式）で、左右 2 フランク分を足して `π L`。

半径オフセット `δ_a` / `δ_d` はピッチ円上の歯厚に影響しないので、歯厚の予算は
このひとつだけ。かつてあった `toothThicknessOffsetBudget = 2L` は
`designToothThickness = s₀ + δ_a - δ_d` という簡略モデルに基づくもので、
そのモデルごと削除した。 -/
noncomputable def curveToothThicknessBudget (L : ℝ) : ℝ := Real.pi * L

theorem curveToothThicknessBudget_eq (L : ℝ) :
    curveToothThicknessBudget L = Real.pi * L := rfl

theorem curveToothThicknessBudget_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ curveToothThicknessBudget L := by
  unfold curveToothThicknessBudget
  positivity

/-- **弦が半径以下のときの歯厚予算**（両フランク各 `(π/3) L`）。

`curveToothThicknessBudget` の `π/2` は半円でしか達成されない最悪値で、
`L ≤ r_p` という穏やかな仮定を置けば中心角が `π/3` 以下に制限され、
係数は 1.5 倍改善する（`Tolerance/ToothThickness.lean` の
`arc_le_of_dist_le_of_le_radius`）。歯車では `L_max = m/4` に対し
`r_p = m z / 2` なので `L ≤ r_p` は自明に成り立つ。 -/
noncomputable def curveToothThicknessBudgetTight (L : ℝ) : ℝ := 2 * Real.pi / 3 * L

theorem curveToothThicknessBudgetTight_eq (L : ℝ) :
    curveToothThicknessBudgetTight L = 2 * Real.pi / 3 * L := rfl

theorem curveToothThicknessBudgetTight_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ curveToothThicknessBudgetTight L := by
  unfold curveToothThicknessBudgetTight
  positivity

/-- 締めた予算は元の予算以下（同じ `L` に対して 2/3 倍）。 -/
theorem curveToothThicknessBudgetTight_le {L : ℝ} (hL : 0 ≤ L) :
    curveToothThicknessBudgetTight L ≤ curveToothThicknessBudget L := by
  unfold curveToothThicknessBudgetTight curveToothThicknessBudget
  nlinarith [Real.pi_pos, hL]

end GearMesh2D
