import GearMesh2D.Geometry.ClosedTooth
import GearMesh2D.Theorems.NominalMesh
import GearMesh2D.Geometry.PitchCrossing

/-!
# 閉曲線歯廓の具体例
-/

namespace GearMesh2D

namespace Example

open Example (gear20 gear40)

/-- `gear20` の 1 歯分閉曲線は閉じている。 -/
theorem closedTooth_is_closed_gear20 :
    (GearProfile.closedToothCurve gear20).γ 4 =
      (GearProfile.closedToothCurve gear20).γ 0 :=
  closedTooth_is_closed gear20

/-- `gear20` の全歯外郭は `z = 20` 歯分のパラメータ域を持つ。 -/
theorem fullGearOutline_domain_gear20 :
    (GearProfile.fullGearOutlineCurve gear20).tMin = 0 ∧
      (GearProfile.fullGearOutlineCurve gear20).tMax = 20 := by
  simp [GearProfile.fullGearOutlineCurve, gear20]

/-- 歯 0 の回転は恒等変換。 -/
theorem rotated_tooth_zero_gear20 (s : ℝ) :
    GearProfile.rotatedClosedToothPoint gear20 0 s =
      (GearProfile.closedToothCurve gear20).γ s := by
  unfold GearProfile.rotatedClosedToothPoint RigidTransform.rotation RigidTransform.apply
  ext i
  fin_cases i <;> simp [gear20, Real.cos_zero, Real.sin_zero, RigidTransform.origin, mkPoint]

theorem closedTooth_is_closed_gear40 :
    (GearProfile.closedToothCurve gear40).γ 4 =
      (GearProfile.closedToothCurve gear40).γ 0 :=
  closedTooth_is_closed gear40

/-- `gear20` の閉曲線歯廓仮定。 -/
theorem closedToothHypotheses_gear20 : ClosedToothHypotheses gear20 :=
  ClosedToothHypotheses.of_standard gear20 gear20_addendumOffset (by norm_num [gear20])
    cos_pressureAngle20_ge_three_quarters (by norm_num [gear20]) (by norm_num [gear20])
    (by norm_num [gear20])

/-- `gear20` の右フランクと歯頂アークは C⁰ で接続する。 -/
theorem closedTooth_join_at_one_gear20 :
    (GearProfile.closedToothCurve gear20).γ 1 = GearProfile.addendumArcγ gear20 0 :=
  closedTooth_join_at_one gear20 closedToothHypotheses_gear20

/-- `gear20` の歯頂アークと左フランクは C⁰ で接続する。 -/
theorem addendum_left_flank_join_gear20 :
    GearProfile.addendumArcγ gear20 1 = GearProfile.leftFlankγ gear20 0 :=
  addendum_left_flank_join gear20 closedToothHypotheses_gear20

/-- `gear20` の左フランクと歯底溝アークは C⁰ で接続する。 -/
theorem left_flank_root_gap_join_gear20 :
    GearProfile.leftFlankγ gear20 1 = GearProfile.rootGapArcγ gear20 0 :=
  left_flank_root_gap_join gear20

/-- `gear20` の歯底溝アークと右フランク根元は C⁰ で接続する。 -/
theorem root_gap_right_flank_join_gear20 :
    GearProfile.rootGapArcγ gear20 1 = GearProfile.rightFlankγ gear20 0 :=
  root_gap_right_flank_join gear20

/-- `gear20` の閉曲線区間 2/3 接続点（左フランク → 歯底溝アーク）。 -/
theorem closedTooth_join_at_three_gear20 :
    GearProfile.leftFlankγ gear20 1 = GearProfile.rootGapArcγ gear20 0 :=
  closedTooth_join_at_three gear20

/-- `gear20` の右フランク内（半径区間 ↔ involute）接続点。 -/
theorem right_flank_radial_involute_join_gear20 :
    GearProfile.rightFlankγ gear20 (1 / 5) =
      rotatePoint (toothHalfAngle gear20)
        (involutePoint (GearProfile.baseRadius gear20) 0) :=
  right_flank_radial_involute_join gear20

/-- `gear40` の全歯外郭は `z = 40` 歯分のパラメータ域を持つ。 -/
theorem fullGearOutline_domain_gear40 :
    (GearProfile.fullGearOutlineCurve gear40).tMin = 0 ∧
      (GearProfile.fullGearOutlineCurve gear40).tMax = 40 := by
  simp [GearProfile.fullGearOutlineCurve, gear40]

/-- `gear40` の閉曲線歯廓仮定。 -/
theorem closedToothHypotheses_gear40 : ClosedToothHypotheses gear40 :=
  ClosedToothHypotheses.of_standard gear40 gear40_addendumOffset (by norm_num [gear40])
    cos_pressureAngle20_ge_three_quarters (by norm_num [gear40]) (by norm_num [gear40])
    (by norm_num [gear40])

/-- `gear40` の右フランクと歯頂アークは C⁰ で接続する。 -/
theorem closedTooth_join_at_one_gear40 :
    (GearProfile.closedToothCurve gear40).γ 1 = GearProfile.addendumArcγ gear40 0 :=
  closedTooth_join_at_one gear40 closedToothHypotheses_gear40

/-- `gear40` の歯頂アークと左フランクは C⁰ で接続する。 -/
theorem addendum_left_flank_join_gear40 :
    GearProfile.addendumArcγ gear40 1 = GearProfile.leftFlankγ gear40 0 :=
  addendum_left_flank_join gear40 closedToothHypotheses_gear40

/-- `gear40` の左フランクと歯底溝アークは C⁰ で接続する。 -/
theorem left_flank_root_gap_join_gear40 :
    GearProfile.leftFlankγ gear40 1 = GearProfile.rootGapArcγ gear40 0 :=
  left_flank_root_gap_join gear40

/-- `gear40` の歯底溝アークと右フランク根元は C⁰ で接続する。 -/
theorem root_gap_right_flank_join_gear40 :
    GearProfile.rootGapArcγ gear40 1 = GearProfile.rightFlankγ gear40 0 :=
  root_gap_right_flank_join gear40

/-- `gear40` の右フランク内（半径区間 ↔ involute）接続点。 -/
theorem right_flank_radial_involute_join_gear40 :
    GearProfile.rightFlankγ gear40 (1 / 5) =
      rotatePoint (toothHalfAngle gear40)
        (involutePoint (GearProfile.baseRadius gear40) 0) :=
  right_flank_radial_involute_join gear40

/-! ## ピッチ円上の歯厚 -/

/-- 具体例: `gear20` の基円上の半歯角は `π/40 + inv(π/9)`。 -/
theorem toothHalfAngle_gear20 :
    toothHalfAngle gear20 = Real.pi / 40 + involuteFunction pressureAngle20 := by
  rw [toothHalfAngle_of_profileShift_zero gear20 rfl rfl]
  norm_num [gear20]

/-- **具体例: `gear20` のピッチ円上の歯厚は設計値 `π` mm。**

歯廓の構成が `nominalToothThickness = π m / 2 = π`（`m = 2`）を実現している。 -/
theorem measuredToothThickness_gear20 :
    measuredToothThickness (GearProfile.pitchRadius gear20)
        (Real.pi / (2 * (gear20.teeth : ℝ))) (-(Real.pi / (2 * (gear20.teeth : ℝ)))) =
      Real.pi := by
  rw [measuredToothThickness_at_pitch_of_standard gear20 rfl rfl]
  simp [GearProfile.nominalToothThickness, gear20]

/-- 具体例: `gear40` のピッチ円上の歯厚も `π` mm（同一モジュール）。 -/
theorem measuredToothThickness_gear40 :
    measuredToothThickness (GearProfile.pitchRadius gear40)
        (Real.pi / (2 * (gear40.teeth : ℝ))) (-(Real.pi / (2 * (gear40.teeth : ℝ)))) =
      Real.pi := by
  rw [measuredToothThickness_at_pitch_of_standard gear40 rfl rfl]
  simp [GearProfile.nominalToothThickness, gear40]

end Example

end GearMesh2D
