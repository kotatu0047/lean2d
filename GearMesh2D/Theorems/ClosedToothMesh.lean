import GearMesh2D.Geometry.ClosedTooth
import GearMesh2D.Theorems.NominalMesh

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
  ClosedToothHypotheses.of_involute_tMax_lt_pi_div_two gear20
    (by
      simp only [gear20, GearProfile.baseRadius, GearProfile.pitchRadius]
      norm_num
      exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, pressureAngle20_pos], pressureAngle20_lt⟩)
    (by simp only [gear20, GearProfile.addendumRadius, GearProfile.pitchRadius]; norm_num)
    (by
      simp only [gear20, GearProfile.baseRadius, GearProfile.addendumRadius,
        GearProfile.pitchRadius]
      nlinarith [cos_pressureAngle20_gt_sqrt3_div_two, Real.cos_le_one pressureAngle20])
    gear20_involuteTMax_lt_pi_div_two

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
  ClosedToothHypotheses.of_involute_tMax_lt_pi_div_two gear40
    (by
      simp only [gear40, GearProfile.baseRadius, GearProfile.pitchRadius]
      norm_num
      exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, pressureAngle20_pos], pressureAngle20_lt⟩)
    (by simp only [gear40, GearProfile.addendumRadius, GearProfile.pitchRadius]; norm_num)
    (by
      simp only [gear40, GearProfile.baseRadius, GearProfile.addendumRadius,
        GearProfile.pitchRadius]
      nlinarith [cos_pressureAngle20_gt_sqrt3_div_two, Real.cos_le_one pressureAngle20])
    gear40_involuteTMax_lt_pi_div_two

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

end Example

end GearMesh2D
