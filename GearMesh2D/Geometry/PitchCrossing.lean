import GearMesh2D.Geometry.InvoluteRadius
import GearMesh2D.Geometry.OutlineBounds

/-!
# 歯廓とピッチ円の交点

`Geometry/InvoluteRadius.lean` は involute 曲線そのものについて同心円との交点を
与えた。ここではそれを閉曲線歯廓 `closedToothCurve` のパラメータに翻訳する。

右フランクは `u ∈ (1/5, 1]` で involute 区間を
`t = ((u - 1/5) / (4/5)) · t_max` と走るので、ピッチ円との交点（`t = tan α`）は

`u = 1/5 + (4/5) · (tan α / t_max)`

に対応する。左フランクも鏡像なので同様。これで
`Tolerance/ToothThickness.lean` の実測歯厚が前提にしていた交点が、
歯廓のパラメータとして明示的に得られる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- ピッチ円の交点パラメータは歯頂円のそれ（`t_max`）以下。 -/
theorem tan_pressureAngle_le_involuteTMax (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) :
    Real.tan g.pressureAngle ≤ involuteTMax g := by
  rw [← involuteParamAtRadius_pitchRadius g hb, involuteTMax_eq_involuteParamAtRadius]
  unfold involuteParamAtRadius
  refine Real.sqrt_le_sqrt ?_
  have hp := pitchRadius_nonneg g
  have h1 : pitchRadius g / baseRadius g ≤ addendumRadius g / baseRadius g :=
    div_le_div_of_nonneg_right hpa hb.le
  have h2 : 0 ≤ pitchRadius g / baseRadius g := by positivity
  nlinarith [h1, h2]

/-- 右フランクがピッチ円と交わるパラメータ。 -/
noncomputable def rightFlankPitchParam (g : GearProfile) : ℝ :=
  1 / 5 + 4 / 5 * (Real.tan g.pressureAngle / involuteTMax g)

/-- 左フランクがピッチ円と交わるパラメータ。 -/
noncomputable def leftFlankPitchParam (g : GearProfile) : ℝ :=
  4 / 5 * (1 - Real.tan g.pressureAngle / involuteTMax g)

theorem tan_div_involuteTMax_mem (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    0 < Real.tan g.pressureAngle / involuteTMax g ∧
      Real.tan g.pressureAngle / involuteTMax g ≤ 1 := by
  have htan : 0 < Real.tan g.pressureAngle :=
    Real.tan_pos_of_pos_of_lt_pi_div_two g.pressureAngle_pos g.pressureAngle_lt_pi_div_two
  exact ⟨div_pos htan htm,
    (div_le_one htm).mpr (tan_pressureAngle_le_involuteTMax g hb hpa)⟩

/-- **右フランクはパラメータ `rightFlankPitchParam g` でピッチ円と交わる。** -/
theorem dist_rightFlank_pitchParam (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    dist2D (g.rightFlankγ (rightFlankPitchParam g)) origin = pitchRadius g := by
  obtain ⟨hq0, hq1⟩ := tan_div_involuteTMax_mem g hb hpa htm
  have hnot : ¬ rightFlankPitchParam g ≤ 1 / 5 := by
    unfold rightFlankPitchParam; linarith
  have hparam : (rightFlankPitchParam g - 1 / 5) / (4 / 5) * involuteTMax g =
      Real.tan g.pressureAngle := by
    unfold rightFlankPitchParam
    field_simp
    ring
  simp only [rightFlankγ]
  rw [ite_eq_right hnot, hparam, dist2D_origin, norm_rotatePoint, ← dist2D_origin,
    ← involuteParamAtRadius_pitchRadius g hb]
  exact dist_involutePoint_involuteParamAtRadius _ _ hb (baseRadius_le_pitchRadius g)

/-- **左フランクはパラメータ `leftFlankPitchParam g` でピッチ円と交わる。** -/
theorem dist_leftFlank_pitchParam (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    dist2D (g.leftFlankγ (leftFlankPitchParam g)) origin = pitchRadius g := by
  obtain ⟨hq0, hq1⟩ := tan_div_involuteTMax_mem g hb hpa htm
  have hle : leftFlankPitchParam g ≤ 4 / 5 := by
    unfold leftFlankPitchParam; linarith
  have hparam : (1 - leftFlankPitchParam g / (4 / 5)) * involuteTMax g =
      Real.tan g.pressureAngle := by
    unfold leftFlankPitchParam
    field_simp
    ring
  simp only [leftFlankγ]
  rw [ite_eq_left hle, hparam, dist2D_origin, norm_rotatePoint, norm_mirrorInvolutePoint,
    ← dist2D_origin, ← involuteParamAtRadius_pitchRadius g hb]
  exact dist_involutePoint_involuteParamAtRadius _ _ hb (baseRadius_le_pitchRadius g)

/-- 両フランクの交点パラメータはそれぞれの区間内にある。 -/
theorem pitchParam_mem (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    rightFlankPitchParam g ∈ Set.Ioc (1 / 5 : ℝ) 1 ∧
      leftFlankPitchParam g ∈ Set.Ico (0 : ℝ) (4 / 5) := by
  obtain ⟨hq0, hq1⟩ := tan_div_involuteTMax_mem g hb hpa htm
  refine ⟨⟨by unfold rightFlankPitchParam; linarith, by unfold rightFlankPitchParam; linarith⟩,
    ⟨by unfold leftFlankPitchParam; linarith, by unfold leftFlankPitchParam; linarith⟩⟩

end GearMesh2D
