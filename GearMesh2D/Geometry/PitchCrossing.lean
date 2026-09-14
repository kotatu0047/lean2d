import GearMesh2D.Geometry.InvoluteRadius
import GearMesh2D.Geometry.OutlineBounds
import GearMesh2D.Tolerance.ToothThickness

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

/-- 鏡像 involute の極形式（極角は `-φ(t)`）。 -/
theorem mirrorInvolutePoint_eq_circularArcPoint_polar (r_b t : ℝ) :
    mirrorInvolutePoint r_b t =
      circularArcPoint (r_b * Real.sqrt (1 + t ^ 2)) (-(t - Real.arctan t)) := by
  have hp := involutePoint_eq_circularArcPoint_polar r_b t
  set φ := t - Real.arctan t with hφ
  unfold mirrorInvolutePoint
  rw [hp]
  unfold circularArcPoint
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]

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
  rw [ite_eq_right hnot, hparam, dist2D_origin, norm_rotatePoint, norm_mirrorInvolutePoint,
    ← dist2D_origin, ← involuteParamAtRadius_pitchRadius g hb]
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
  rw [ite_eq_left hle, hparam, dist2D_origin, norm_rotatePoint,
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

/-! ## ピッチ円上の歯厚

歯廓の構成では基円上の半歯角を `ψ = π/(2z) + inv α` に取ってある。ピッチ円での
involute の極角がちょうど `inv α` なので、ピッチ円での半歯角は `π/(2z)` になり、
歯厚は標準値 `π m / 2` に一致する。 -/

/-- ピッチ円での involute の極角は involute 関数 `inv α`。 -/
theorem involutePolarShift_at_pitch (g : GearProfile) :
    Real.tan g.pressureAngle - Real.arctan (Real.tan g.pressureAngle) =
      involuteFunction g.pressureAngle := by
  rw [Real.arctan_tan (by linarith [g.pressureAngle_pos, Real.pi_pos])
    g.pressureAngle_lt_pi_div_two]
  rfl

/-- `r_b √(1 + tan²α) = r_p`（ピッチ円が交点の半径であること）。 -/
theorem baseRadius_mul_sqrt_eq_pitchRadius (g : GearProfile) :
    baseRadius g * Real.sqrt (1 + Real.tan g.pressureAngle ^ 2) = pitchRadius g := by
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hone : 1 + Real.tan g.pressureAngle ^ 2 = (1 / Real.cos g.pressureAngle) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq g.pressureAngle]
  rw [hone, Real.sqrt_sq (by positivity)]
  unfold baseRadius
  field_simp

/-- **右フランクのピッチ円上の点は極角 `π/(2z) + 2x tanα/z` にある。** -/
theorem rightFlank_pitchPoint (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    g.rightFlankγ (rightFlankPitchParam g) =
      circularArcPoint (pitchRadius g) (pitchHalfAngle g) := by
  obtain ⟨hq0, hq1⟩ := tan_div_involuteTMax_mem g hb hpa htm
  have hnot : ¬ rightFlankPitchParam g ≤ 1 / 5 := by
    unfold rightFlankPitchParam; linarith
  have hparam : (rightFlankPitchParam g - 1 / 5) / (4 / 5) * involuteTMax g =
      Real.tan g.pressureAngle := by
    unfold rightFlankPitchParam; field_simp; ring
  have hangle : -(Real.tan g.pressureAngle - Real.arctan (Real.tan g.pressureAngle)) +
      toothHalfAngle g = pitchHalfAngle g := by
    rw [involutePolarShift_at_pitch g]
    unfold toothHalfAngle pitchHalfAngle
    ring
  simp only [rightFlankγ]
  rw [ite_eq_right hnot, hparam, mirrorInvolutePoint_eq_circularArcPoint_polar,
    baseRadius_mul_sqrt_eq_pitchRadius, rotatePoint_circularArc, hangle]

/-- **左フランクのピッチ円上の点は極角 `-(π/(2z) + 2x tanα/z)` にある。** -/
theorem leftFlank_pitchPoint (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g) (htm : 0 < involuteTMax g) :
    g.leftFlankγ (leftFlankPitchParam g) =
      circularArcPoint (pitchRadius g) (-(pitchHalfAngle g)) := by
  obtain ⟨hq0, hq1⟩ := tan_div_involuteTMax_mem g hb hpa htm
  have hle : leftFlankPitchParam g ≤ 4 / 5 := by
    unfold leftFlankPitchParam; linarith
  have hparam : (1 - leftFlankPitchParam g / (4 / 5)) * involuteTMax g =
      Real.tan g.pressureAngle := by
    unfold leftFlankPitchParam; field_simp; ring
  have hangle : Real.tan g.pressureAngle - Real.arctan (Real.tan g.pressureAngle) +
      -toothHalfAngle g = -(pitchHalfAngle g) := by
    rw [involutePolarShift_at_pitch g]
    unfold toothHalfAngle pitchHalfAngle
    ring
  simp only [leftFlankγ]
  rw [ite_eq_left hle, hparam, involutePoint_eq_circularArcPoint_polar,
    baseRadius_mul_sqrt_eq_pitchRadius, rotatePoint_circularArc, hangle]

/-- **ピッチ円上で測った歯厚は設計値 `m(π/2 + 2x tan α) - Δs` に一致する。**

歯廓の構成（`toothHalfAngle`）が `pitchToothThickness` を実現していることの
確認。標準歯（`x = 0`, `Δs = 0`）では `nominalToothThickness = π m / 2`。 -/
theorem measuredToothThickness_at_pitch (g : GearProfile) :
    measuredToothThickness (pitchRadius g) (pitchHalfAngle g) (-(pitchHalfAngle g)) =
      pitchToothThickness g := by
  have hz : (g.teeth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.teeth_pos.ne'
  have hm : g.module ≠ 0 := g.module_pos.ne'
  unfold measuredToothThickness pitchToothThickness pitchHalfAngle profileShiftAngle
    toothThinningAngle pitchRadius
  field_simp
  ring

/-- 標準歯では実測歯厚が公称歯厚 `π m / 2` に一致する。 -/
theorem measuredToothThickness_at_pitch_of_standard (g : GearProfile) (h : g.profileShift = 0)
    (hs : g.toothThinning = 0) :
    measuredToothThickness (pitchRadius g) (Real.pi / (2 * (g.teeth : ℝ)))
        (-(Real.pi / (2 * (g.teeth : ℝ)))) = nominalToothThickness g := by
  rw [← pitchHalfAngle_of_profileShift_zero g h hs, measuredToothThickness_at_pitch,
    pitchToothThickness_of_profileShift_zero g h hs]

end GearMesh2D
