import GearMesh2D.Geometry.Involute
import GearMesh2D.Geometry.Transform
import Mathlib.Data.Nat.Cast.Basic

/-!
# 2D 歯車プロファイル

標準外歯車（歯切り量係数 `x = 0`）の設計パラメータと involute 1 歯分の曲線。

形状誤差は `addendumOffset` / `dedendumOffset` で表現する（法線方向偏差の簡略モデル）。
-/

namespace GearMesh2D

/-- 2D 外歯車の設計パラメータと involute 1 歯分の曲線。 -/
structure GearProfile where
  /-- モジュール [mm]。 -/
  module : ℝ
  /-- 歯数。 -/
  teeth : ℕ
  /-- 圧力角 [rad]。 -/
  pressureAngle : ℝ
  /-- 歯頂半径の偏差（ノミナル形状では 0）。 -/
  addendumOffset : ℝ
  /-- 歯底半径の偏差（ノミナル形状では 0）。 -/
  dedendumOffset : ℝ
  /-- 1 歯分の involute 曲線。 -/
  toothCurve : ParamCurve
  module_pos : 0 < module
  teeth_pos : 0 < teeth
  pressureAngle_pos : 0 < pressureAngle
  pressureAngle_lt_pi_div_two : pressureAngle < Real.pi / 2
  /-- 歯高が正であること（偏差が標準歯高を壊さない）。 -/
  tooth_profile_valid : dedendumOffset - addendumOffset < 2.25 * module

namespace GearProfile

open RigidTransform (origin)

/-- ピッチ半径 `r_p = m * z / 2`。 -/
noncomputable def pitchRadius (g : GearProfile) : ℝ :=
  g.module * g.teeth / 2

/-- 基円半径 `r_b = r_p * cos(α)`。 -/
noncomputable def baseRadius (g : GearProfile) : ℝ :=
  pitchRadius g * Real.cos g.pressureAngle

/-- 歯頂円半径（`x = 0` 標準 + 偏差）。 -/
noncomputable def addendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g + g.module + g.addendumOffset

/-- 歯底円半径（`x = 0` 標準 + 偏差）。 -/
noncomputable def dedendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g - 1.25 * g.module + g.dedendumOffset

/-- involute パラメータの上限（歯頂円との交点近似）。 -/
noncomputable def involuteTMax (g : GearProfile) : ℝ :=
  Real.sqrt ((addendumRadius g / baseRadius g) ^ 2 - 1)

theorem involuteTMax_nonneg (g : GearProfile) : 0 ≤ involuteTMax g := by
  unfold involuteTMax
  exact Real.sqrt_nonneg _

/-- 標準 involute 1 歯分曲線を構築する。 -/
noncomputable def mkStandardToothCurve (g : GearProfile) : ParamCurve :=
  involuteCurve (baseRadius g) 0 (involuteTMax g) (involuteTMax_nonneg g)

theorem pitchRadius_nonneg (g : GearProfile) : 0 ≤ pitchRadius g := by
  unfold pitchRadius
  apply div_nonneg
  · exact mul_nonneg (le_of_lt g.module_pos) (Nat.cast_nonneg _)
  · norm_num

theorem addendumRadius_gt_dedendumRadius (g : GearProfile) :
    dedendumRadius g < addendumRadius g := by
  unfold addendumRadius dedendumRadius pitchRadius
  linarith [g.tooth_profile_valid, g.module_pos]

/-- 標準歯（`x = 0`）のピッチ円上の公称歯厚 `s₀ = π m / 2` [mm]。 -/
noncomputable def nominalToothThickness (g : GearProfile) : ℝ :=
  Real.pi * g.module / 2

/-- 半径オフセットが歯厚に与える寄与（簡略: `δ_a - δ_d`）。 -/
noncomputable def toothThicknessOffset (g : GearProfile) : ℝ :=
  g.addendumOffset - g.dedendumOffset

/-- オフセット込みの設計歯厚 `s₀ + δ_a - δ_d`（曲線偏差は別途上界）。 -/
noncomputable def designToothThickness (g : GearProfile) : ℝ :=
  nominalToothThickness g + toothThicknessOffset g

theorem designToothThickness_eq (g : GearProfile) :
    designToothThickness g = nominalToothThickness g + g.addendumOffset - g.dedendumOffset := by
  unfold designToothThickness nominalToothThickness toothThicknessOffset
  ring

theorem nominalToothThickness_pos (g : GearProfile) : 0 < nominalToothThickness g := by
  unfold nominalToothThickness
  apply div_pos
  · exact mul_pos Real.pi_pos g.module_pos
  · norm_num

/-- 標準中心距離 `a₀ = m (z₁ + z₂) / 2`。 -/
noncomputable def standardCenterDistance (g₁ g₂ : GearProfile) : ℝ :=
  g₁.module * (g₁.teeth + g₂.teeth) / 2

/-- 2 歯車の中心距離許容範囲 `[a_min, a_max]`。 -/
structure CenterDistanceBounds where
  aMin : ℝ
  aMax : ℝ
  aMin_le_aMax : aMin ≤ aMax

/-- 標準中心距離 ± 公差 `δ` の許容範囲（`δ ≥ 0`）。 -/
noncomputable def standardCenterDistanceBounds (g₁ g₂ : GearProfile) (δ : ℝ) (hδ : 0 ≤ δ) :
    CenterDistanceBounds where
  aMin := standardCenterDistance g₁ g₂ - δ
  aMax := standardCenterDistance g₁ g₂ + δ
  aMin_le_aMax := by linarith

/-- ノミナル（偏差 0）の標準歯車を構築する。 -/
noncomputable def mkStandard (m : ℝ) (z : ℕ) (α : ℝ)
    (hm : 0 < m) (hz : 0 < z) (hα : 0 < α) (hα' : α < Real.pi / 2) : GearProfile :=
  let g₀ : GearProfile := {
    module := m, teeth := z, pressureAngle := α,
    addendumOffset := 0, dedendumOffset := 0,
    toothCurve := involuteCurve (m * (z : ℝ) / 2 * Real.cos α) 0 0 le_rfl,
    module_pos := hm, teeth_pos := hz,
    pressureAngle_pos := hα, pressureAngle_lt_pi_div_two := hα',
    tooth_profile_valid := by simp; linarith [hm]
  }
  { g₀ with toothCurve := mkStandardToothCurve g₀ }

/-- 公差 `L` だけ形状偏差を加えた実歯車。 -/
noncomputable def withShapeOffsets (g : GearProfile) (δ_a δ_d : ℝ)
    (h : δ_d - δ_a < 2.25 * g.module) : GearProfile :=
  { g with
    addendumOffset := δ_a
    dedendumOffset := δ_d
    tooth_profile_valid := h }

/-- `t = t_max` で involute 点は歯頂円半径にある。 -/
theorem involutePoint_tMax_dist (g : GearProfile) (hrb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    dist2D (involutePoint (baseRadius g) (involuteTMax g)) origin = addendumRadius g := by
  rw [involutePoint_dist_origin (baseRadius g) (involuteTMax g) hrb]
  have addendum_pos : 0 < addendumRadius g := lt_trans hrb hlt
  have hpos : 0 < addendumRadius g / baseRadius g := div_pos addendum_pos hrb
  have hratio : (1 : ℝ) < addendumRadius g / baseRadius g := (one_lt_div hrb).mpr hlt
  have hnonneg : 0 ≤ (addendumRadius g / baseRadius g) ^ 2 - 1 := by
    field_simp [ne_of_gt hrb]
    nlinarith [sq_nonneg (addendumRadius g - baseRadius g),
      sq_nonneg (addendumRadius g + baseRadius g)]
  have hsq : 1 + (involuteTMax g) ^ 2 = (addendumRadius g / baseRadius g) ^ 2 := by
    unfold involuteTMax
    rw [Real.sq_sqrt hnonneg, add_sub_cancel]
  have hsqrt : Real.sqrt (1 + (involuteTMax g) ^ 2) = addendumRadius g / baseRadius g := by
    rw [← Real.sqrt_sq (le_of_lt hpos), hsq, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  rw [hsqrt, mul_div_cancel₀ _ (ne_of_gt hrb)]

/-- `t_max < π/2` なら involute 先端の `x` 成分は正。 -/
theorem involute_tip_x_pos_of_tMax_lt_pi_div_two (g : GearProfile)
    (hb : 0 < baseRadius g) (ht : 0 < involuteTMax g) (hlt : involuteTMax g < Real.pi / 2) :
    0 < (involutePoint (baseRadius g) (involuteTMax g)) 0 := by
  simp only [involutePoint, mkPoint]
  apply mul_pos hb
  have hcos : 0 < Real.cos (involuteTMax g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht, hlt], by linarith [ht, hlt, Real.pi_pos]⟩
  have hsin : 0 < Real.sin (involuteTMax g) :=
    Real.sin_pos_of_pos_of_lt_pi ht (by linarith [hlt, Real.pi_pos])
  linarith [mul_pos ht hsin]

end GearProfile

end GearMesh2D
