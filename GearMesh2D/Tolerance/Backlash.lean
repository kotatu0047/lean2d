import GearMesh2D.Tolerance.MeasuredToothThickness

/-!
# バックラッシュ

ピッチ円上で測った円ピッチ `p = π m` から、噛み合う 2 歯車の歯厚を引いた残りが
バックラッシュ（歯すき）。設計どおりの歯厚ならちょうど 0 で、公差の分だけ
正負に振れる。

`Tolerance/MeasuredToothThickness.lean` で実測歯厚が公称値の `π L` 近傍に
入ることを示したので、バックラッシュは `2 π L` 以内に収まる。歯厚が設計値を
上回る側に振れても `2 π L` を超えないことは、歯が噛み込まない（干渉しない）
ための定量的な余裕を与える。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- 円ピッチ `p = π m`（ピッチ円上の 1 歯分の周長）。 -/
noncomputable def circularPitch (g : GearProfile) : ℝ := Real.pi * g.module

/-- 円ピッチはピッチ円の周長を歯数で割ったもの。 -/
theorem circularPitch_eq_pitchCircumference_div_teeth (g : GearProfile) :
    circularPitch g = 2 * Real.pi * pitchRadius g / (g.teeth : ℝ) := by
  have hz : (g.teeth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.teeth_pos.ne'
  unfold circularPitch pitchRadius
  field_simp

/-- 円ピッチは公称歯厚の 2 倍（標準歯では歯と歯溝が等分）。 -/
theorem circularPitch_eq_two_mul_nominalToothThickness (g : GearProfile) :
    circularPitch g = 2 * nominalToothThickness g := by
  unfold circularPitch nominalToothThickness
  ring

/-- ピッチ円上のバックラッシュ `j = p - s₁ - s₂`。

これは **円周方向バックラッシュ `j_t`**（ピッチ円の接線方向に測った量）で、
旧 JIS B 1703 の表や実務の「バックラッシュ」はこちら。歯面に垂直な方向の
`j_n` とは平歯車で `j_n = j_t cos α` の関係にある。

**方向の混在に注意**: 歯形公差 `L_profile` は法線方向の量なので、同じ不等式の
中に 2 つの方向が混ざる。`L_profile` 側にだけ `1 / cos α`（`transversalityFactor`）
が掛かるのはそのため。`j` 側には掛からない。 -/
noncomputable def circumferentialBacklash (g : GearProfile) (s₁ s₂ : ℝ) : ℝ :=
  circularPitch g - s₁ - s₂

/-- **ノミナル歯厚どうしならバックラッシュは 0。** -/
theorem circumferentialBacklash_nominal (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module) :
    circumferentialBacklash g₁ (nominalToothThickness g₁) (nominalToothThickness g₂) = 0 := by
  unfold circumferentialBacklash circularPitch nominalToothThickness
  rw [hm]
  ring

/-- **バックラッシュの絶対値は両歯車の歯厚偏差の和で抑えられる。** -/
theorem abs_circumferentialBacklash_le (g₁ g₂ : GearProfile) (s₁ s₂ B₁ B₂ : ℝ)
    (hm : g₁.module = g₂.module)
    (h₁ : |s₁ - nominalToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - nominalToothThickness g₂| ≤ B₂) :
    |circumferentialBacklash g₁ s₁ s₂| ≤ B₁ + B₂ := by
  have hnom := circumferentialBacklash_nominal g₁ g₂ hm
  have hexp : circumferentialBacklash g₁ s₁ s₂ =
      -((s₁ - nominalToothThickness g₁) + (s₂ - nominalToothThickness g₂)) := by
    unfold circumferentialBacklash at hnom ⊢
    linarith
  rw [hexp, abs_neg]
  calc |(s₁ - nominalToothThickness g₁) + (s₂ - nominalToothThickness g₂)|
      ≤ |s₁ - nominalToothThickness g₁| + |s₂ - nominalToothThickness g₂| := abs_add_le _ _
    _ ≤ B₁ + B₂ := add_le_add h₁ h₂

/-- **歯形公差 `L₁` / `L₂` の歯車ペアのバックラッシュは `π(L₁ + L₂)` 以内。**

各歯車のピッチ円交点 `p_R`, `p_L` がノミナル歯廓の交点から距離 `L₁` / `L₂` 以内に
あれば、そこから測った実測歯厚で計算したバックラッシュはこの範囲に収まる。
2 つの歯車で公差が違ってよい（プリント歯車と市販歯車を噛ませる場合など）。 -/
theorem abs_circumferentialBacklash_le_of_pitchCrossings (g₁ g₂ : GearProfile) (L₁ L₂ : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hs₁ : g₁.toothThinning = 0) (hs₂ : g₂.toothThinning = 0)
    (hb₁ : 0 < baseRadius g₁) (hpa₁ : pitchRadius g₁ ≤ addendumRadius g₁)
    (htm₁ : 0 < involuteTMax g₁)
    (hb₂ : 0 < baseRadius g₂) (hpa₂ : pitchRadius g₂ ≤ addendumRadius g₂)
    (htm₂ : 0 < involuteTMax g₂)
    {pR₁ pL₁ pR₂ pL₂ : Point2D}
    (hpR₁ : dist2D pR₁ origin = pitchRadius g₁) (hpL₁ : dist2D pL₁ origin = pitchRadius g₁)
    (hdR₁ : dist2D pR₁ (g₁.rightFlankγ (rightFlankPitchParam g₁)) ≤ L₁)
    (hdL₁ : dist2D pL₁ (g₁.leftFlankγ (leftFlankPitchParam g₁)) ≤ L₁)
    (hpR₂ : dist2D pR₂ origin = pitchRadius g₂) (hpL₂ : dist2D pL₂ origin = pitchRadius g₂)
    (hdR₂ : dist2D pR₂ (g₂.rightFlankγ (rightFlankPitchParam g₂)) ≤ L₂)
    (hdL₂ : dist2D pL₂ (g₂.leftFlankγ (leftFlankPitchParam g₂)) ≤ L₂) :
    ∃ θR₁ θL₁ θR₂ θL₂ : ℝ,
      pR₁ = circularArcPoint (pitchRadius g₁) θR₁ ∧
      pL₁ = circularArcPoint (pitchRadius g₁) θL₁ ∧
      pR₂ = circularArcPoint (pitchRadius g₂) θR₂ ∧
      pL₂ = circularArcPoint (pitchRadius g₂) θL₂ ∧
      |circumferentialBacklash g₁
          (measuredToothThickness (pitchRadius g₁) θR₁ θL₁)
          (measuredToothThickness (pitchRadius g₂) θR₂ θL₂)| ≤
        curveToothThicknessBudget L₁ + curveToothThicknessBudget L₂ := by
  obtain ⟨θR₁, θL₁, hR₁, hL₁, hbound₁⟩ :=
    measuredToothThickness_within_tolerance_of_standard g₁ L₁ hx₁ hs₁ hb₁ hpa₁ htm₁
      hpR₁ hpL₁ hdR₁ hdL₁
  obtain ⟨θR₂, θL₂, hR₂, hL₂, hbound₂⟩ :=
    measuredToothThickness_within_tolerance_of_standard g₂ L₂ hx₂ hs₂ hb₂ hpa₂ htm₂
      hpR₂ hpL₂ hdR₂ hdL₂
  refine ⟨θR₁, θL₁, θR₂, θL₂, hR₁, hL₁, hR₂, hL₂, ?_⟩
  have := abs_circumferentialBacklash_le g₁ g₂ _ _ _ _ hm hbound₁ hbound₂
  linarith [this]

end GearMesh2D
