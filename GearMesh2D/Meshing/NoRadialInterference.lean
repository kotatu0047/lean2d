import GearMesh2D.Meshing.CenterDistance
import GearMesh2D.Meshing.Interference

/-!
# 噛み合い述語 `NoRadialInterference`

歯頂円と相手の歯底円の隙間（頂隙）が両方向とも非負であることを噛み合いの
条件とする。中心距離を標準中心距離に固定しないので、標準歯・高さ転位の
`a₀` でも角度転位の作用中心距離 `a_w` でも同じ述語で扱える。
-/

namespace GearMesh2D

open GearProfile

/-- 標準設計パラメータが有効範囲内にある。

歯切り量については **転位量の和が 0**（標準歯 `x₁ = x₂ = 0` または高さ転位
`x₂ = -x₁`）に限定する。この場合に限り作用中心距離が標準中心距離
`a₀ = m (z₁ + z₂) / 2` と厳密に一致し（`workingCenterDistance_eq_standard`）、
歯末のたけ減少 `Δy` も不要になる。`x₁ + x₂ ≠ 0` の角度転位は
`Theorems/AngleShiftMesh.lean` で別途扱う。 -/
structure standard_design (g₁ g₂ : GearProfile) : Prop where
  /-- 歯車 1 のモジュールは正。 -/
  module_pos₁ : 0 < g₁.module
  /-- 歯車 2 のモジュールは正。 -/
  module_pos₂ : 0 < g₂.module
  /-- 同一モジュール。 -/
  module_eq : g₁.module = g₂.module
  /-- 歯車 1 は切下げ限界以上の歯数。 -/
  teeth₁ : 17 ≤ g₁.teeth
  /-- 歯車 2 は切下げ限界以上の歯数。 -/
  teeth₂ : 17 ≤ g₂.teeth
  /-- 同一圧力角。 -/
  pressureAngle_eq : g₁.pressureAngle = g₂.pressureAngle
  /-- 転位量の和は 0。 -/
  profileShift_sum : g₁.profileShift + g₂.profileShift = 0
  /-- 歯車 1 に歯末のたけ減少はない。 -/
  addendumShortening₁ : g₁.addendumShortening = 0
  /-- 歯車 2 に歯末のたけ減少はない。 -/
  addendumShortening₂ : g₂.addendumShortening = 0

/-- 2 歯車が中心距離 `a` で噛み合う。

歯頂円と相手の歯底円の隙間が **両方向とも** 非負であること。中心距離を
標準中心距離に固定しないので、角度転位の作用中心距離 `a_w` でも使える。

以前は「中心距離が標準値と一致」かつ `noTipInterference`（歯頂-歯根の隙間の
**和** についての条件）だったが、和の条件は中心距離が標準値を超えると
厳しくなりすぎる（`noTipInterference_working_iff` を参照）。各方向を個別に
要求するこの形が幾何的に正しい。 -/
def NoRadialInterference (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  0 ≤ radialGap g₁ g₂ a ∧ 0 ≤ radialGap g₂ g₁ a

theorem NoRadialInterference.symm {g₁ g₂ : GearProfile} {a : ℝ}
    (h : NoRadialInterference g₁ g₂ a) : NoRadialInterference g₂ g₁ a :=
  ⟨h.2, h.1⟩

/-- 中心距離がピッチ半径の和を超えなければ、`NoRadialInterference` から `noTipInterference` が従う。 -/
theorem NoRadialInterference.noTipInterference {g₁ g₂ : GearProfile} {a : ℝ}
    (h : NoRadialInterference g₁ g₂ a)
    (ha : a ≤ pitchRadius g₁ + pitchRadius g₂) : GearMesh2D.noTipInterference g₁ g₂ a :=
  noTipInterference_of_radialGap g₁ g₂ a ha h.1 h.2

/-- 標準歯ペアは標準中心距離で噛み合う。 -/
theorem noRadialInterference_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    NoRadialInterference g₁ g₂ (standardCenterDistance g₁ g₂) := by
  have hgap₁ := radialGap_standard g₁ g₂ hm hx hΔ₁ h₁ h₄
  have hgap₂ := radialGap_standard' g₁ g₂ hm hx hΔ₂ h₂ h₃
  exact ⟨by rw [hgap₁]; linarith [g₁.module_pos], by rw [hgap₂]; linarith [g₁.module_pos]⟩

/-- 中心距離が標準値 ± `δ` の範囲にあって噛み合う。 -/
def NoRadialInterferenceWithTolerance (g₁ g₂ : GearProfile) (a : ℝ) (δ : ℝ) (hδ : 0 ≤ δ) : Prop :=
  centerDistanceInRange a (GearProfile.standardCenterDistanceBounds g₁ g₂ δ hδ) ∧
  NoRadialInterference g₁ g₂ a

theorem NoRadialInterferenceWithTolerance.meshes {g₁ g₂ : GearProfile} {a δ : ℝ} {hδ : 0 ≤ δ}
    (h : NoRadialInterferenceWithTolerance g₁ g₂ a δ hδ) : NoRadialInterference g₁ g₂ a := h.2

/-- 公差 0 の許容範囲は中心距離が標準値に一致することと同じ。 -/
theorem noRadialInterferenceWithTolerance_zero_iff (g₁ g₂ : GearProfile) (a : ℝ) :
    NoRadialInterferenceWithTolerance g₁ g₂ a 0 le_rfl ↔
      a = standardCenterDistance g₁ g₂ ∧ NoRadialInterference g₁ g₂ a := by
  unfold NoRadialInterferenceWithTolerance centerDistanceInRange
    GearProfile.standardCenterDistanceBounds
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hm⟩
    exact ⟨le_antisymm (by simpa using h₂) (by simpa using h₁), hm⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨by simp, by simp⟩, hm⟩

end GearMesh2D
