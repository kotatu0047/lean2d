import GearMesh2D.Tolerance.Deviation

/-!
# 非干渉条件

歯頂同士・歯頂-歯根の干渉を距離不等式で表現する（プロトタイプ簡略版）。
-/

namespace GearMesh2D

open GearProfile

/-- 歯根深さ `r_p - r_d = m (1.25 - x) - δ_d`。 -/
noncomputable def standardDedendumDepth (g : GearProfile) : ℝ :=
  g.module * (1.25 - g.profileShift) - g.dedendumOffset

/-- 2 歯車が中心距離 `a` で歯頂干渉を起こさない（和の形の旧条件）。

歯頂-歯根の隙間の **和** についての条件で、閾値は `a + a₀`。噛み合い述語
`NoRadialInterference` はこれではなく各方向の頂隙（`radialGap`）を使う。中心距離が `a₀` を
超えると和の条件は厳しくなりすぎるため（`noTipInterference_working_iff`）、
角度転位では使えない。`a ≤ a₀` の範囲では `NoRadialInterference` から従う
（`NoRadialInterference.noTipInterference`）。 -/
def noTipInterference (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  addendumRadius g₁ + addendumRadius g₂ ≤
    a + standardDedendumDepth g₁ + standardDedendumDepth g₂

theorem standard_dedendum_depth_eq (g : GearProfile) :
    pitchRadius g - dedendumRadius g = standardDedendumDepth g := by
  simp [standardDedendumDepth, pitchRadius, dedendumRadius]
  ring

/-- ノミナル形状（偏差 0）同士の非干渉。 -/
theorem noTipInterference_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    noTipInterference g₁ g₂ (standardCenterDistance g₁ g₂) := by
  have hx₂ : g₂.profileShift = -g₁.profileShift := by linarith
  unfold noTipInterference standardDedendumDepth standardCenterDistance
  simp only [addendumRadius, pitchRadius, h₁, h₂, h₃, h₄, hΔ₁, hΔ₂, hx₂]
  rw [← hm]
  ring_nf
  nlinarith [g₁.module_pos]

/-! ## 頂隙（bottom clearance）

標準歯（`δ = 0`）で転位量の和が 0 のペアでは、歯頂円と相手の歯底円の隙間が
モジュールだけで決まる `c = 0.25 m` になる。 -/

/-- 歯頂円と相手の歯底円の半径方向の隙間。 -/
noncomputable def radialGap (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  a - (addendumRadius g₁ + dedendumRadius g₂)

/-- 標準歯ペアの頂隙は `0.25 m`（転位量は打ち消し合う）。 -/
theorem radialGap_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    radialGap g₁ g₂ (standardCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  unfold radialGap addendumRadius dedendumRadius standardCenterDistance pitchRadius
  rw [h₁, h₄, hΔ₁, ← hm]
  linear_combination (-g₁.module) * hx

/-- 標準歯ペアの逆向きの頂隙も `0.25 m`。 -/
theorem radialGap_standard' (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₂ : g₂.addendumShortening = 0)
    (h₂ : g₁.dedendumOffset = 0) (h₃ : g₂.addendumOffset = 0) :
    radialGap g₂ g₁ (standardCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  unfold radialGap addendumRadius dedendumRadius standardCenterDistance pitchRadius
  rw [h₂, h₃, hΔ₂, ← hm]
  linear_combination (-g₁.module) * hx

/-- 噛み合い余裕（和の形のクリアランス）。`noTipInterference` に対応する量。 -/
noncomputable def meshClearance (g₁ g₂ : GearProfile) : ℝ :=
  standardDedendumDepth g₁ + standardDedendumDepth g₂ +
    standardCenterDistance g₁ g₂ - (addendumRadius g₁ + addendumRadius g₂)

/-- 公差 `L` 以内の形状でも噛み合いが保たれるための臨界公差。

標準中心距離における **各方向の頂隙の小さいほう**。歯頂円と相手の歯底円の
隙間がこれを下回ると食い込みが起きうる。 -/
noncomputable def L_max (g₁ g₂ : GearProfile) : ℝ :=
  max 0 (min (radialGap g₁ g₂ (standardCenterDistance g₁ g₂))
    (radialGap g₂ g₁ (standardCenterDistance g₁ g₂)))

theorem L_max_nonneg (g₁ g₂ : GearProfile) : 0 ≤ L_max g₁ g₂ := by
  unfold L_max
  exact le_max_left _ _

/-! ## 標準歯ペアの臨界公差

具体例ごとに数値計算せず、モジュールだけで `L_max` が決まることを示す。 -/

/-- 転位量の和が 0 のノミナル標準歯ペアの噛み合い余裕は `m/2`。

歯底深さ `m(1.25 - x)` 二つ分から歯末のたけ `m(1 + x)` 二つ分を引いた差で、
`x₁ + x₂ = 0` なら歯数・圧力角・転位量に依存しない。 -/
theorem meshClearance_standard (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    meshClearance g₁ g₂ = g₁.module / 2 := by
  unfold meshClearance standardDedendumDepth standardCenterDistance addendumRadius pitchRadius
  rw [h₁, h₂, h₃, h₄, hΔ₁, hΔ₂, ← hm]
  linear_combination (-2 * g₁.module) * hx

/-- 転位量の和が 0 のノミナル標準歯ペアの臨界公差は `L_max = m/4`。

各方向の頂隙がともに `0.25 m` なので、その小さいほうも `0.25 m = m/4`。 -/
theorem L_max_standard (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    L_max g₁ g₂ = g₁.module / 4 := by
  unfold L_max
  rw [radialGap_standard g₁ g₂ hm hx hΔ₁ h₁ h₄,
    radialGap_standard' g₁ g₂ hm hx hΔ₂ h₂ h₃, min_self,
    max_eq_right (by linarith [g₁.module_pos] : (0 : ℝ) ≤ 0.25 * g₁.module)]
  ring

/-! ## `noTipInterference` との関係 -/

/-- 領域レベルの隙間が両方向とも非負なら、`noTipInterference` が従う。

`noTipInterference` は 2 方向の隙間の **和** に関する条件なので、個別の隙間
条件のほうが強い。中心間距離がピッチ半径の和を超えない（標準中心距離以下で
ある）ことだけ追加で要る。 -/
theorem noTipInterference_of_radialGap (g₁ g₂ : GearProfile) (a : ℝ)
    (ha : a ≤ pitchRadius g₁ + pitchRadius g₂)
    (h₁ : 0 ≤ radialGap g₁ g₂ a) (h₂ : 0 ≤ radialGap g₂ g₁ a) :
    noTipInterference g₁ g₂ a := by
  unfold radialGap at h₁ h₂
  unfold noTipInterference
  rw [← standard_dedendum_depth_eq g₁, ← standard_dedendum_depth_eq g₂]
  linarith

/-! ## 公差下での頂隙の保存 -/

/-- 片方向の頂隙が公差の下でも非負に保たれる。

摂動後の `r_a + r_d` がノミナルと一致し（`h_couple`）、中心距離の目減りが
公差 `L` 以内で、`L` がノミナルの頂隙以下なら成り立つ。 -/
theorem radialGap_nonneg_of_tolerance (g₁ g₂ g₁' g₂' : GearProfile) (a₀ a L : ℝ)
    (hL : L ≤ radialGap g₁ g₂ a₀)
    (h_a : a₀ - L ≤ a)
    (h_couple : addendumRadius g₁' + dedendumRadius g₂' =
      addendumRadius g₁ + dedendumRadius g₂) :
    0 ≤ radialGap g₁' g₂' a := by
  unfold radialGap at hL ⊢
  linarith [h_couple, h_a, hL]

/-- ノミナルの頂隙が両方向とも非負なら、`L_max` は各方向の頂隙以下。 -/
theorem le_radialGap_of_le_L_max {g₁ g₂ : GearProfile} {L : ℝ} (hL : L ≤ L_max g₁ g₂)
    (h₁ : 0 ≤ radialGap g₁ g₂ (standardCenterDistance g₁ g₂))
    (h₂ : 0 ≤ radialGap g₂ g₁ (standardCenterDistance g₁ g₂)) :
    L ≤ radialGap g₁ g₂ (standardCenterDistance g₁ g₂) ∧
      L ≤ radialGap g₂ g₁ (standardCenterDistance g₁ g₂) := by
  have hmin : L ≤ min (radialGap g₁ g₂ (standardCenterDistance g₁ g₂))
      (radialGap g₂ g₁ (standardCenterDistance g₁ g₂)) := by
    unfold L_max at hL
    rcases le_max_iff.mp hL with h | h
    · exact h.trans (le_min h₁ h₂)
    · exact h
  exact ⟨hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _)⟩

end GearMesh2D
