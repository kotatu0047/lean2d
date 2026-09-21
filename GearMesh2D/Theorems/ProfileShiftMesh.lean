import GearMesh2D.Theorems.StandardGearMesh

/-!
# 転位歯車（profile shift）

`GearProfile.profileShift` は歯切り量係数 `x` で、歯頂円・歯底円半径を

* `r_a = r_p + m (1 + x) + δ_a`
* `r_d = r_p - m (1.25 - x) + δ_d`

と変える。歯高 `r_a - r_d = 2.25 m + δ_a - δ_d` は `x` に依存しない。

## 扱う範囲

本プロトタイプが扱うのは **転位量の和が 0** の場合（`x₁ + x₂ = 0`、標準歯と
高さ転位）に限る。このとき作用圧力角は基準圧力角のままで、作用中心距離が
標準中心距離 `a₀ = m (z₁ + z₂) / 2` と厳密に一致するため、既存の噛み合い
定理がそのまま使える。`standard_design` にこの条件を含めてある。

`x₁ + x₂ ≠ 0` の一般の転位歯車（角度転位）では作用圧力角 `α_w` を
`inv α_w = inv α + 2 (x₁ + x₂) tan α / (z₁ + z₂)` から求める必要があり、
involute 関数の逆解を形式化していない現状では扱えない。
-/

namespace GearMesh2D

open GearProfile

/-! ## 一般定理 -/

/-- 転位量の和が 0 なら、ペアの噛み合い余裕は転位量に依存せず `m/2`。 -/
theorem meshClearance_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ) (hv₁) (hv₂)
    (hm : g₁.module = g₂.module)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    meshClearance (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂) = g₁.module / 2 :=
  meshClearance_standard _ _ hm (by simp) (by simpa using hΔ₁) (by simpa using hΔ₂)
    h₁ h₂ h₃ h₄

/-- 転位量の和が 0 なら、臨界公差も転位量に依存せず `L_max = m/4`。 -/
theorem L_max_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ) (hv₁) (hv₂)
    (hm : g₁.module = g₂.module)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    L_max (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂) = g₁.module / 4 :=
  L_max_standard _ _ hm (by simp) (by simpa using hΔ₁) (by simpa using hΔ₂)
    h₁ h₂ h₃ h₄

/-- 高さ転位ペアの標準設計条件。 -/
theorem standard_design_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ) (hv₁) (hv₂)
    (h : standard_design g₁ g₂) :
    standard_design (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂) :=
  ⟨h.module_pos₁, h.module_pos₂, h.module_eq, h.teeth₁, h.teeth₂, h.pressureAngle_eq,
    by simp, h.addendumShortening₁, h.addendumShortening₂⟩

/-- **高さ転位ペアも標準中心距離で噛み合う。** -/
theorem nominal_noRadialInterference_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ) (hv₁) (hv₂)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    NoRadialInterference (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂)
      (standardCenterDistance (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂)) :=
  nominal_noRadialInterference _ _ (standard_design_withProfileShift g₁ g₂ x hv₁ hv₂ h) h₁ h₂ h₃ h₄

/-- 高さ転位ペアの伝達比は転位前と変わらない（歯数比のまま）。 -/
theorem correctTransmission_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ) (hv₁) (hv₂)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    correctTransmission (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂)
      (standardCenterDistance (g₁.withProfileShift x hv₁) (g₂.withProfileShift (-x) hv₂)) :=
  correctTransmission_standard _ _ (standard_design_withProfileShift g₁ g₂ x hv₁ hv₂ h) h₁ h₂ h₃ h₄

/-- `|x| ≤ 1` かつ歯末のたけ減少なしの転位歯でも閉曲線歯廓の仮定が成り立つ。 -/
theorem closedToothHypotheses_withProfileShift (g : GearProfile) (x : ℝ) (hv)
    (ha : g.addendumOffset = 0) (hz : 17 ≤ g.teeth)
    (hcos : 3 / 4 ≤ Real.cos g.pressureAngle) (hx : |x| ≤ 1)
    (hΔ : g.addendumShortening = 0) :
    ClosedToothHypotheses (g.withProfileShift x hv) :=
  ClosedToothHypotheses.of_standard _ ha hz hcos (by simpa using hx)
    (by simp [hΔ]) (by simp [hΔ]; linarith [abs_le.mp hx |>.1])

/-! ## 具体例: `m = 2`, `α = 20°` の高さ転位ペア -/

namespace Example

/-- 高さ転位の例: `x = +0.3` の 20 歯。 -/
noncomputable def gear20_shift : GearProfile := gear20.withProfileShift 0.3 (by norm_num [gear20])

/-- 高さ転位の例: `x = -0.3` の 40 歯（`gear20_shift` と対で和が 0）。 -/
noncomputable def gear40_shift : GearProfile :=
  gear40.withProfileShift (-0.3) (by norm_num [gear40])

theorem standard_design_gear20_shift : standard_design gear20_shift gear40_shift :=
  standard_design_withProfileShift gear20 gear40 0.3 (by norm_num [gear20]) (by norm_num [gear40])
    standard_design_gear20_gear40

/-- 具体例: 高さ転位ペアも標準中心距離 60 mm で噛み合う。 -/
theorem nominal_noRadialInterference_gear20_shift :
    NoRadialInterference gear20_shift gear40_shift
      (standardCenterDistance gear20_shift gear40_shift) :=
  nominal_noRadialInterference_withProfileShift gear20 gear40 0.3
    (by norm_num [gear20]) (by norm_num [gear40])
    standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

/-- 具体例: 中心距離は転位しても 60 mm のまま。 -/
theorem standardCenterDistance_gear20_shift :
    standardCenterDistance gear20_shift gear40_shift = 60 := by
  simp [standardCenterDistance, gear20_shift, gear40_shift, GearProfile.withProfileShift,
    gear20, gear40]
  norm_num

/-- 具体例: 高さ転位でも臨界公差は `L_max = m/4 = 0.5` mm。 -/
theorem L_max_gear20_shift : L_max gear20_shift gear40_shift = 0.5 := by
  unfold gear20_shift gear40_shift
  rw [show (0.5 : ℝ) = gear20.module / 4 by norm_num [gear20]]
  exact L_max_withProfileShift gear20 gear40 0.3 _ _ rfl rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

/-- 具体例: `x = +0.3` の転位で歯頂円半径が `m x = 0.6` mm 増える。 -/
theorem addendumRadius_gear20_shift :
    addendumRadius gear20_shift = addendumRadius gear20 + 0.6 := by
  rw [gear20_shift, addendumRadius_withProfileShift gear20 0.3 rfl]
  norm_num [gear20]

/-- 具体例: 歯高は転位しても変わらない。 -/
theorem toothHeight_gear20_shift :
    addendumRadius gear20_shift - dedendumRadius gear20_shift =
      addendumRadius gear20 - dedendumRadius gear20 := by
  rw [gear20_shift, addendumRadius_withProfileShift gear20 0.3 rfl,
    dedendumRadius_withProfileShift gear20 0.3 rfl]
  ring

/-- 具体例: 転位歯でも閉曲線歯廓の仮定が成り立つ。 -/
theorem closedToothHypotheses_gear20_shift : ClosedToothHypotheses gear20_shift :=
  closedToothHypotheses_withProfileShift gear20 0.3 _ gear20_addendumOffset
    (by norm_num [gear20]) cos_pressureAngle20_ge_three_quarters (by norm_num) rfl

/-- 具体例: 転位歯の 1 歯分外郭も閉曲線。 -/
theorem closedTooth_is_closed_gear20_shift :
    (closedToothCurve gear20_shift).γ 4 = (closedToothCurve gear20_shift).γ 0 :=
  closedTooth_is_closed gear20_shift

/-- 具体例: 転位歯の右フランクと歯頂アークは C⁰ で接続する。 -/
theorem closedTooth_join_at_one_gear20_shift :
    (closedToothCurve gear20_shift).γ 1 = addendumArcγ gear20_shift 0 :=
  closedTooth_join_at_one gear20_shift closedToothHypotheses_gear20_shift

/-- 具体例: 高さ転位ペアの伝達比も 2 : 1 のまま。 -/
theorem correctTransmission_gear20_shift :
    correctTransmission gear20_shift gear40_shift
      (standardCenterDistance gear20_shift gear40_shift) :=
  correctTransmission_withProfileShift gear20 gear40 0.3
    (by norm_num [gear20]) (by norm_num [gear40])
    standard_design_gear20_gear40
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset

end Example

end GearMesh2D
