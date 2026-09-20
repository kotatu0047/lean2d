import GearMesh2D.Tolerance.Backlash
import GearMesh2D.Tolerance.MeasuredToothThickness

/-!
# バックラッシュが正であることの保証（円周方向の主定理）

`Tolerance/Backlash.lean` はバックラッシュの**絶対値の上界**を出すだけだった。
実務で要るのは向きのある主張、すなわち

> 設計上の歯厚減少 `Δs` が誤差予算以上なら、バックラッシュは必ず正（噛み込まない）

である。ここではそれを証明する。

## 誤差の内訳

円周方向に効くのは 3 つ。

| 記号 | 出どころ | 扱い |
|---|---|---|
| `π L_profile` | 歯廓曲線の偏差 | `curveToothThicknessBudget`（幾何から導出） |
| `F_p` | 累積ピッチ誤差 | **仮定**（JIS は精度等級から直接与える。ここでは導出しない） |
| `2 Δa tan α` | 中心距離の誤差 | **一次近似**（厳密形は `Tolerance/WorkingBacklash.lean`） |

`F_p` は `GearProfile` の対称性（`z` 回対称）の中では導出できない。書かずに
済ませると **暗黙に `F_p = 0` を主張することになる** ので、仮定として明示的に
受け取る形にした。

中心距離の項は `Tolerance/WorkingBacklash.lean` で作用ピッチ円の幾何から
**導出した**。厳密には `2 a (inv α_w − inv α)`（`cos α_w = a₀ cos α / a`）で、
`2 Δa tan α` はその一次近似にあたる。

> **近似の向きに注意。**数値で見ると `2 Δa tan α ≤ 2 a (inv α_w − inv α)` で、
> 一次近似は厳密値を**下から**押さえる（`m = 2`, `α = 20°`, `Δa = ±0.05` で
> 相対 0.4%）。したがって下界（噛み込まない側）では安全側だが、**上界
> （ガタの側）では楽観的**になる。そのため `gearcad verify` が生成する定理は
> 一次近似ではなく `workingBacklash` の厳密形を使う。ここの `backlashAt` は
> 一次近似のモデルとして残してある。

## 中心距離の符号

`Δa > 0`（穴が広い）ならバックラッシュは増え、`Δa < 0` なら噛み込む。

## 両側で見る

噛み込まないことだけでなく、**ガタが出すぎないこと**も要る（逆転時の打音、
位置決め誤差、歯面の衝撃）。旧 JIS B 1703（1999 年廃止）のバックラッシュ表が
最小値と最大値の両方を規定していたのと同じで、ここでも

* 下界 `le_backlashAt` / `backlash_nonneg_of_budget`（`Δa_min` を使う）
* 上界 `backlashAt_le` / `backlash_le_of_budget`（`Δa_max` を使う）
* 両側 `backlash_mem_of_budget`

を用意する。下界と上界は誤差予算 `B₁ + B₂` の符号だけが違う。

## 単位の方向

ここで扱う `j` は **円周方向バックラッシュ `j_t`** で、旧 JIS B 1703 の表と
直接比較できる。歯形公差 `L_profile` は歯面の法線方向の量なので、同じ不等式に
2 つの方向が混ざっている。`1 / cos α` が掛かるのは `L_profile` 側だけ。
-/

namespace GearMesh2D

open GearProfile

/-- 中心距離 `a` でのバックラッシュ `j = (π m - s₁ - s₂) + 2(a - a₀) tan α`。

第 2 項は中心距離が標準値から `Δa = a - a₀` ずれたときの周方向の増分で、
業界で使われる線形近似。**定理ではなくモデルの定義**（この項を導出するには
作用圧力角の変化を追う必要があり、`Theorems/AngleShiftMesh.lean` の
`workingCenterDistance` と繋ぐのが本筋）。 -/
noncomputable def backlashAt (g₁ g₂ : GearProfile) (a s₁ s₂ : ℝ) : ℝ :=
  circumferentialBacklash g₁ s₁ s₂ +
    2 * (a - standardCenterDistance g₁ g₂) * Real.tan g₁.pressureAngle

theorem backlashAt_eq (g₁ g₂ : GearProfile) (a s₁ s₂ : ℝ) :
    backlashAt g₁ g₂ a s₁ s₂ = circularPitch g₁ - s₁ - s₂ +
      2 * (a - standardCenterDistance g₁ g₂) * Real.tan g₁.pressureAngle := rfl

/-- 標準中心距離なら中心距離の項は消える。 -/
theorem backlashAt_standard (g₁ g₂ : GearProfile) (s₁ s₂ : ℝ) :
    backlashAt g₁ g₂ (standardCenterDistance g₁ g₂) s₁ s₂ =
      circumferentialBacklash g₁ s₁ s₂ := by
  unfold backlashAt
  simp

/-- **保証されるバックラッシュの下界。**

実測歯厚 `s_i` が設計歯厚から `B_i` 以内、中心距離が `a₀ + Δa` 以上なら、
バックラッシュは `Δs₁ + Δs₂ - (B₁ + B₂) + 2 Δa tan α` 以上ある。 -/
theorem le_backlashAt (g₁ g₂ : GearProfile) (a s₁ s₂ B₁ B₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle) :
    g₁.toothThinning + g₂.toothThinning - (B₁ + B₂) + 2 * Δa * Real.tan g₁.pressureAngle ≤
      backlashAt g₁ g₂ a s₁ s₂ := by
  have hs₁ : pitchToothThickness g₁ = Real.pi * g₁.module / 2 - g₁.toothThinning := by
    unfold pitchToothThickness; rw [hx₁]; ring
  have hs₂ : pitchToothThickness g₂ = Real.pi * g₁.module / 2 - g₂.toothThinning := by
    unfold pitchToothThickness; rw [hx₂, ← hm]; ring
  have hb₁ := (abs_le.mp h₁).2
  have hb₂ := (abs_le.mp h₂).2
  rw [hs₁] at hb₁
  rw [hs₂] at hb₂
  have hcd : 2 * Δa * Real.tan g₁.pressureAngle ≤
      2 * (a - standardCenterDistance g₁ g₂) * Real.tan g₁.pressureAngle := by
    nlinarith [ha, htan]
  unfold backlashAt circumferentialBacklash circularPitch
  linarith

/-- **保証されるバックラッシュの上界。**

`le_backlashAt` の鏡像。中心距離が `a₀ + Δa` 以下なら、バックラッシュは
`Δs₁ + Δs₂ + (B₁ + B₂) + 2 Δa tan α` 以下に収まる。

噛み込まないことだけでなく **ガタが出すぎないこと** も要る（逆転時の打音、
位置決め誤差、歯面の衝撃）。下界と上界で `B₁ + B₂` の符号だけが違う。 -/
theorem backlashAt_le (g₁ g₂ : GearProfile) (a s₁ s₂ B₁ B₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (ha : a ≤ standardCenterDistance g₁ g₂ + Δa)
    (htan : 0 ≤ Real.tan g₁.pressureAngle) :
    backlashAt g₁ g₂ a s₁ s₂ ≤
      g₁.toothThinning + g₂.toothThinning + (B₁ + B₂) +
        2 * Δa * Real.tan g₁.pressureAngle := by
  have hs₁ : pitchToothThickness g₁ = Real.pi * g₁.module / 2 - g₁.toothThinning := by
    unfold pitchToothThickness; rw [hx₁]; ring
  have hs₂ : pitchToothThickness g₂ = Real.pi * g₁.module / 2 - g₂.toothThinning := by
    unfold pitchToothThickness; rw [hx₂, ← hm]; ring
  have hb₁ := (abs_le.mp h₁).1
  have hb₂ := (abs_le.mp h₂).1
  rw [hs₁] at hb₁
  rw [hs₂] at hb₂
  have hcd : 2 * (a - standardCenterDistance g₁ g₂) * Real.tan g₁.pressureAngle ≤
      2 * Δa * Real.tan g₁.pressureAngle := by
    nlinarith [ha, htan]
  unfold backlashAt circumferentialBacklash circularPitch
  linarith

/-- **円周方向の主定理: 歯厚減少が誤差予算以上ならバックラッシュは正。**

`B₁`, `B₂` には歯形公差の寄与 `π L_profile` と累積ピッチ誤差 `F_p` を
まとめて入れる。中心距離は最悪側 `Δa`（負なら噛み込む向き）で評価する。 -/
theorem backlash_nonneg_of_budget (g₁ g₂ : GearProfile) (a s₁ s₂ B₁ B₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hbudget : B₁ + B₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle) :
    0 ≤ backlashAt g₁ g₂ a s₁ s₂ := by
  have := le_backlashAt g₁ g₂ a s₁ s₂ B₁ B₂ Δa hm hx₁ hx₂ h₁ h₂ ha htan
  linarith

/-- **歯形公差と累積ピッチ誤差に分けた版（設計で使う形）。**

`Δs₁ + Δs₂ + 2 Δa tan α ≥ π(L₁ + L₂) + F_p₁ + F_p₂` なら噛み込まない。
`F_p` は精度等級から与える仮定で、定理からは導かれない。 -/
theorem backlash_nonneg_of_profile_and_pitch_error
    (g₁ g₂ : GearProfile) (a s₁ s₂ L₁ L₂ Fp₁ Fp₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ curveToothThicknessBudget L₁ + Fp₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ curveToothThicknessBudget L₂ + Fp₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hbudget : Real.pi * (L₁ + L₂) + Fp₁ + Fp₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle) :
    0 ≤ backlashAt g₁ g₂ a s₁ s₂ := by
  refine backlash_nonneg_of_budget g₁ g₂ a s₁ s₂ _ _ Δa hm hx₁ hx₂ h₁ h₂ ha htan ?_
  rw [curveToothThicknessBudget_eq, curveToothThicknessBudget_eq]
  linarith

/-- **歯形公差が半径以下のときの版（係数 `2π/3`）。**

`Tolerance/ToothThickness.lean` の `arc_le_of_dist_le_of_le_radius` により、
弦が半径以下なら中心角が `π/3` に制限されて予算が 1.5 倍に広がる。
歯車では `L ≤ r_p` は自明なので、実務ではこちらを使う。 -/
theorem backlash_nonneg_of_profile_and_pitch_error_tight
    (g₁ g₂ : GearProfile) (a s₁ s₂ L₁ L₂ Fp₁ Fp₂ Δa : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ curveToothThicknessBudgetTight L₁ + Fp₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ curveToothThicknessBudgetTight L₂ + Fp₂)
    (ha : standardCenterDistance g₁ g₂ + Δa ≤ a)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hbudget : 2 * Real.pi / 3 * (L₁ + L₂) + Fp₁ + Fp₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle) :
    0 ≤ backlashAt g₁ g₂ a s₁ s₂ := by
  refine backlash_nonneg_of_budget g₁ g₂ a s₁ s₂ _ _ Δa hm hx₁ hx₂ h₁ h₂ ha htan ?_
  rw [curveToothThicknessBudgetTight_eq, curveToothThicknessBudgetTight_eq]
  linarith

/-- **バックラッシュが上限以下に収まる条件。** -/
theorem backlash_le_of_budget (g₁ g₂ : GearProfile) (a s₁ s₂ B₁ B₂ Δa jmax : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (ha : a ≤ standardCenterDistance g₁ g₂ + Δa)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hbudget : g₁.toothThinning + g₂.toothThinning + (B₁ + B₂) +
      2 * Δa * Real.tan g₁.pressureAngle ≤ jmax) :
    backlashAt g₁ g₂ a s₁ s₂ ≤ jmax := by
  have := backlashAt_le g₁ g₂ a s₁ s₂ B₁ B₂ Δa hm hx₁ hx₂ h₁ h₂ ha htan
  linarith

/-- **両側の主定理: バックラッシュは `[j_min, j_max]` に入る。**

旧 JIS B 1703（1999 年廃止）のバックラッシュ表が最小値と最大値の両方を
規定していたのと同じ形。中心距離の誤差は下側 `Δa_min`・上側 `Δa_max` を
別々に取る（穴が狭いと噛み込み、広いとガタが出る）。 -/
theorem backlash_mem_of_budget (g₁ g₂ : GearProfile) (a s₁ s₂ B₁ B₂ Δamin Δamax : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ B₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ B₂)
    (halo : standardCenterDistance g₁ g₂ + Δamin ≤ a)
    (hahi : a ≤ standardCenterDistance g₁ g₂ + Δamax)
    (htan : 0 ≤ Real.tan g₁.pressureAngle) :
    g₁.toothThinning + g₂.toothThinning - (B₁ + B₂) +
        2 * Δamin * Real.tan g₁.pressureAngle ≤ backlashAt g₁ g₂ a s₁ s₂ ∧
      backlashAt g₁ g₂ a s₁ s₂ ≤
        g₁.toothThinning + g₂.toothThinning + (B₁ + B₂) +
          2 * Δamax * Real.tan g₁.pressureAngle :=
  ⟨le_backlashAt g₁ g₂ a s₁ s₂ B₁ B₂ Δamin hm hx₁ hx₂ h₁ h₂ halo htan,
    backlashAt_le g₁ g₂ a s₁ s₂ B₁ B₂ Δamax hm hx₁ hx₂ h₁ h₂ hahi htan⟩

/-- 歯形公差と累積ピッチ誤差に分けた両側版（`L ≤ r_p` で締めた係数）。 -/
theorem backlash_mem_of_profile_and_pitch_error_tight
    (g₁ g₂ : GearProfile) (a s₁ s₂ L₁ L₂ Fp₁ Fp₂ Δamin Δamax jmin jmax : ℝ)
    (hm : g₁.module = g₂.module)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (h₁ : |s₁ - pitchToothThickness g₁| ≤ curveToothThicknessBudgetTight L₁ + Fp₁)
    (h₂ : |s₂ - pitchToothThickness g₂| ≤ curveToothThicknessBudgetTight L₂ + Fp₂)
    (halo : standardCenterDistance g₁ g₂ + Δamin ≤ a)
    (hahi : a ≤ standardCenterDistance g₁ g₂ + Δamax)
    (htan : 0 ≤ Real.tan g₁.pressureAngle)
    (hlo : jmin ≤ g₁.toothThinning + g₂.toothThinning -
      (2 * Real.pi / 3 * (L₁ + L₂) + Fp₁ + Fp₂) + 2 * Δamin * Real.tan g₁.pressureAngle)
    (hhi : g₁.toothThinning + g₂.toothThinning +
      (2 * Real.pi / 3 * (L₁ + L₂) + Fp₁ + Fp₂) +
        2 * Δamax * Real.tan g₁.pressureAngle ≤ jmax) :
    jmin ≤ backlashAt g₁ g₂ a s₁ s₂ ∧ backlashAt g₁ g₂ a s₁ s₂ ≤ jmax := by
  obtain ⟨hL, hH⟩ := backlash_mem_of_budget g₁ g₂ a s₁ s₂ _ _ Δamin Δamax
    hm hx₁ hx₂ h₁ h₂ halo hahi htan
  rw [curveToothThicknessBudgetTight_eq, curveToothThicknessBudgetTight_eq] at hL hH
  exact ⟨by linarith, by linarith⟩

/-- **歯形公差の上限（円周方向の `L_max`）。**

歯厚減少・中心距離・累積ピッチ誤差が決まれば、許せる歯形公差が決まる。
半径方向の `L_max = m/4` と並べて読むための形。 -/
noncomputable def profileToleranceBudget (g₁ g₂ : GearProfile) (Fp₁ Fp₂ Δa : ℝ) : ℝ :=
  (g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle - Fp₁ - Fp₂) /
    Real.pi

/-- `L₁ + L₂ ≤ profileToleranceBudget` なら予算条件が満たされる。 -/
theorem budget_of_le_profileToleranceBudget (g₁ g₂ : GearProfile) (L₁ L₂ Fp₁ Fp₂ Δa : ℝ)
    (h : L₁ + L₂ ≤ profileToleranceBudget g₁ g₂ Fp₁ Fp₂ Δa) :
    Real.pi * (L₁ + L₂) + Fp₁ + Fp₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle := by
  have hpi := Real.pi_pos
  unfold profileToleranceBudget at h
  rw [le_div_iff₀ hpi] at h
  nlinarith [h, hpi]

/-- 締めた版の歯形公差の上限（`profileToleranceBudget` の 1.5 倍）。 -/
noncomputable def profileToleranceBudgetTight (g₁ g₂ : GearProfile) (Fp₁ Fp₂ Δa : ℝ) : ℝ :=
  (g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle - Fp₁ - Fp₂) * 3 /
    (2 * Real.pi)

theorem budget_of_le_profileToleranceBudgetTight (g₁ g₂ : GearProfile) (L₁ L₂ Fp₁ Fp₂ Δa : ℝ)
    (h : L₁ + L₂ ≤ profileToleranceBudgetTight g₁ g₂ Fp₁ Fp₂ Δa) :
    2 * Real.pi / 3 * (L₁ + L₂) + Fp₁ + Fp₂ ≤
      g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle := by
  have hpi := Real.pi_pos
  unfold profileToleranceBudgetTight at h
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith [h, hpi]

/-- 締めた上限は元の上限の 1.5 倍（予算が正のとき）。 -/
theorem profileToleranceBudget_le_tight (g₁ g₂ : GearProfile) (Fp₁ Fp₂ Δa : ℝ)
    (h : 0 ≤ g₁.toothThinning + g₂.toothThinning + 2 * Δa * Real.tan g₁.pressureAngle -
      Fp₁ - Fp₂) :
    profileToleranceBudget g₁ g₂ Fp₁ Fp₂ Δa ≤ profileToleranceBudgetTight g₁ g₂ Fp₁ Fp₂ Δa := by
  have hpi := Real.pi_pos
  unfold profileToleranceBudget profileToleranceBudgetTight
  rw [div_le_div_iff₀ hpi (by linarith)]
  nlinarith [h, hpi]

/-! ## 具体例: `m = 2`, `z = 20 × 40`, 歯厚減少 `Δs = 0.05` mm/歯車

JIS の標準バックラッシュ 0.10 mm を歯厚減少で作る設計。半径方向の
`L_max = m/4 = 0.5` mm と並べると、円周方向がどれだけタイトかが見える。 -/

namespace Example

open GearProfile

/-- 歯厚を `0.05` mm 薄く切った 20 歯（`Theorems/NominalMesh.lean` の `gear20`）。 -/
noncomputable def thinned (g : GearProfile) : GearProfile := g.withToothThinning 0.05

theorem toothThinning_thinned (g : GearProfile) : (thinned g).toothThinning = 0.05 := rfl

/-- 中心距離が設計どおり・累積ピッチ誤差 0 のとき、歯形公差の予算は `0.1 / π` mm。

半径方向の `L_max = m/4 = 0.5` mm に対して **約 16 分の 1**。 -/
theorem profileToleranceBudget_thinned (g₁ g₂ : GearProfile) :
    profileToleranceBudget (thinned g₁) (thinned g₂) 0 0 0 = 0.1 / Real.pi := by
  unfold profileToleranceBudget thinned
  simp
  ring

/-- **中心距離誤差だけで予算を食い潰す例。**

`Δa = -0.2` mm（プリントしたハウジングの穴間距離で普通に出る量）だと、
`2 Δa tan α ≈ -0.145` mm で歯厚減少 `0.1` mm を超えるので、
歯形公差の予算は負になる（どんなに歯形が正確でも噛み込む）。 -/
theorem profileToleranceBudget_neg_of_centerDistance (g₁ g₂ : GearProfile)
    (htan : 0.36 ≤ Real.tan g₁.pressureAngle) :
    profileToleranceBudget (thinned g₁) (thinned g₂) 0 0 (-0.2) < 0 := by
  have hpi := Real.pi_pos
  unfold profileToleranceBudget thinned
  rw [div_neg_iff]
  right
  refine ⟨?_, hpi⟩
  simp only [withToothThinning_toothThinning, withToothThinning_pressureAngle]
  nlinarith [htan]

end Example

end GearMesh2D
