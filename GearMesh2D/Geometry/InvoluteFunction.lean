import GearMesh2D.Geometry.GearProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# involute 関数 `inv α = tan α - α`

歯車の設計で使う involute 関数（インボリュート関数）とその基本性質。

転位量の和が 0 でない一般の転位歯車（角度転位）では、作用圧力角 `α_w` が

`inv α_w = inv α + 2 (x₁ + x₂) tan α / (z₁ + z₂)`

を満たすものとして決まり、作用中心距離は `a_w = a₀ cos α / cos α_w` になる。
ここではその土台として

* `[0, π/2)` 上の狭義単調増加（`strictMonoOn_involuteFunction`）
* 連続性と中間値の定理による解の存在（`exists_involuteFunction_eq`）
* 単調性からの一意性（`involuteFunction_inj`）

を示し、転位量の和が 0 のとき既存モデル（`a_w = a₀`）に一致すること、
転位量の和が正なら中心距離が広がることを証明する。

噛み合い定理そのものを `a_w` ベースに一般化するのは未着手で、
`Theorems/ProfileShiftMesh.lean` は引き続き `x₁ + x₂ = 0` を前提にしている。
-/

namespace GearMesh2D

open Real Set

/-- involute 関数 `inv α = tan α - α`。 -/
noncomputable def involuteFunction (α : ℝ) : ℝ := Real.tan α - α

@[simp] theorem involuteFunction_zero : involuteFunction 0 = 0 := by
  simp [involuteFunction]

/-- `[0, π/2)` 上で連続。 -/
theorem continuousOn_involuteFunction :
    ContinuousOn involuteFunction (Ico 0 (π / 2)) := by
  have hcos : ∀ y ∈ Ico (0 : ℝ) (π / 2), Real.cos y ≠ 0 := by
    intro y hy
    exact (Real.cos_pos_of_mem_Ioo
      (Ico_subset_Ioo_left (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hy)).ne'
  exact (Real.continuousOn_tan.mono (fun z hz => by
    simp only [Set.mem_ofPred_eq]
    exact hcos z hz)).sub continuousOn_id

/-- **`[0, π/2)` 上で狭義単調増加。** 導関数が `tan²α > 0`（`α > 0`）であることによる。 -/
theorem strictMonoOn_involuteFunction :
    StrictMonoOn involuteFunction (Ico 0 (π / 2)) := by
  have half_pi_pos : (0 : ℝ) < π / 2 := div_pos Real.pi_pos two_pos
  have hint : interior (Ico (0 : ℝ) (π / 2)) = Ioo 0 (π / 2) := interior_Ico
  have hcos : ∀ y ∈ Ico (0 : ℝ) (π / 2), 0 < Real.cos y := fun y hy =>
    Real.cos_pos_of_mem_Ioo (Ico_subset_Ioo_left (neg_lt_zero.mpr half_pi_pos) hy)
  have hderiv : ∀ y ∈ interior (Ico (0 : ℝ) (π / 2)), 0 < deriv involuteFunction y := by
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) (π / 2) := hint ▸ hy
    have hc : 0 < Real.cos y := hcos y (Ioo_subset_Ico_self hy')
    have hs : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy'.1 (by linarith [Real.pi_pos, hy'.2])
    have hd : deriv involuteFunction y = 1 / Real.cos y ^ 2 - 1 :=
      Real.deriv_tan_sub_id y hc.ne'
    rw [hd, sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sin_sq_add_cos_sq y]
  exact strictMonoOn_of_deriv_pos (convex_Ico 0 (π / 2)) continuousOn_involuteFunction hderiv

/-- `[0, π/2)` 上で単射。作用圧力角の一意性を与える。 -/
theorem involuteFunction_injOn : InjOn involuteFunction (Ico 0 (π / 2)) :=
  strictMonoOn_involuteFunction.injOn

theorem involuteFunction_nonneg {α : ℝ} (h0 : 0 ≤ α) (h : α < π / 2) :
    0 ≤ involuteFunction α := by
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  · have := strictMonoOn_involuteFunction ⟨le_rfl, div_pos Real.pi_pos two_pos⟩ ⟨h0, h⟩ h0'
    simpa using this.le

/-- 大小関係は involute 値の大小関係と一致する。 -/
theorem involuteFunction_le_iff {α β : ℝ} (hα : α ∈ Ico 0 (π / 2)) (hβ : β ∈ Ico 0 (π / 2)) :
    involuteFunction α ≤ involuteFunction β ↔ α ≤ β :=
  strictMonoOn_involuteFunction.le_iff_le hα hβ

/-- **中間値の定理による作用圧力角の存在。**

`β < π/2` で `inv β` が目標値以上なら、`[0, β]` 内に解がある。 -/
theorem exists_involuteFunction_eq {β y : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ involuteFunction β) :
    ∃ αw ∈ Icc 0 β, involuteFunction αw = y := by
  have hsub : Icc (0 : ℝ) β ⊆ Ico 0 (π / 2) := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hβ⟩
  have hcont : ContinuousOn involuteFunction (Icc 0 β) :=
    continuousOn_involuteFunction.mono hsub
  have hmem : y ∈ Icc (involuteFunction 0) (involuteFunction β) := by
    rw [involuteFunction_zero]; exact ⟨hy0, hy⟩
  exact intermediate_value_Icc hβ0 hcont hmem

/-- 作用圧力角の一意性。 -/
theorem involuteFunction_eq_unique {α β : ℝ} (hα : α ∈ Ico 0 (π / 2)) (hβ : β ∈ Ico 0 (π / 2))
    (h : involuteFunction α = involuteFunction β) : α = β :=
  involuteFunction_injOn hα hβ h

/-! ## 歯車ペアの作用圧力角と作用中心距離 -/

open GearProfile

/-- 転位歯車ペアの作用圧力角が満たすべき条件。

`inv α_w = inv α + 2 (x₁ + x₂) tan α / (z₁ + z₂)` -/
def IsWorkingPressureAngle (g₁ g₂ : GearProfile) (αw : ℝ) : Prop :=
  αw ∈ Ico 0 (π / 2) ∧
    involuteFunction αw =
      involuteFunction g₁.pressureAngle +
        2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
          ((g₁.teeth : ℝ) + (g₂.teeth : ℝ))

theorem pressureAngle_mem_Ico (g : GearProfile) : g.pressureAngle ∈ Ico 0 (π / 2) :=
  ⟨g.pressureAngle_pos.le, g.pressureAngle_lt_pi_div_two⟩

/-- **転位量の和が 0 なら作用圧力角は基準圧力角に一致する。** -/
theorem workingPressureAngle_eq_pressureAngle (g₁ g₂ : GearProfile) {αw : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw)
    (hx : g₁.profileShift + g₂.profileShift = 0) :
    αw = g₁.pressureAngle := by
  refine involuteFunction_eq_unique h.1 (pressureAngle_mem_Ico g₁) ?_
  rw [h.2, hx]
  ring

/-- 転位量の和が 0 のときは基準圧力角がそのまま作用圧力角（存在の自明な場合）。 -/
theorem isWorkingPressureAngle_pressureAngle (g₁ g₂ : GearProfile)
    (hx : g₁.profileShift + g₂.profileShift = 0) :
    IsWorkingPressureAngle g₁ g₂ g₁.pressureAngle := by
  refine ⟨pressureAngle_mem_Ico g₁, ?_⟩
  rw [hx]
  ring

/-- **作用圧力角の存在（目標値が非負なら足りる）。**

`inv α_w` の目標値が `[0, inv β]` に入っていれば、作用圧力角が `[0, β]` の中に
存在する。中間値の定理による。転位量の和が負でも、目標値が非負なら使える。 -/
theorem exists_workingPressureAngle' (g₁ g₂ : GearProfile) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < π / 2)
    (hy0 : 0 ≤ involuteFunction g₁.pressureAngle +
        2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
          ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)))
    (hle : involuteFunction g₁.pressureAngle +
        2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
          ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)) ≤ involuteFunction β) :
    ∃ αw, IsWorkingPressureAngle g₁ g₂ αw ∧ αw ∈ Icc 0 β := by
  obtain ⟨αw, hmem, heq⟩ := exists_involuteFunction_eq hβ0 hβ hy0 hle
  exact ⟨αw, ⟨⟨hmem.1, lt_of_le_of_lt hmem.2 hβ⟩, heq⟩, hmem⟩

/-- **作用圧力角の存在。**

転位量の和が非負で、`β < π/2` の involute 値が目標値以上なら、
作用圧力角が `[0, β]` の中に存在する。中間値の定理による。 -/
theorem exists_workingPressureAngle (g₁ g₂ : GearProfile) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < π / 2)
    (hx : 0 ≤ g₁.profileShift + g₂.profileShift)
    (hle : involuteFunction g₁.pressureAngle +
        2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
          ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)) ≤ involuteFunction β) :
    ∃ αw, IsWorkingPressureAngle g₁ g₂ αw ∧ αw ∈ Icc 0 β := by
  have htan : 0 ≤ Real.tan g₁.pressureAngle :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two g₁.pressureAngle_pos
      g₁.pressureAngle_lt_pi_div_two).le
  have hz : (0 : ℝ) < (g₁.teeth : ℝ) + (g₂.teeth : ℝ) := by
    have h₁ : (0 : ℝ) < (g₁.teeth : ℝ) := by exact_mod_cast g₁.teeth_pos
    have h₂ : (0 : ℝ) < (g₂.teeth : ℝ) := by exact_mod_cast g₂.teeth_pos
    linarith
  have hy0 : 0 ≤ involuteFunction g₁.pressureAngle +
      2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
        ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)) := by
    have h₁ := involuteFunction_nonneg g₁.pressureAngle_pos.le g₁.pressureAngle_lt_pi_div_two
    have h₂ : 0 ≤ 2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
        ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)) := by positivity
    linarith
  exact exists_workingPressureAngle' g₁ g₂ hβ0 hβ hy0 hle

/-- 作用圧力角は一意。 -/
theorem workingPressureAngle_unique (g₁ g₂ : GearProfile) {αw αw' : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw) (h' : IsWorkingPressureAngle g₁ g₂ αw') :
    αw = αw' :=
  involuteFunction_eq_unique h.1 h'.1 (h.2.trans h'.2.symm)

/-- 作用中心距離 `a_w = a₀ cos α / cos α_w`。 -/
noncomputable def workingCenterDistance (g₁ g₂ : GearProfile) (αw : ℝ) : ℝ :=
  standardCenterDistance g₁ g₂ * Real.cos g₁.pressureAngle / Real.cos αw

/-- **転位量の和が 0 なら作用中心距離は標準中心距離に一致する。**

`Theorems/ProfileShiftMesh.lean` が標準中心距離のまま議論できる根拠。 -/
theorem workingCenterDistance_eq_standard (g₁ g₂ : GearProfile) {αw : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw)
    (hx : g₁.profileShift + g₂.profileShift = 0) :
    workingCenterDistance g₁ g₂ αw = standardCenterDistance g₁ g₂ := by
  have hαw : αw = g₁.pressureAngle := workingPressureAngle_eq_pressureAngle g₁ g₂ h hx
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  unfold workingCenterDistance
  rw [hαw]
  field_simp

/-- **転位量の和が正なら作用中心距離は標準中心距離より大きい。**

正の転位は歯車を押し広げる、という設計上の事実。 -/
theorem standardCenterDistance_le_workingCenterDistance (g₁ g₂ : GearProfile) {αw : ℝ}
    (h : IsWorkingPressureAngle g₁ g₂ αw)
    (hx : 0 ≤ g₁.profileShift + g₂.profileShift) :
    standardCenterDistance g₁ g₂ ≤ workingCenterDistance g₁ g₂ αw := by
  have hcos : 0 < Real.cos g₁.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g₁.pressureAngle_pos, Real.pi_pos],
      g₁.pressureAngle_lt_pi_div_two⟩
  have hcosw : 0 < Real.cos αw :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1.1, Real.pi_pos], h.1.2⟩
  have htan : 0 ≤ Real.tan g₁.pressureAngle :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two g₁.pressureAngle_pos
      g₁.pressureAngle_lt_pi_div_two).le
  have hz : (0 : ℝ) < (g₁.teeth : ℝ) + (g₂.teeth : ℝ) := by
    have h₁ : (0 : ℝ) < (g₁.teeth : ℝ) := by exact_mod_cast g₁.teeth_pos
    have h₂ : (0 : ℝ) < (g₂.teeth : ℝ) := by exact_mod_cast g₂.teeth_pos
    linarith
  -- `inv α ≤ inv α_w` から `α ≤ α_w`、したがって `cos α_w ≤ cos α`
  have hinv : involuteFunction g₁.pressureAngle ≤ involuteFunction αw := by
    rw [h.2]
    have : 0 ≤ 2 * (g₁.profileShift + g₂.profileShift) * Real.tan g₁.pressureAngle /
        ((g₁.teeth : ℝ) + (g₂.teeth : ℝ)) := by positivity
    linarith
  have hle : g₁.pressureAngle ≤ αw :=
    (involuteFunction_le_iff (pressureAngle_mem_Ico g₁) h.1).mp hinv
  have hcos_le : Real.cos αw ≤ Real.cos g₁.pressureAngle := by
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi g₁.pressureAngle_pos.le
        (by linarith [h.1.2, Real.pi_pos]) hlt).le
  have ha₀ : 0 ≤ standardCenterDistance g₁ g₂ := by
    unfold standardCenterDistance
    have h₁ : (0 : ℝ) ≤ (g₁.teeth : ℝ) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ (g₂.teeth : ℝ) := Nat.cast_nonneg _
    have := g₁.module_pos
    positivity
  unfold workingCenterDistance
  rw [le_div_iff₀ hcosw]
  nlinarith [ha₀, hcos_le, hcosw]

end GearMesh2D
