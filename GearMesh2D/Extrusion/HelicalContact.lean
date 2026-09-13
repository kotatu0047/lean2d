import GearMesh2D.Extrusion.Helical
import GearMesh2D.Meshing.LineOfAction
import GearMesh2D.Tolerance.Backlash

/-!
# 重なりかみあい率と総かみあい率

はすば歯車では、歯が歯幅方向にねじれている分だけ接触が「ずれて」始まる。
歯幅 `b`、ねじれ率 `k`（単位高さあたりの回転）なら、上端と下端で接触点は
作用線上を `r_b k b` だけずれるので、基礎円ピッチで測った

`ε_β = r_b k b / p_b`（重なりかみあい率）

が横断面のかみあい率 `ε_α` に上乗せされる。総かみあい率 `ε_γ = ε_α + ε_β` が
1 以上なら、**横断面だけでは接触が途切れる場合でも、歯幅のどこかの高さで
必ず接触している**。これがはすば歯車を使う主な理由のひとつ。
-/

namespace GearMesh2D

open GearProfile

/-! ## 区間の被覆（ずれを許した版） -/

/-- **長さ `D` のずれを許せば、`p ≤ L + D` で接触区間が覆える。**

`Meshing/ContactRatio.lean` の `exists_mem_contactInterval`（`D = 0` の場合）の
一般化。 -/
theorem exists_shift_mem_contactInterval {p L D s : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (h : p ≤ L + D) :
    ∃ d ∈ Set.Icc (0 : ℝ) D, ∃ n : ℤ, s + d ∈ contactInterval p L n := by
  set n₀ : ℤ := ⌈s / p⌉ with hn₀
  have h1 : s ≤ (n₀ : ℝ) * p := by
    have hc := Int.le_ceil (s / p)
    rw [hn₀, ← div_le_iff₀ hp]
    exact hc
  have h2 : (n₀ : ℝ) * p < s + p := by
    have hc := Int.ceil_lt_add_one (s / p)
    rw [hn₀]
    have := mul_lt_mul_of_pos_right hc hp
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at this
    exact this
  rcases le_or_gt ((n₀ : ℝ) * p) (s + D) with hcase | hcase
  · refine ⟨(n₀ : ℝ) * p - s, ⟨by linarith, by linarith⟩, n₀, ?_⟩
    rw [contactInterval, Set.mem_Icc]
    constructor <;> linarith
  · refine ⟨0, ⟨le_rfl, hD⟩, n₀ - 1, ?_⟩
    rw [contactInterval, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hcase, h1, h2, h]

/-! ## 重なりかみあい率 -/

/-- 重なりかみあい率 `ε_β = r_b k b / p_b`。 -/
noncomputable def overlapRatio (g : GearProfile) (k b : ℝ) : ℝ :=
  baseRadius g * k * b / basePitch g

/-- 総かみあい率 `ε_γ = ε_α + ε_β`。 -/
noncomputable def totalContactRatio (g₁ g₂ : GearProfile) (a αw k b : ℝ) : ℝ :=
  contactRatio g₁ g₂ a αw + overlapRatio g₁ k b

theorem one_le_totalContactRatio_iff (g₁ g₂ : GearProfile) (a αw k b : ℝ) :
    1 ≤ totalContactRatio g₁ g₂ a αw k b ↔
      basePitch g₁ ≤ lengthOfAction g₁ g₂ a αw + baseRadius g₁ * k * b := by
  unfold totalContactRatio contactRatio overlapRatio
  rw [← add_div, le_div_iff₀ (basePitch_pos g₁), one_mul]

/-- 平歯車（`k = 0`）では総かみあい率は横断面のかみあい率に一致する。 -/
theorem totalContactRatio_zero (g₁ g₂ : GearProfile) (a αw b : ℝ) :
    totalContactRatio g₁ g₂ a αw 0 b = contactRatio g₁ g₂ a αw := by
  unfold totalContactRatio overlapRatio
  simp

/-- **ねじれ角 `β` での重なりかみあい率は `ε_β = b tan β / (π m)`。**

ねじれ率とねじれ角の関係は `k = tan β / r_p`。 -/
theorem overlapRatio_of_helixAngle (g : GearProfile) (β b : ℝ) :
    overlapRatio g (Real.tan β / pitchRadius g) b = b * Real.tan β / circularPitch g := by
  have hz : (0 : ℝ) < (g.teeth : ℝ) := by exact_mod_cast g.teeth_pos
  have hm := g.module_pos
  have hp : pitchRadius g ≠ 0 := by
    unfold pitchRadius; positivity
  have hcos : Real.cos g.pressureAngle ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩).ne'
  unfold overlapRatio baseRadius basePitch circularPitch
  field_simp

/-! ## 接触の連続性 -/

/-- **総かみあい率が 1 以上なら、歯幅のどこかの高さで必ず接触している。**

横断面のかみあい率 `ε_α` が 1 未満でも、重なりかみあい率 `ε_β` が補えば
接触は途切れない。`Meshing/ContactRatio.lean` の
`exists_contact_of_one_le_contactRatio`（平歯車）のはすば版。 -/
theorem exists_contact_of_one_le_totalContactRatio (g₁ g₂ : GearProfile) (a αw k b : ℝ)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hL : 0 ≤ lengthOfAction g₁ g₂ a αw)
    (h : 1 ≤ totalContactRatio g₁ g₂ a αw k b) (s : ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) b, ∃ n : ℤ,
      s + baseRadius g₁ * k * z ∈
        contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) n := by
  have hrb := baseRadius_pos g₁
  have hD : 0 ≤ baseRadius g₁ * k * b := by positivity
  obtain ⟨d, ⟨hd0, hdD⟩, n, hn⟩ :=
    exists_shift_mem_contactInterval (s := s) (basePitch_pos g₁) hL hD
      ((one_le_totalContactRatio_iff g₁ g₂ a αw k b).mp h)
  rcases eq_or_lt_of_le hk with hk0 | hkpos
  · refine ⟨0, ⟨le_rfl, hb⟩, n, ?_⟩
    have hd : d = 0 := le_antisymm (by rw [← hk0] at hdD; simpa using hdD) hd0
    rw [← hk0]
    simpa [hd] using hn
  · refine ⟨d / (baseRadius g₁ * k), ⟨by positivity, ?_⟩, n, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith [hdD]
    · rw [show baseRadius g₁ * k * (d / (baseRadius g₁ * k)) = d by
        field_simp]
      exact hn

/-- **はすば歯車では、横断面のかみあい率が 1 未満でも接触が途切れない。**

`ε_α < 1` でも `ε_β ≥ 1 - ε_α` なら成り立つ、という形で述べたもの。 -/
theorem exists_contact_of_overlapRatio_ge (g₁ g₂ : GearProfile) (a αw k b : ℝ)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hL : 0 ≤ lengthOfAction g₁ g₂ a αw)
    (h : 1 - contactRatio g₁ g₂ a αw ≤ overlapRatio g₁ k b) (s : ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) b, ∃ n : ℤ,
      s + baseRadius g₁ * k * z ∈
        contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) n :=
  exists_contact_of_one_le_totalContactRatio g₁ g₂ a αw k b hk hb hL
    (by unfold totalContactRatio; linarith) s

end GearMesh2D
