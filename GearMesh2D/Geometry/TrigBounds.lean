import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# 三角関数・逆正接の多項式評価

パラメータごとの数値判定（`Theorems/NumericBridge.lean`）で使う、
`sin` / `cos` / `arctan` の上下界を Taylor 展開の打ち切りで与える。

Mathlib にあるのは `1 - x²/2 ≤ cos x`（`one_sub_sq_div_two_le_cos`）、
`x - x³/6 ≤ sin x`（`sin_ge_sub_cube`）、および 4 次・5 次の誤差評価
（`cos_bound` / `sin_bound`、`|x| ≤ 1` が必要）まで。ここではそこから
**次数を 1 つずつ上げる** 形で、`|x| ≤ 1` の制約なしの評価を積み上げる。

```
cos x ≥ 1 - x²/2                     （Mathlib）
  ⟹ cos x ≤ 1 - x²/2 + x⁴/24        （積分して符号を反転）
  ⟹ sin x ≤ x - x³/6 + x⁵/120
  ⟹ cos x ≥ 1 - x²/2 + x⁴/24 - x⁶/720
```

圧力角 20° 程度では最後の評価で `cos` が小数 6 桁まで合う。

`arctan` については、凹性から出る接線の評価
`arctan t ≤ π/4 + (t-1)/2` を用意する。`t ≈ 1` の近くで
交代級数の打ち切りよりはるかに鋭く、歯先が「尖る」ことを示すのに要る。
-/

namespace GearMesh2D

open Real

/-- `f 0 = 0` かつ `[0, ∞)` で `f' ≥ 0` なら `f ≥ 0`。 -/
private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => ((hd y).continuousAt).continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact hf' y (le_of_lt hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [h0] at this

/-! ## `cos` の 4 次上界 -/

/-- **`cos x ≤ 1 - x²/2 + x⁴/24`**（`x ≥ 0`）。導関数は `sin x - (x - x³/6) ≥ 0`。 -/
theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y := by
    intro w hw
    refine nonneg_of_deriv_nonneg (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
      (f' := fun y => Real.sin y - (y - y ^ 3 / 6)) ?_ (by simp) ?_ hw
    · intro y
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
        have h := (hasDerivAt_pow 2 y).div_const 2
        norm_num at h
        exact h
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (y ^ 3 / 6) y := by
        have h := (hasDerivAt_pow 4 y).div_const (24 : ℝ)
        norm_num at h
        have e : (4 : ℝ) * y ^ 3 / 24 = y ^ 3 / 6 := by ring
        rwa [e] at h
      have hc : HasDerivAt Real.cos (-Real.sin y) y := Real.hasDerivAt_cos y
      have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) (0 - y + y ^ 3 / 6) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub h2).add h4
      have hfin := hpoly.sub hc
      rw [show (0 - y + y ^ 3 / 6) - -Real.sin y
        = Real.sin y - (y - y ^ 3 / 6) from by ring] at hfin
      exact hfin
    · intro y hy
      linarith [Real.sin_ge_sub_cube hy]
  linarith [key x hx]

/-! ## `sin` の 5 次上界 -/

/-- **`sin x ≤ x - x³/6 + x⁵/120`**（`x ≥ 0`）。導関数は `(1 - x²/2 + x⁴/24) - cos x ≥ 0`。 -/
theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y := by
    intro w hw
    refine nonneg_of_deriv_nonneg (f := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
      (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) ?_ (by simp) ?_ hw
    · intro y
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (y ^ 2 / 2) y := by
        have h := (hasDerivAt_pow 3 y).div_const (6 : ℝ)
        norm_num at h
        have e : (3 : ℝ) * y ^ 2 / 6 = y ^ 2 / 2 := by ring
        rwa [e] at h
      have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 120) (y ^ 4 / 24) y := by
        have h := (hasDerivAt_pow 5 y).div_const (120 : ℝ)
        norm_num at h
        have e : (5 : ℝ) * y ^ 4 / 120 = y ^ 4 / 24 := by ring
        rwa [e] at h
      have hs : HasDerivAt Real.sin (Real.cos y) y := Real.hasDerivAt_sin y
      have hpoly : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120)
          (1 - y ^ 2 / 2 + y ^ 4 / 24) y :=
        ((hasDerivAt_id' (𝕜 := ℝ) y).sub h3).add h5
      exact hpoly.sub hs
    · intro y hy
      linarith [cos_le_quartic hy]
  linarith [key x hx]

/-! ## `cos` の 6 次下界 -/

/-- **`1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x`**（`x ≥ 0`）。
導関数は `(x - x³/6 + x⁵/120) - sin x ≥ 0`。 -/
theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have key : ∀ y : ℝ, 0 ≤ y →
      0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) := by
    intro w hw
    refine nonneg_of_deriv_nonneg
      (f := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
      (f' := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y) ?_ (by simp) ?_ hw
    · intro y
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
        have h := (hasDerivAt_pow 2 y).div_const 2
        norm_num at h
        exact h
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (y ^ 3 / 6) y := by
        have h := (hasDerivAt_pow 4 y).div_const (24 : ℝ)
        norm_num at h
        have e : (4 : ℝ) * y ^ 3 / 24 = y ^ 3 / 6 := by ring
        rwa [e] at h
      have h6 : HasDerivAt (fun t : ℝ => t ^ 6 / 720) (y ^ 5 / 120) y := by
        have h := (hasDerivAt_pow 6 y).div_const (720 : ℝ)
        norm_num at h
        have e : (6 : ℝ) * y ^ 5 / 720 = y ^ 5 / 120 := by ring
        rwa [e] at h
      have hc : HasDerivAt Real.cos (-Real.sin y) y := Real.hasDerivAt_cos y
      have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
          (0 - y + y ^ 3 / 6 - y ^ 5 / 120) y :=
        (((hasDerivAt_const y (1 : ℝ)).sub h2).add h4).sub h6
      have hfin := hc.sub hpoly
      rw [show -Real.sin y - (0 - y + y ^ 3 / 6 - y ^ 5 / 120)
        = (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y from by ring] at hfin
      exact hfin
    · intro y hy
      linarith [sin_le_quintic hy]
  linarith [key x hx]

/-! ## `arctan` の接線評価 -/

/-- **`arctan t ≤ π/4 + (t-1)/2`**（`t ≥ 0`）。

`arctan` は `[0, ∞)` で凹なので `t = 1` での接線が上から押さえる。
`t ≈ 1` では交代級数の打ち切りよりずっと鋭い。 -/
theorem arctan_le_tangent_at_one {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ Real.pi / 4 + (t - 1) / 2 := by
  let g : ℝ → ℝ := fun y => Real.pi / 4 + (y - 1) / 2 - Real.arctan y
  have hderiv : ∀ y : ℝ, HasDerivAt g (1 / 2 - 1 / (1 + y ^ 2)) y := by
    intro y
    have harc : HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := Real.hasDerivAt_arctan y
    have hlin : HasDerivAt (fun z : ℝ => Real.pi / 4 + (z - 1) / 2) (1 / 2) y := by
      have h := ((hasDerivAt_id' (𝕜 := ℝ) y).sub_const 1).div_const 2
      have h' := h.const_add (Real.pi / 4)
      norm_num at h' ⊢
      exact h'
    exact hlin.sub harc
  have h1 : g 1 = 0 := by simp [g, Real.arctan_one]
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun y _ => ((hderiv y).continuousAt).continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y).deriv]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    rw [sub_nonpos, le_div_iff₀ hpos]
    nlinarith [hy2]
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y _ => ((hderiv y).continuousAt).continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    rw [sub_nonneg, div_le_iff₀ hpos]
    nlinarith [hy1]
  rcases le_or_gt t 1 with h | h
  · have := hanti (Set.mem_Icc.mpr ⟨ht, h⟩) (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) h
    rw [h1] at this
    simpa [g] using this
  · have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h.le
    rw [h1] at this
    simpa [g] using this

end GearMesh2D
