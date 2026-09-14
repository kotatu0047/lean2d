import GearMesh2D.Geometry.PitchCrossing
import GearMesh2D.Geometry.TrigBounds

/-!
# 歯先が尖らない条件

歯廓の構成では基円上の半歯角を `ψ = π/(2z) + inv α` に取り、フランクを極角
`ψ - φ(t)`（`φ(t) = t - arctan t`）に置いた。歯は歯先へ向かって細くなるので、
歯先（`t = t_max`）での半歯角

`ψ_a = ψ - φ(t_max)`

が正でなければ歯先が尖ってしまう。`gear_mesh_2d_prototype.md` で「具体例では
成り立つが未証明」としていた条件 `ψ > φ(t_max)` を、ここで定理として与える。

## 内容

* 歯先の半歯角 `tipHalfAngle` と、歯廓の歯先点が極角 `±ψ_a` にあること
* 歯先円上の歯厚は `2 r_a ψ_a`。尖らない条件は `ψ_a > 0`
* `φ(t) = inv (arctan t)` なので、判定式は歯車設計の古典的な形
  `inv α_a - inv α < π/(2z)`（`α_a = arctan t_max` は歯先円での圧力角）
* 十分条件として `arctan t ≥ t - t³/3` から `φ(t_max) ≤ t_max³/3` を導き、
  `t_max³/3 < ψ` で判定できるようにする

なお `t_max³/3` による評価は歯数が大きいと甘くなる（`z → ∞` では
`φ(t_max) → inv α` に収束するのに対し、上界は `tan³α/3 > inv α` に留まる）。
具体例（`Theorems/ToothTipMesh.lean`）はこの評価で足りる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## involute の極角 -/

/-- involute の極角 `φ(t) = t - arctan t`。 -/
noncomputable def involuteAngleShift (t : ℝ) : ℝ := t - Real.arctan t

/-- **`φ(t) = inv (arctan t)`。** 極角は「その点での圧力角」の involute 関数値。 -/
theorem involuteAngleShift_eq_involuteFunction (t : ℝ) :
    involuteAngleShift t = involuteFunction (Real.arctan t) := by
  unfold involuteAngleShift involuteFunction
  rw [Real.tan_arctan]

theorem arctan_le_self {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · have h1 : 0 < Real.arctan t := by
      rw [show (0 : ℝ) = Real.arctan 0 by simp]
      exact Real.arctan_lt_arctan_iff.mpr h
    have h2 := Real.lt_tan h1 (Real.arctan_lt_pi_div_two t)
    rw [Real.tan_arctan] at h2
    exact h2.le

theorem involuteAngleShift_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ involuteAngleShift t := by
  unfold involuteAngleShift
  linarith [arctan_le_self ht]

/-- **`arctan t ≥ t - t³/3`**（`t ≥ 0`）。導関数 `t⁴/(1+t²) ≥ 0` による。 -/
theorem sub_cube_div_three_le_arctan {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ Real.arctan t := by
  set f : ℝ → ℝ := fun x => Real.arctan x - (x - x ^ 3 / 3) with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 4 / (1 + x ^ 2)) x := by
    intro x
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have hx' : (1 : ℝ) + x ^ 2 ≠ 0 := ne_of_gt hx
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have h4 := (hasDerivAt_pow 3 x).div_const 3
      norm_num at h4
      exact h4
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3) (1 - x ^ 2) x :=
      (hasDerivAt_id' (𝕜 := ℝ) x).sub h3
    have heq : x ^ 4 / (1 + x ^ 2) = 1 / (1 + x ^ 2) - (1 - x ^ 2) := by
      field_simp
      ring
    rw [hf, heq]
    exact h1.sub h2
  have hcont : ContinuousOn f (Set.Ici 0) := fun x _ =>
    ((hderiv x).continuousAt).continuousWithinAt
  have hpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hx' : 0 < x := hx
    positivity
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) h
    simp only [hf] at hlt
    norm_num [Real.arctan_zero] at hlt
    linarith

/-- **`arctan t ≥ t - t³/3 + t⁵/5 - t⁷/7`**（`t ≥ 0`）。導関数 `t⁸/(1+t²) ≥ 0` による。

交代級数 `arctan t = Σ (-1)^k t^(2k+1)/(2k+1)` の部分和が交互に上下から挟むこと
の、7 次までの版。`t - t³/3` よりずっと精度がよい。 -/
theorem septic_le_arctan {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 ≤ Real.arctan t := by
  set f : ℝ → ℝ := fun x => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7) with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 8 / (1 + x ^ 2)) x := by
    intro x
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 3
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
      have h := (hasDerivAt_pow 5 x).div_const 5
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (x ^ 6) x := by
      have h := (hasDerivAt_pow 7 x).div_const 7
      norm_num at h
      exact h
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7)
        (1 - x ^ 2 + x ^ 4 - x ^ 6) x :=
      (((hasDerivAt_id' (𝕜 := ℝ) x).sub h3).add h5).sub h7
    have heq : x ^ 8 / (1 + x ^ 2) = 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6) := by
      field_simp
      ring
    rw [hf, heq]
    exact h1.sub h2
  have hcont : ContinuousOn f (Set.Ici 0) := fun x _ =>
    ((hderiv x).continuousAt).continuousWithinAt
  have hpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hx' : 0 < x := hx
    positivity
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) h
    simp only [hf] at hlt
    norm_num [Real.arctan_zero] at hlt
    linarith

/-- **`arctan t ≤ t - t³/3 + t⁵/5`**（`t ≥ 0`）。導関数 `t⁶/(1+t²) ≥ 0` による。 -/
theorem arctan_le_quintic {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  set f : ℝ → ℝ := fun x => (x - x ^ 3 / 3 + x ^ 5 / 5) - Real.arctan x with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 6 / (1 + x ^ 2)) x := by
    intro x
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 3
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
      have h := (hasDerivAt_pow 5 x).div_const 5
      norm_num at h
      exact h
    have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5) (1 - x ^ 2 + x ^ 4) x :=
      ((hasDerivAt_id' (𝕜 := ℝ) x).sub h3).add h5
    have heq : x ^ 6 / (1 + x ^ 2) = (1 - x ^ 2 + x ^ 4) - 1 / (1 + x ^ 2) := by
      field_simp
      ring
    rw [hf, heq]
    exact h2.sub h1
  have hcont : ContinuousOn f (Set.Ici 0) := fun x _ =>
    ((hderiv x).continuousAt).continuousWithinAt
  have hpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hx' : 0 < x := hx
    positivity
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) h
    simp only [hf] at hlt
    norm_num [Real.arctan_zero] at hlt
    linarith

/-- **`φ(t) ≤ t(1 - π/4)`。** `arctan` の弦（`t = 0` と `t = 1` を結ぶ）による上界。

`t` が 1 に近いところでは交代級数の打ち切りよりずっと鋭い。 -/
theorem involuteAngleShift_le_chord {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    involuteAngleShift t ≤ t * (1 - Real.pi / 4) := by
  unfold involuteAngleShift
  linarith [mul_pi_div_four_le_arctan h0 h1]

/-- **加法定理による分解**: `arctan T = π/4 + arctan((T-1)/(T+1))`（`T > -1`）。

`w = (T-1)/(T+1)` は `T ≈ 1` で 0 に近いので、`arctan w` を 1 次で打ち切っても
誤差は `|w|³/3` しかない。`t_max ≈ 1` の歯車ではこれが桁違いに鋭い。 -/
theorem arctan_eq_pi_div_four_add {T : ℝ} (hT : -1 < T) :
    Real.arctan T = Real.pi / 4 + Real.arctan ((T - 1) / (T + 1)) := by
  have hT1 : T + 1 ≠ 0 := by linarith
  set w : ℝ := (T - 1) / (T + 1) with hw
  have hlt : (1 : ℝ) * w < 1 := by
    rw [one_mul, hw, div_lt_one (by linarith)]
    linarith
  have h := Real.arctan_add (x := 1) (y := w) hlt
  have hval : ((1 : ℝ) + w) / (1 - 1 * w) = T := by
    rw [one_mul, hw]
    field_simp
    ring
  rw [hval, Real.arctan_one] at h
  linarith

/-- **`φ(T) ≤ T - π/4 - w + w³/3 - w⁵/5 + w⁷/7`**（`w = (T-1)/(T+1) ≥ 0`、`T ≥ 1`）。

`arctan w ≥ w - w³/3 + w⁵/5 - w⁷/7`（`septic_le_arctan`）による。`w` は `T ≈ 1` で
0 に近いので、この評価の誤差は `w⁹/9` しかない。 -/
theorem involuteAngleShift_le_shift_pos {T : ℝ} (hT : 1 ≤ T) :
    involuteAngleShift T ≤
      T - Real.pi / 4 - (T - 1) / (T + 1) + ((T - 1) / (T + 1)) ^ 3 / 3
        - ((T - 1) / (T + 1)) ^ 5 / 5 + ((T - 1) / (T + 1)) ^ 7 / 7 := by
  have hT0 : (-1 : ℝ) < T := by linarith
  have hw0 : 0 ≤ (T - 1) / (T + 1) := div_nonneg (by linarith) (by linarith)
  have h := septic_le_arctan hw0
  rw [involuteAngleShift, arctan_eq_pi_div_four_add hT0]
  linarith

/-- **`φ(T) ≤ T - π/4 - w + w³/3 - w⁵/5`**（`w = (T-1)/(T+1) ≤ 0`、`0 < T ≤ 1`）。

`w ≤ 0` では `arctan` の奇関数性と `arctan_le_quintic` から
`arctan w ≥ w - w³/3 + w⁵/5`。 -/
theorem involuteAngleShift_le_shift_neg {T : ℝ} (hT0 : 0 < T) (hT : T ≤ 1) :
    involuteAngleShift T ≤ T - Real.pi / 4 - (T - 1) / (T + 1)
      + ((T - 1) / (T + 1)) ^ 3 / 3 - ((T - 1) / (T + 1)) ^ 5 / 5 := by
  have hTm : (-1 : ℝ) < T := by linarith
  have hw0 : (T - 1) / (T + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h : (T - 1) / (T + 1) - ((T - 1) / (T + 1)) ^ 3 / 3 + ((T - 1) / (T + 1)) ^ 5 / 5
      ≤ Real.arctan ((T - 1) / (T + 1)) := by
    have hq := arctan_le_quintic (t := -((T - 1) / (T + 1))) (by linarith)
    rw [Real.arctan_neg] at hq
    nlinarith [hq]
  rw [involuteAngleShift, arctan_eq_pi_div_four_add hTm]
  linarith

/-- **`φ(T) ≥ T - π/4 - w`**（`w = (T-1)/(T+1) ≥ 0`、つまり `T ≥ 1`）。 -/
theorem shift_le_involuteAngleShift_pos {T : ℝ} (hT : 1 ≤ T) :
    T - Real.pi / 4 - (T - 1) / (T + 1) ≤ involuteAngleShift T := by
  have hTm : (-1 : ℝ) < T := by linarith
  have hw0 : 0 ≤ (T - 1) / (T + 1) := div_nonneg (by linarith) (by linarith)
  have h := arctan_le_self hw0
  rw [involuteAngleShift, arctan_eq_pi_div_four_add hTm]
  linarith

/-- **`φ(T) ≥ T - π/4 - w + w³/3`**（`w = (T-1)/(T+1) ≤ 0`、つまり `0 < T ≤ 1`）。 -/
theorem shift_le_involuteAngleShift_neg {T : ℝ} (hT0 : 0 < T) (hT : T ≤ 1) :
    T - Real.pi / 4 - (T - 1) / (T + 1) + ((T - 1) / (T + 1)) ^ 3 / 3 ≤
      involuteAngleShift T := by
  have hTm : (-1 : ℝ) < T := by linarith
  have hw0 : (T - 1) / (T + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h : Real.arctan ((T - 1) / (T + 1)) ≤
      (T - 1) / (T + 1) - ((T - 1) / (T + 1)) ^ 3 / 3 := by
    have := sub_cube_div_three_le_arctan (t := -((T - 1) / (T + 1))) (by linarith)
    rw [Real.arctan_neg] at this
    nlinarith [this]
  rw [involuteAngleShift, arctan_eq_pi_div_four_add hTm]
  linarith

/-- **`arctan U ≥ π/4 + (1 - 1/U)/2`**（`U > 0`）。

`arctan U = π/2 - arctan(1/U)` と、`1/U` での接線評価
（`arctan x ≤ π/4 + (x-1)/2`）による。`U` が 1 の近く（0.8〜1.3 くらい）では
交代級数の打ち切りより一桁鋭い。 -/
theorem arctan_ge_inv_tangent {U : ℝ} (hU0 : 0 < U) :
    Real.pi / 4 + (1 - 1 / U) / 2 ≤ Real.arctan U := by
  have hinv : Real.arctan U⁻¹ = Real.pi / 2 - Real.arctan U := Real.arctan_inv_of_pos hU0
  have h1 : (0 : ℝ) ≤ U⁻¹ := by positivity
  have h := arctan_le_tangent_at_one h1
  rw [hinv] at h
  rw [one_div]
  linarith

/-- **`φ(U) ≤ U - π/4 - (1 - 1/U)/2`**（`U > 0`）。 -/
theorem involuteAngleShift_le_inv_tangent {U : ℝ} (hU : 0 < U) :
    involuteAngleShift U ≤ U - Real.pi / 4 - (1 - 1 / U) / 2 := by
  unfold involuteAngleShift
  linarith [arctan_ge_inv_tangent hU]

/-- **`φ(t) ≥ (t+1)/2 - π/4`。** `arctan` の `t = 1` での接線による下界。

`t ≈ 1` では交代級数の打ち切り（`t³/3 - t⁵/5`）よりはるかに鋭い。 -/
theorem involuteAngleShift_ge_tangent {t : ℝ} (ht : 0 ≤ t) :
    (t + 1) / 2 - Real.pi / 4 ≤ involuteAngleShift t := by
  unfold involuteAngleShift
  linarith [arctan_le_tangent_at_one ht]

/-- **`φ(t) ≥ t³/3 - t⁵/5`。** 歯先が実際に尖ることを示すのに使う。 -/
theorem quintic_le_involuteAngleShift {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 / 3 - t ^ 5 / 5 ≤ involuteAngleShift t := by
  unfold involuteAngleShift
  linarith [arctan_le_quintic ht]

/-- **`φ(t) ≤ t³/3 - t⁵/5 + t⁷/7`。** `t ≲ 1.18` では `t³/3` より鋭い。 -/
theorem involuteAngleShift_le_septic {t : ℝ} (ht : 0 ≤ t) :
    involuteAngleShift t ≤ t ^ 3 / 3 - t ^ 5 / 5 + t ^ 7 / 7 := by
  unfold involuteAngleShift
  linarith [septic_le_arctan ht]

/-- **`φ` は `[0, ∞)` で単調増加**（`φ'(t) = t²/(1+t²) ≥ 0`）。 -/
theorem involuteAngleShift_monotoneOn : MonotoneOn involuteAngleShift (Set.Ici 0) := by
  have hderiv : ∀ x : ℝ, HasDerivAt involuteAngleShift (x ^ 2 / (1 + x ^ 2)) x := by
    intro x
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
    have heq : x ^ 2 / (1 + x ^ 2) = 1 - 1 / (1 + x ^ 2) := by field_simp; ring
    unfold involuteAngleShift
    rw [heq]
    exact (hasDerivAt_id' (𝕜 := ℝ) x).sub h1
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => ((hderiv x).continuousAt).continuousWithinAt) ?_ ?_
  · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [(hderiv x).deriv]
    positivity

/-- **`φ(t) ≤ t³/3`。** -/
theorem involuteAngleShift_le_cube {t : ℝ} (ht : 0 ≤ t) : involuteAngleShift t ≤ t ^ 3 / 3 := by
  unfold involuteAngleShift
  linarith [sub_cube_div_three_le_arctan ht]

/-! ## 歯先の半歯角 -/

/-- 歯先での半歯角 `ψ_a = ψ - φ(t_max)`。 -/
noncomputable def tipHalfAngle (g : GearProfile) : ℝ :=
  toothHalfAngle g - involuteAngleShift (involuteTMax g)

/-- 基円半径と歯先円半径の関係（`t = t_max` の involute 点は歯先円上）。 -/
theorem baseRadius_mul_sqrt_tMax (g : GearProfile) (hb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    baseRadius g * Real.sqrt (1 + involuteTMax g ^ 2) = addendumRadius g := by
  rw [← involutePoint_dist_origin (baseRadius g) (involuteTMax g) hb]
  exact involutePoint_tMax_dist g hb hlt

/-- **歯廓の歯先（右フランクの端 `u = 1`）は極角 `ψ_a` にある。** -/
theorem rightFlank_tipPoint (g : GearProfile) (hb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    g.rightFlankγ 1 = circularArcPoint (addendumRadius g) (tipHalfAngle g) := by
  have hnot : ¬(1 : ℝ) ≤ 1 / 5 := by norm_num
  have hparam : ((1 : ℝ) - 1 / 5) / (4 / 5) * involuteTMax g = involuteTMax g := by
    norm_num
  simp only [rightFlankγ]
  rw [ite_eq_right hnot, hparam, mirrorInvolutePoint_eq_circularArcPoint_polar,
    baseRadius_mul_sqrt_tMax g hb hlt, rotatePoint_circularArc]
  congr 1
  unfold tipHalfAngle involuteAngleShift
  ring

/-- **歯廓の歯先（左フランクの端 `u = 0`）は極角 `-ψ_a` にある。** -/
theorem leftFlank_tipPoint (g : GearProfile) (hb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    g.leftFlankγ 0 = circularArcPoint (addendumRadius g) (-tipHalfAngle g) := by
  have hle : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hparam : (1 - (0 : ℝ) / (4 / 5)) * involuteTMax g = involuteTMax g := by
    norm_num
  simp only [leftFlankγ]
  rw [ite_eq_left hle, hparam, involutePoint_eq_circularArcPoint_polar,
    baseRadius_mul_sqrt_tMax g hb hlt, rotatePoint_circularArc]
  congr 1
  unfold tipHalfAngle involuteAngleShift
  ring

/-- 歯先円上で測った歯厚は `2 r_a ψ_a`。 -/
theorem measuredToothThickness_at_tip (g : GearProfile) :
    measuredToothThickness (addendumRadius g) (tipHalfAngle g) (-tipHalfAngle g) =
      2 * addendumRadius g * tipHalfAngle g := by
  unfold measuredToothThickness
  ring

/-! ## 尖らない条件 -/

/-- 歯先が尖っていない（歯先円上の歯厚が正）。 -/
def ToothTipNotPointed (g : GearProfile) : Prop := 0 < tipHalfAngle g

/-- 尖らない条件は歯先円上の歯厚が正であることと同値。 -/
theorem toothTipNotPointed_iff_thickness_pos (g : GearProfile) (hra : 0 < addendumRadius g) :
    ToothTipNotPointed g ↔
      0 < measuredToothThickness (addendumRadius g) (tipHalfAngle g) (-tipHalfAngle g) := by
  rw [measuredToothThickness_at_tip]
  unfold ToothTipNotPointed
  constructor <;> intro h
  · positivity
  · nlinarith

/-- **古典的な判定式 `inv α_a - inv α < π/(2z) + 2x tanα/z`。**

`α_a = arctan t_max` は歯先円での圧力角。歯先が尖らないことは、歯先での
involute 関数の増分がピッチ円上の半歯角 `pitchHalfAngle` に収まることと同値。
標準歯（`x = 0`）では右辺は `π/(2z)`。 -/
theorem toothTipNotPointed_iff (g : GearProfile) :
    ToothTipNotPointed g ↔
      involuteFunction (Real.arctan (involuteTMax g)) - involuteFunction g.pressureAngle <
        pitchHalfAngle g := by
  unfold ToothTipNotPointed tipHalfAngle toothHalfAngle pitchHalfAngle
  rw [involuteAngleShift_eq_involuteFunction]
  constructor <;> intro h <;> linarith

/-- **十分条件: `t_max³/3 < ψ` なら歯先は尖らない。** -/
theorem toothTipNotPointed_of_cube_lt (g : GearProfile)
    (h : involuteTMax g ^ 3 / 3 < toothHalfAngle g) : ToothTipNotPointed g := by
  unfold ToothTipNotPointed tipHalfAngle
  linarith [involuteAngleShift_le_cube (involuteTMax_nonneg g)]

/-- 設計パラメータの言葉で書いた十分条件。 -/
theorem toothTipNotPointed_of_cube_lt' (g : GearProfile)
    (h : involuteTMax g ^ 3 / 3 < pitchHalfAngle g + involuteFunction g.pressureAngle) :
    ToothTipNotPointed g :=
  toothTipNotPointed_of_cube_lt g h

/-- **十分条件（7 次版）: `t_max³/3 - t_max⁵/5 + t_max⁷/7 < ψ` なら歯先は尖らない。** -/
theorem toothTipNotPointed_of_septic_lt (g : GearProfile)
    (h : involuteTMax g ^ 3 / 3 - involuteTMax g ^ 5 / 5 + involuteTMax g ^ 7 / 7 <
      toothHalfAngle g) : ToothTipNotPointed g := by
  unfold ToothTipNotPointed tipHalfAngle
  linarith [involuteAngleShift_le_septic (involuteTMax_nonneg g)]

/-! ## より鋭い評価

`t_max³/3` による評価は歯数が大きいと甘くなる。`φ` の増分を導関数
`φ'(t) = t²/(1+t²)` の最大値で抑えると、`z → ∞` でも使える評価が得られる。 -/

/-- **`φ` の増分の上界**: `φ(b) - φ(a) ≤ (b - a) · b²/(1+b²)`（`0 ≤ a ≤ b`）。

`φ'(t) = t²/(1+t²)` が単調増加であることによる（平均値の定理の形）。 -/
theorem involuteAngleShift_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    involuteAngleShift b - involuteAngleShift a ≤ (b - a) * (b ^ 2 / (1 + b ^ 2)) := by
  have hb0 : 0 ≤ b := le_trans ha hab
  set c : ℝ := b ^ 2 / (1 + b ^ 2) with hc
  set h : ℝ → ℝ := fun t => c * t - involuteAngleShift t with hh
  have hderiv : ∀ t : ℝ, HasDerivAt h (c - t ^ 2 / (1 + t ^ 2)) t := by
    intro t
    have ht : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa using (hasDerivAt_id' (𝕜 := ℝ) t).const_mul c
    have h2 : HasDerivAt involuteAngleShift (1 - 1 / (1 + t ^ 2)) t := by
      unfold involuteAngleShift
      exact (hasDerivAt_id' (𝕜 := ℝ) t).sub (Real.hasDerivAt_arctan t)
    have heq : c - t ^ 2 / (1 + t ^ 2) = c - (1 - 1 / (1 + t ^ 2)) := by
      congr 1
      field_simp
      ring
    rw [hh, heq]
    exact h1.sub h2
  have hcont : ContinuousOn h (Set.Icc 0 b) := fun x _ =>
    ((hderiv x).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 b)) := fun x _ =>
    ((hderiv x).differentiableAt).differentiableWithinAt
  have hnn : ∀ x ∈ interior (Set.Icc 0 b), 0 ≤ deriv h x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv, sub_nonneg, hc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx.1.le, hx.2.le]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff hnn
  have hle := hmono (Set.mem_Icc.mpr ⟨le_rfl, hb0⟩) (Set.mem_Icc.mpr ⟨hb0, le_rfl⟩) hb0
  have hle' := hmono (Set.mem_Icc.mpr ⟨ha, hab⟩) (Set.mem_Icc.mpr ⟨hb0, le_rfl⟩) hab
  simp only [hh] at hle'
  linarith

/-- **より鋭い十分条件。**

歯先での極角の増分 `φ(t_max) - inv α` を `(t_max - tan α) · t_max²/(1+t_max²)` で
抑える。`t_max³/3` による評価と違って歯数が大きい側でも有効。 -/
theorem toothTipNotPointed_of_increment_lt (g : GearProfile) (hb : 0 < baseRadius g)
    (hpa : pitchRadius g ≤ addendumRadius g)
    (h : (involuteTMax g - Real.tan g.pressureAngle) *
        (involuteTMax g ^ 2 / (1 + involuteTMax g ^ 2)) <
      pitchHalfAngle g) :
    ToothTipNotPointed g := by
  have htan0 : 0 ≤ Real.tan g.pressureAngle :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two g.pressureAngle_pos
      g.pressureAngle_lt_pi_div_two).le
  have htan : Real.tan g.pressureAngle ≤ involuteTMax g :=
    tan_pressureAngle_le_involuteTMax g hb hpa
  have hkey := involuteAngleShift_sub_le htan0 htan
  have hphi : involuteAngleShift (Real.tan g.pressureAngle) = involuteFunction g.pressureAngle := by
    rw [involuteAngleShift_eq_involuteFunction,
      Real.arctan_tan (by linarith [g.pressureAngle_pos, Real.pi_pos])
        g.pressureAngle_lt_pi_div_two]
  rw [hphi] at hkey
  unfold pitchHalfAngle at h
  unfold ToothTipNotPointed tipHalfAngle toothHalfAngle
  linarith

/-- 歯先が尖らなければ、歯頂アークは潰れず両端が異なる極角に張られる。 -/
theorem addendumArc_endpoints (g : GearProfile) (hb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    g.rightFlankγ 1 = circularArcPoint (addendumRadius g) (tipHalfAngle g) ∧
      g.leftFlankγ 0 = circularArcPoint (addendumRadius g) (-tipHalfAngle g) :=
  ⟨rightFlank_tipPoint g hb hlt, leftFlank_tipPoint g hb hlt⟩

end GearMesh2D
