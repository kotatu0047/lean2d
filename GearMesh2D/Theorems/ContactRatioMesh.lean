import GearMesh2D.Meshing.Meshes
import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Theorems.NominalMesh
import Mathlib.Analysis.Complex.Trigonometric

/-!
# かみあい率の具体例

`m = 2`, `z = 20`, `α = 20°` のペアについて、かみあい率が 1 を超えることを示す。
実際の値は `ε ≈ 1.56` だが、ここでは `cos(π/9) ≤ 79/81` と `sin x < x`、
`π < 3.1416` という粗い評価だけで `ε ≥ 1` を導く。

これにより `exists_contact_of_one_le_contactRatio` が適用でき、`gear20` ペアは
回転のどの位相でも少なくとも 1 対の歯が接触していることが従う。
-/

namespace GearMesh2D

open GearProfile

namespace Example

/-! ## `cos(π/9)` と `sin(π/9)` の数値評価

Mathlib の `Real.cos_bound`（`|cos x - (1 - x²/2)| ≤ |x|⁴ · 5/96`）と
`Real.one_sub_sq_div_two_le_cos` を使う。 -/

theorem pressureAngle20_bounds : (0.349 : ℝ) ≤ pressureAngle20 ∧ pressureAngle20 ≤ 0.3491 := by
  constructor <;> · unfold pressureAngle20; linarith [Real.pi_gt_d4, Real.pi_lt_d4]

/-- `cos(π/9) ≤ 0.94`。 -/
theorem cos_pressureAngle20_le : Real.cos pressureAngle20 ≤ 0.94 := by
  obtain ⟨hlo, hhi⟩ := pressureAngle20_bounds
  have habs : |pressureAngle20| ≤ 1 := by
    rw [abs_of_pos pressureAngle20_pos]; linarith
  have h := abs_le.mp (Real.cos_bound habs)
  rw [abs_of_pos pressureAngle20_pos] at h
  have hx2 : (0.121801 : ℝ) ≤ pressureAngle20 ^ 2 := by nlinarith [hlo, pressureAngle20_pos]
  have hx2' : pressureAngle20 ^ 2 ≤ 0.12188 := by nlinarith [hhi, pressureAngle20_pos]
  have hpow : pressureAngle20 ^ 4 = (pressureAngle20 ^ 2) ^ 2 := by ring
  have hx4 : pressureAngle20 ^ 4 ≤ 0.01486 := by
    rw [hpow]; nlinarith [hx2', sq_nonneg pressureAngle20]
  linarith [h.2, hx2, hx4]

/-- `0.939 ≤ cos(π/9)`。 -/
theorem cos_pressureAngle20_ge : (0.939 : ℝ) ≤ Real.cos pressureAngle20 := by
  obtain ⟨_, hhi⟩ := pressureAngle20_bounds
  have hx2 : pressureAngle20 ^ 2 ≤ 0.12188 := by nlinarith [hhi, pressureAngle20_pos]
  linarith [Real.one_sub_sq_div_two_le_cos (x := pressureAngle20), hx2]

/-- `sin(π/9) ≤ 0.345`。`sin² = 1 - cos²` と `cos ≥ 0.939` から。 -/
theorem sin_pressureAngle20_le : Real.sin pressureAngle20 ≤ 0.345 := by
  have hcos := cos_pressureAngle20_ge
  have hsq := Real.sin_sq_add_cos_sq pressureAngle20
  have hsin2 : Real.sin pressureAngle20 ^ 2 ≤ 0.118279 := by nlinarith [hsq, hcos]
  nlinarith [hsin2]

/-! ## 作用線への寄与 -/

theorem addendumRadius_sq_sub_baseRadius_sq_gear20 :
    addendumRadius gear20 ^ 2 - baseRadius gear20 ^ 2 =
      484 - 400 * Real.cos pressureAngle20 ^ 2 := by
  simp only [addendumRadius, baseRadius, pitchRadius, gear20]
  norm_num
  ring

theorem addendumRadius_sq_sub_baseRadius_sq_gear40 :
    addendumRadius gear40 ^ 2 - baseRadius gear40 ^ 2 =
      1764 - 1600 * Real.cos pressureAngle20 ^ 2 := by
  simp only [addendumRadius, baseRadius, pitchRadius, gear40]
  norm_num
  ring

/-- `gear20` の作用線寄与 `√(22² - r_b²) ≥ 11.42`。 -/
theorem approachLength_gear20_ge : (11.42 : ℝ) ≤ approachLength gear20 := by
  have hcos_le := cos_pressureAngle20_le
  have hcos_ge := cos_pressureAngle20_ge
  unfold approachLength
  rw [addendumRadius_sq_sub_baseRadius_sq_gear20,
    Real.le_sqrt (by norm_num) (by nlinarith [hcos_le, hcos_ge])]
  nlinarith [hcos_le, hcos_ge]

/-- `gear40` の作用線寄与 `√(42² - r_b²) ≥ 18.71`。 -/
theorem approachLength_gear40_ge : (18.71 : ℝ) ≤ approachLength gear40 := by
  have hcos_le := cos_pressureAngle20_le
  have hcos_ge := cos_pressureAngle20_ge
  unfold approachLength
  rw [addendumRadius_sq_sub_baseRadius_sq_gear40,
    Real.le_sqrt (by norm_num) (by nlinarith [hcos_le, hcos_ge])]
  nlinarith [hcos_le, hcos_ge]

/-! ## かみあい率 -/

theorem basePitch_gear20 : basePitch gear20 = Real.pi * 2 * Real.cos pressureAngle20 := by
  simp [basePitch, gear20]

/-- `gear20` の基礎円ピッチは `5.91` 未満。 -/
theorem basePitch_gear20_le : basePitch gear20 ≤ 5.91 := by
  rw [basePitch_gear20]
  nlinarith [cos_pressureAngle20_le, cos_pressureAngle20_ge, Real.pi_lt_d4, Real.pi_pos]

/-- **`gear20` ペアのかみあい率は 1 以上**（実際は `≈ 1.56`）。 -/
theorem one_le_contactRatio_gear20 :
    1 ≤ contactRatio gear20 gear20 40 pressureAngle20 := by
  rw [one_le_contactRatio_iff]
  have hlen : lengthOfAction gear20 gear20 40 pressureAngle20 =
      approachLength gear20 + approachLength gear20 - 40 * Real.sin pressureAngle20 := rfl
  rw [hlen]
  linarith [approachLength_gear20_ge, sin_pressureAngle20_le, basePitch_gear20_le]

/-- **`gear20` × `gear40` ペアのかみあい率も 1 以上**（実際は `≈ 1.64`）。 -/
theorem one_le_contactRatio_gear20_gear40 :
    1 ≤ contactRatio gear20 gear40 60 pressureAngle20 := by
  rw [one_le_contactRatio_iff]
  have hlen : lengthOfAction gear20 gear40 60 pressureAngle20 =
      approachLength gear20 + approachLength gear40 - 60 * Real.sin pressureAngle20 := rfl
  rw [hlen]
  linarith [approachLength_gear20_ge, approachLength_gear40_ge, sin_pressureAngle20_le,
    basePitch_gear20_le]

/-- **`gear20` ペアは回転のどの位相でも少なくとも 1 対の歯が接触している。** -/
theorem exists_contact_gear20 (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval (basePitch gear20)
      (lengthOfAction gear20 gear20 40 pressureAngle20) k :=
  exists_contact_of_one_le_contactRatio gear20 gear20 40 pressureAngle20
    one_le_contactRatio_gear20 t

/-- **20×40 ペアも回転のどの位相でも接触が途切れない。** -/
theorem exists_contact_gear20_gear40 (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval (basePitch gear20)
      (lengthOfAction gear20 gear40 60 pressureAngle20) k :=
  exists_contact_of_one_le_contactRatio gear20 gear40 60 pressureAngle20
    one_le_contactRatio_gear20_gear40 t

/-- **`gear20` ペアは、どの回転角でも接触が途切れない。** -/
theorem exists_contact_at_angle_gear20 (θ : ℝ) :
    ∃ k : ℤ, contactPointParam gear20 θ ∈ contactInterval (basePitch gear20)
      (lengthOfAction gear20 gear20 40 pressureAngle20) k :=
  exists_contact_at_angle gear20 gear20 40 pressureAngle20 one_le_contactRatio_gear20 θ

/-- **20×40 ペアも、どの回転角でも接触が途切れない。** -/
theorem exists_contact_at_angle_gear20_gear40 (θ : ℝ) :
    ∃ k : ℤ, contactPointParam gear20 θ ∈ contactInterval (basePitch gear20)
      (lengthOfAction gear20 gear40 60 pressureAngle20) k :=
  exists_contact_at_angle gear20 gear40 60 pressureAngle20 one_le_contactRatio_gear20_gear40 θ

/-- `gear20` と `gear40` は基礎円ピッチが等しい（噛み合いの必要条件）。 -/
theorem basePitch_gear20_eq_gear40 : basePitch gear20 = basePitch gear40 :=
  basePitch_eq gear20 gear40 rfl rfl

/-! ## 一般定理からの導出

上の `one_le_contactRatio_gear20*` は `gear20` 専用の数値評価を積み上げたもの
だった。`Meshing/ContactRatio.lean` の `one_le_contactRatio_of_standard` は
**歯数についての一次不等式 1 本**に落としてあるので、同じ結論がずっと短く出る。

`π ≤ 3.1416`, `sin(π/9) ≤ 0.345`, `cos(π/9) ≤ 0.94` を入れると歯数の条件は
`2.3607 ≤ z × 0.98106` となり、`z ≥ 3` で足りる。切下げ限界 `z ≥ 17` を通る
設計は必ず満たす。 -/

theorem one_le_contactRatio_gear20_gear40_general :
    1 ≤ contactRatio gear20 gear40 (standardCenterDistance gear20 gear40) pressureAngle20 :=
  one_le_contactRatio_of_standard_of_bounds gear20 gear40 rfl rfl rfl rfl rfl rfl rfl rfl
    (piHi := 3.1416) (sHi := 0.345) (cHi := 0.94)
    Real.pi_lt_d4.le sin_pressureAngle20_le cos_pressureAngle20_le (by norm_num) (by norm_num)
    (by norm_num [gear20]) (by norm_num [gear40])

/-- **`gear20` と `gear40` はかみ合う**（強いほうの `Meshes`）。

半径方向の非干渉だけでなく、かみあい率 `ε ≥ 1` まで含む。 -/
theorem meshes_gear20_gear40 :
    Meshes gear20 gear40 (standardCenterDistance gear20 gear40) pressureAngle20 :=
  ⟨nominal_noRadialInterference_gear20_gear40, one_le_contactRatio_gear20_gear40_general⟩

end Example

end GearMesh2D
