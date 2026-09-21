import GearMesh2D.Meshing.FilletInterference
import GearMesh2D.Meshing.UndercutRemoval
import GearMesh2D.Theorems.ToothTipMesh
import GearMesh2D.Theorems.ContactIntervalMesh

/-!
# 切下げ・トロコイド干渉の具体例

`Geometry/RackGeneration.lean` の切下げ限界と `Meshing/FilletInterference.lean` の
歯元干渉条件を、テストケース `gear20` / `gear40` に適用する。

あわせて、`α = 20°` の切下げ限界歯数が `17 < 2/sin²α < 18` にあることを示す。
プロジェクト全体で使っている仮定 `z ≥ 17` は **実用上の** 限界であって、
厳密に切下げが起きないのは `z ≥ 18` であることになる（`z = 17` では
理論上わずかに切下げが生じるが、実用では許容される）。
-/

namespace GearMesh2D

open GearProfile RigidTransform

namespace Example

/-! ## `sin(π/9)` の上界 -/

/-- `sin(π/9) ≤ 0.3421`。`|sin x - (x - x³/6)| ≤ |x|⁵/100` による。 -/
theorem sin_pressureAngle20_le' : Real.sin pressureAngle20 ≤ 0.3421 := by
  obtain ⟨hlo, hhi⟩ := pressureAngle20_bounds
  have habs : |pressureAngle20| ≤ 1 := by
    rw [abs_of_pos pressureAngle20_pos]; linarith
  have h := abs_le.mp (Real.sin_bound habs)
  rw [abs_of_pos pressureAngle20_pos] at h
  have hx2lo : (0.121801 : ℝ) ≤ pressureAngle20 ^ 2 := by nlinarith [hlo, pressureAngle20_pos]
  have hx3 : (0.0425 : ℝ) ≤ pressureAngle20 ^ 3 := by
    nlinarith [hx2lo, hlo, pressureAngle20_pos]
  have hx2 : pressureAngle20 ^ 2 ≤ 0.12188 := by nlinarith [hhi, pressureAngle20_pos]
  have hx5 : pressureAngle20 ^ 5 ≤ 0.0052 := by
    have h3 : pressureAngle20 ^ 3 ≤ 0.0426 := by nlinarith [hx2, hhi, pressureAngle20_pos]
    nlinarith [hx2, h3, pressureAngle20_pos]
  linarith [h.2, hx3, hx5]

/-! ## 切下げ限界 -/

/-- **`α = 20°` の切下げ限界歯数は 17 より大きい。**

すなわち `z = 17` では（理論上は）切下げが生じる。 -/
theorem undercutTeethLimit_gt_17 : 17 < undercutTeethLimit pressureAngle20 0 := by
  have hhi := sin_pressureAngle20_le'
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  unfold undercutTeethLimit
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [hhi, hlo]

/-- **`α = 20°` の切下げ限界歯数は 18 より小さい。**

すなわち `z ≥ 18` なら切下げは生じない（実際の値は `≈ 17.097`）。 -/
theorem undercutTeethLimit_lt_18 : undercutTeethLimit pressureAngle20 0 < 18 := by
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  unfold undercutTeethLimit
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [hlo]

/-- **`gear20`（`z = 20`）には切下げがない。** -/
theorem noUndercut_gear20 : NoUndercut gear20 := by
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  rw [noUndercut_iff_teeth_ge]
  norm_num [gear20]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlo]

/-- **`gear40`（`z = 40`）にも切下げがない。** -/
theorem noUndercut_gear40 : NoUndercut gear40 := by
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  rw [noUndercut_iff_teeth_ge]
  norm_num [gear40]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlo]

/-! ## 転位で切下げを避ける

`z = 14` は切下げ限界 `≈ 17.097` を下回るので標準歯（`x = 0`）では切下げが
生じるが、転位 `x = 0.2`（`x_min = (17 - 14)/17 ≈ 0.176`）で避けられる。 -/

/-- テストケース: `m = 2`, `z = 14`, `α = 20°`（切下げ限界を下回る歯数）。 -/
noncomputable def gear14 : GearProfile := {
  module := 2
  teeth := 14
  pressureAngle := pressureAngle20
  addendumOffset := 0
  dedendumOffset := 0
  toothCurve := involuteCurve (14 * Real.cos pressureAngle20) 0 1 (by norm_num : (0 : ℝ) ≤ 1)
  module_pos := by norm_num
  teeth_pos := by norm_num
  pressureAngle_pos := pressureAngle20_pos
  pressureAngle_lt_pi_div_two := pressureAngle20_lt
  tooth_profile_valid := by norm_num
  addendum_valid := by norm_num
}

/-- **`z = 14` の標準歯には切下げが生じる。** -/
theorem not_noUndercut_gear14 : ¬ NoUndercut gear14 := by
  have hhi := sin_pressureAngle20_le'
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  rw [noUndercut_iff_teeth_ge]
  norm_num [gear14]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [hhi, hlo]

/-- **転位 `x = 0.2` を与えれば `z = 14` でも切下げが避けられる。** -/
theorem noUndercut_gear14_shift :
    NoUndercut (gear14.withProfileShift 0.2 (by norm_num [gear14])) := by
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  rw [noUndercut_iff_teeth_ge]
  norm_num [gear14, GearProfile.withProfileShift]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlo]

/-! ## 切下げは実際に歯面を削る -/

theorem baseRadius_gear14_pos : 0 < baseRadius gear14 := by
  have hc := cos_pressureAngle20_ge
  have : baseRadius gear14 = 14 * Real.cos pressureAngle20 := by
    norm_num [baseRadius, pitchRadius, gear14]
  rw [this]
  linarith

/-- **具体例: `z = 14` の標準歯では、工具が切っている最中に、基円のすぐ外側の
歯面点が工具の切り込み深さの範囲内で工具の材料側に入る（＝実際に削り取られる）。** -/
theorem exists_removed_flankPoint_gear14 :
    ∃ φ t : ℝ, rackDepth gear14 (rackContactPoint gear14 φ) ≤ rackCutDepth gear14 ∧ 0 < t ∧
      0 < rackDepth gear14 (flankPointAt gear14 φ t) ∧
      rackDepth gear14 (flankPointAt gear14 φ t) < rackCutDepth gear14 ∧
      flankSignedDist gear14 φ (flankPointAt gear14 φ t) < 0 :=
  exists_removed_flankPoint_of_undercut gear14 not_noUndercut_gear14

/-- **具体例: `gear20` では、工具が切っている間ずっと歯面は削られない。** -/
theorem flankSignedDist_nonneg_gear20 (φ t : ℝ)
    (hcut : rackDepth gear20 (rackContactPoint gear20 φ) ≤ rackCutDepth gear20)
    (ht : 0 ≤ t) (hπ : t - (Real.tan pressureAngle20 - φ) ≤ Real.pi) :
    0 ≤ flankSignedDist gear20 φ (flankPointAt gear20 φ t) :=
  flankSignedDist_nonneg_of_noUndercut_of_cutting gear20 φ t
    noUndercut_gear20 hcut ht hπ

/-! ## フォーム点と作用線 -/

theorem formPos_gear20_eq :
    formPos gear20 = 20 * Real.sin pressureAngle20 - 2 / Real.sin pressureAngle20 := by
  unfold formPos interferenceDistance rackCutDistance rackCutDepth
  norm_num [pitchRadius, gear20]

theorem formPos_gear40_eq :
    formPos gear40 = 40 * Real.sin pressureAngle20 - 2 / Real.sin pressureAngle20 := by
  unfold formPos interferenceDistance rackCutDistance rackCutDepth
  norm_num [pitchRadius, gear40]

theorem two_div_sin_ge : (5.84 : ℝ) ≤ 2 / Real.sin pressureAngle20 := by
  have hhi := sin_pressureAngle20_le'
  have hlo := sin_pressureAngle20_ge
  have hpos : 0 < Real.sin pressureAngle20 := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [hhi]

theorem formPos_gear20_le : formPos gear20 ≤ 1.01 := by
  have hhi := sin_pressureAngle20_le'
  rw [formPos_gear20_eq]
  linarith [two_div_sin_ge, hhi]

theorem formPos_gear40_le : formPos gear40 ≤ 7.85 := by
  have hhi := sin_pressureAngle20_le'
  rw [formPos_gear40_eq]
  linarith [two_div_sin_ge, hhi]

/-! ## かみあい長さの上界 -/

theorem approachLength_gear20_le : approachLength gear20 ≤ 11.46 := by
  have hcos_ge := cos_pressureAngle20_ge
  have hcos_le := cos_pressureAngle20_le
  unfold approachLength
  rw [addendumRadius_sq_sub_baseRadius_sq_gear20,
    Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 11.46)]
  nlinarith [hcos_ge, hcos_le]

theorem approachLength_gear40_le : approachLength gear40 ≤ 18.8 := by
  have hcos_ge := cos_pressureAngle20_ge
  have hcos_le := cos_pressureAngle20_le
  unfold approachLength
  rw [addendumRadius_sq_sub_baseRadius_sq_gear40,
    Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 18.8)]
  nlinarith [hcos_ge, hcos_le]

/-! ## トロコイド干渉 -/

/-- **`gear20` ペアには歯元干渉がない。**

相手の歯先が作用線上でフォーム点に届く前に接触が始まる。 -/
theorem noFilletInterference_gear20 :
    NoFilletInterference gear20 gear20 40 pressureAngle20 := by
  refine noFilletInterference_of_approachLength_le gear20 gear20 40 pressureAngle20 ?_
  have hlo := sin_pressureAngle20_ge
  linarith [approachLength_gear20_le, formPos_gear20_le]

/-- **20×40 ペアにも歯元干渉がない（`gear20` 側のフォーム円）。** -/
theorem noFilletInterference_gear20_gear40 :
    NoFilletInterference gear20 gear40 60 pressureAngle20 := by
  refine noFilletInterference_of_approachLength_le gear20 gear40 60 pressureAngle20 ?_
  have hlo := sin_pressureAngle20_ge
  linarith [approachLength_gear40_le, formPos_gear20_le]

/-- **20×40 ペアの `gear40` 側のフォーム円も干渉しない。** -/
theorem noFilletInterference_gear40_gear20 :
    NoFilletInterference gear40 gear20 60 pressureAngle20 := by
  refine noFilletInterference_of_approachLength_le gear40 gear20 60 pressureAngle20 ?_
  have hlo := sin_pressureAngle20_ge
  linarith [approachLength_gear20_le, formPos_gear40_le]

/-- **`gear20` ペアの接触は常にフォーム円の外側で起こる。**

切下げがなく歯元干渉もないので、接触点は必ず involute 歯面の上にある。 -/
theorem formRadius_le_dist_gear20 {s : ℝ}
    (hs : s ∈ flankRange₁ gear20 ∩ flankRange₂ gear20 40 pressureAngle20) :
    formRadius gear20 ≤
      dist2D (lineOfActionPoint (baseRadius gear20) pressureAngle20 s) origin :=
  formRadius_le_dist_of_noFilletInterference gear20 gear20 40 pressureAngle20
    noUndercut_gear20 noFilletInterference_gear20 hs

end Example

end GearMesh2D
