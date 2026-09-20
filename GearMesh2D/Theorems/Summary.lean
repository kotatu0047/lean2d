import GearMesh2D.Theorems.ExtrusionMesh
import GearMesh2D.Theorems.UndercutMesh
import GearMesh2D.Theorems.ContactIntervalMesh
import GearMesh2D.Theorems.StandardGearMesh
import GearMesh2D.Theorems.TransmissionMesh

/-!
# まとめ（主定理の集約）

これまでに証明した性質を 1 つの定理に束ねる。個々の定理は各ファイルにあるが、
「設計パラメータからどこまで保証されるのか」を一望できるようにしておく。

* `mkStandard_summary` — 任意パラメータ `(m, z₁, z₂, α)` の標準歯車ペア
* `gear20_gear40_summary` — 具体例 `m = 2`, `z = 20 × 40`, `α = 20°`
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## 任意パラメータの標準歯車ペア -/

section MkStandard

variable {m α : ℝ} {z z₁ z₂ : ℕ}
  (hm : 0 < m) (hα : 0 < α) (hα' : α < Real.pi / 2)

/-- **任意パラメータの標準歯車に切下げがない条件は `2 ≤ z sin²α`。**

`α = 20°` なら `z ≥ 17.097…`、すなわち `z ≥ 18`。 -/
theorem noUndercut_mkStandard (hz : 0 < z) (h : 2 ≤ (z : ℝ) * Real.sin α ^ 2) :
    NoUndercut (mkStandard m z α hm hz hα hα') := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  rw [noUndercut_iff_teeth_ge]
  change 2 * (1 - (0 : ℝ)) / Real.sin α ^ 2 ≤ (z : ℝ)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **任意パラメータの標準歯車ペアについて保証されること。**

`z ≥ 17`（切下げ限界）、`cos α ≥ 3/4`（実用圧力角）、`2 ≤ z sin²α`（切下げなし）
の下で、噛み合い・臨界公差・伝達比・閉曲線歯廓・切下げなしがすべて成り立つ。 -/
theorem mkStandard_summary (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (h₁ : 17 ≤ z₁) (h₂ : 17 ≤ z₂)
    (hcos : 3 / 4 ≤ Real.cos α)
    (hu₁ : 2 ≤ (z₁ : ℝ) * Real.sin α ^ 2) (hu₂ : 2 ≤ (z₂ : ℝ) * Real.sin α ^ 2) :
    -- 標準中心距離で噛み合う
    NoRadialInterference (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα')
        (standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
          (mkStandard m z₂ α hm hz₂ hα hα')) ∧
      -- 臨界公差は `m/4`
      L_max (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα') = m / 4 ∧
      -- 設計通りの伝達比
      correctTransmission (mkStandard m z₁ α hm hz₁ hα hα')
        (mkStandard m z₂ α hm hz₂ hα hα')
        (standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
          (mkStandard m z₂ α hm hz₂ hα hα')) ∧
      -- 閉曲線歯廓が成立
      ClosedToothHypotheses (mkStandard m z₁ α hm hz₁ hα hα') ∧
      ClosedToothHypotheses (mkStandard m z₂ α hm hz₂ hα hα') ∧
      -- 切下げがない
      NoUndercut (mkStandard m z₁ α hm hz₁ hα hα') ∧
      NoUndercut (mkStandard m z₂ α hm hz₂ hα hα') :=
  ⟨nominal_noRadialInterference_mkStandard hm hα hα' hz₁ hz₂ h₁ h₂,
    L_max_mkStandard hm hα hα' hz₁ hz₂,
    correctTransmission_mkStandard hm hα hα' hz₁ hz₂ h₁ h₂,
    closedToothHypotheses_mkStandard hm hα hα' hz₁ h₁ hcos,
    closedToothHypotheses_mkStandard hm hα hα' hz₂ h₂ hcos,
    noUndercut_mkStandard hm hα hα' hz₁ hu₁,
    noUndercut_mkStandard hm hα hα' hz₂ hu₂⟩

end MkStandard

/-! ## 具体例 `m = 2`, `z = 20 × 40`, `α = 20°` -/

namespace Example

/-- **20×40 ペアについて証明したことのまとめ。**

噛み合い・公差・伝達比・かみあい率・切下げ・歯先の尖り・歯元干渉・
領域分離（2D と 3D）を 1 つの定理に束ねたもの。 -/
theorem gear20_gear40_summary (c₂ : Point2D) (b : ℝ)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance gear20 gear40) :
    -- ノミナル形状は標準中心距離 60 mm で噛み合う
    NoRadialInterference gear20 gear40 (standardCenterDistance gear20 gear40) ∧
      -- 臨界公差は 0.5 mm
      L_max gear20 gear40 = 0.5 ∧
      -- 公差 0.1 mm 以内の実形状も噛み合う
      NoRadialInterference gear20_actual gear40_actual
        (actualCenterDistance gear20_actual gear40_actual) ∧
      -- 伝達比は 2 : 1
      correctTransmission gear20 gear40 (standardCenterDistance gear20 gear40) ∧
      -- かみあい率は 1 以上（接触が途切れない）
      1 ≤ contactRatio gear20 gear40 60 pressureAngle20 ∧
      -- 切下げがない
      NoUndercut gear20 ∧ NoUndercut gear40 ∧
      -- 歯先が尖らない
      ToothTipNotPointed gear20 ∧ ToothTipNotPointed gear40 ∧
      -- 歯元（トロコイド）干渉がない
      NoFilletInterference gear20 gear40 60 pressureAngle20 ∧
      NoFilletInterference gear40 gear20 60 pressureAngle20 ∧
      -- 2D: 外郭と相手の芯が交わらない
      Disjoint (fullGearOutlineCurve gear20).image (rootCore gear40 c₂) ∧
      -- 3D: 歯幅 `b` の立体でも交わらない
      Disjoint (gearOutlineSolid gear20 b) (rootCoreSolid gear40 c₂ b) :=
  ⟨nominal_noRadialInterference_gear20_gear40,
    L_max_gear20_gear40,
    tolerance_implies_mesh_gear20_gear40,
    correctTransmission_gear20_gear40,
    one_le_contactRatio_gear20_gear40,
    noUndercut_gear20, noUndercut_gear40,
    toothTipNotPointed_gear20, toothTipNotPointed_gear40,
    noFilletInterference_gear20_gear40, noFilletInterference_gear40_gear20,
    fullGearOutline_disjoint_rootCore_gear20_gear40 c₂ hdist,
    gearOutlineSolid_disjoint_rootCoreSolid_gear20_gear40 c₂ b hdist⟩

end Example

end GearMesh2D
