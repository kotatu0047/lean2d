import GearMesh2D.Extrusion.HelicalContact
import GearMesh2D.Extrusion.Hausdorff3D
import GearMesh2D.Theorems.RegionMesh
import GearMesh2D.Theorems.ContactRatioMesh
import GearMesh2D.Theorems.ToleranceMesh

/-!
# 3D 立体・はすば歯車の具体例

`Extrusion/` の定理を `gear20` / `gear40` に適用する。平歯車の 3D 非干渉が
2D の結果からそのまま出ること、はすばにしても非干渉が保たれること、
重なりかみあい率で接触が途切れないことを確認する。
-/

namespace GearMesh2D

open GearProfile RigidTransform

namespace Example

/-! ## 平歯車の立体 -/

/-- **具体例: 歯幅 `b` の 20×40 ペアでは、`gear20` の外郭立体が `gear40` の
芯の立体と交わらない。** 2D の結果をそのまま押し出したもの。 -/
theorem gearOutlineSolid_disjoint_rootCoreSolid_gear20_gear40 (c₂ : Point2D) (b : ℝ)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance gear20 gear40) :
    Disjoint (gearOutlineSolid gear20 b) (rootCoreSolid gear40 c₂ b) :=
  extrudeSet_disjoint (fullGearOutline_disjoint_rootCore_gear20_gear40 c₂ hdist) b

/-- 具体例: 20×40 ペアは 3D でも領域レベルで非干渉。 -/
theorem noCoreOverlap3D_gear20_gear40 (c₁ c₂ : Point2D) (b : ℝ)
    (hdist : dist c₁ c₂ = standardCenterDistance gear20 gear40) :
    noCoreOverlap3D gear20 gear40 c₁ c₂ b :=
  noCoreOverlap3D_standard gear20 gear40 c₁ c₂ rfl (by norm_num [gear20, gear40]) rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset
    hdist

/-! ## はすば歯車 -/

/-- **具体例: はすばにしても（ねじれ率が何であっても）20×40 ペアは非干渉。** -/
theorem helicalNoCoreOverlap_gear20_gear40 (c₁ c₂ : Point2D) (k₁ k₂ b : ℝ)
    (hdist : dist c₁ c₂ = standardCenterDistance gear20 gear40) :
    helicalNoCoreOverlap gear20 gear40 c₁ c₂ k₁ k₂ b :=
  helicalNoCoreOverlap_standard gear20 gear40 c₁ c₂ k₁ k₂ b rfl
    (by norm_num [gear20, gear40]) rfl rfl
    gear20_addendumOffset gear20_dedendumOffset gear40_addendumOffset gear40_dedendumOffset
    hdist

/-! ## 3D 曲面の公差 -/

/-- **具体例: 公差 0.1 mm の `gear20` は、押し出した歯面としても 0.1 mm 以内。** -/
theorem hausdorffDist_surface_gear20 (b : ℝ) :
    Metric.hausdorffDist (gear20_actual.toothCurve.surface b)
      (gear20.toothCurve.surface b) ≤ 0.1 :=
  within_tolerance_hausdorffDist_surface_le (by norm_num) rfl rfl within_tolerance_gear20

/-! ## 重なりかみあい率 -/

theorem lengthOfAction_gear20_nonneg :
    0 ≤ lengthOfAction gear20 gear20 40 pressureAngle20 := by
  have h1 := approachLength_gear20_ge
  have h2 := sin_pressureAngle20_le
  unfold lengthOfAction
  linarith

/-- 具体例: 歯幅 20 mm、ねじれ率 `k = 0.02` rad/mm なら重なりかみあい率は 1 以上
（実際は `≈ 1.27`）。 -/
theorem one_le_overlapRatio_gear20 : 1 ≤ overlapRatio gear20 0.02 20 := by
  have hcos : 0 < Real.cos pressureAngle20 := by
    linarith [cos_pressureAngle20_ge]
  have hrb : baseRadius gear20 = 20 * Real.cos pressureAngle20 := by
    norm_num [baseRadius, pitchRadius, gear20]
  rw [overlapRatio, le_div_iff₀ (basePitch_pos gear20), one_mul, basePitch_gear20, hrb]
  nlinarith [Real.pi_lt_d4, hcos]

/-- **具体例: はすばの `gear20` ペアは、歯幅のどこかの高さで必ず接触している。**

横断面のかみあい率（`≈ 1.56`）に加えて重なりかみあい率（`≈ 1.27`）があるので、
総かみあい率は `≈ 2.8`。 -/
theorem exists_contact_gear20_helical (s : ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) 20, ∃ n : ℤ,
      s + baseRadius gear20 * 0.02 * z ∈
        contactInterval (basePitch gear20)
          (lengthOfAction gear20 gear20 40 pressureAngle20) n :=
  exists_contact_of_overlapRatio_ge gear20 gear20 40 pressureAngle20 0.02 20
    (by norm_num) (by norm_num) lengthOfAction_gear20_nonneg
    (by linarith [one_le_contactRatio_gear20, one_le_overlapRatio_gear20]) s

end Example

end GearMesh2D
