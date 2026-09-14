import GearMesh2D.Extrusion.Solid
import GearMesh2D.Tolerance.Hausdorff

/-!
# 押し出し曲面の Hausdorff 公差

`Tolerance/Hausdorff.lean` の 2D の Hausdorff 型公差を、押し出し曲面（3D）に
持ち上げる。同じ高さで比べれば 3D の距離は 2D の距離に一致するので、
**2D の公差はそのまま 3D 曲面の公差になる**。

`gear_mesh_2d_prototype.md` の拡張パス「3D: Hausdorff 距離による公差」に対応する。
-/

namespace GearMesh2D

open GearProfile

namespace ParamCurve

/-- 曲線の像を高さ `[0, b]` に押し出した曲面（点集合）。 -/
noncomputable def surface (c : ParamCurve) (b : ℝ) : Set Point3D :=
  extrudeSet c.image b

theorem surface_nonempty (c : ParamCurve) {b : ℝ} (hb : 0 ≤ b) : (c.surface b).Nonempty :=
  ⟨extrude (c.γ c.tMin) 0,
    extrude_mem_extrudeSet (c.mem_image_of_inDomain ⟨le_rfl, c.tMin_le_tMax⟩) ⟨le_rfl, hb⟩⟩

end ParamCurve

/-- **片側 Hausdorff 公差は押し出し曲面にそのまま持ち上がる。** -/
theorem directedWithin_surface {c₁ c₂ : ParamCurve} {L b : ℝ}
    (h : curveDirectedWithin c₁ c₂ L) :
    ∀ q ∈ c₁.surface b, ∃ q' ∈ c₂.surface b, dist3D q q' ≤ L := by
  rintro q ⟨p, hp, z, hz, rfl⟩
  obtain ⟨t, ht, rfl⟩ := c₁.inDomain_of_mem_image hp
  obtain ⟨s, hs, hd⟩ := h t ht
  refine ⟨extrude (c₂.γ s) z,
    extrude_mem_extrudeSet (c₂.mem_image_of_inDomain hs) hz, ?_⟩
  rw [dist3D_extrude_same]
  exact hd

/-- **押し出し曲面の Hausdorff 距離は 2D の公差以下。** -/
theorem hausdorffDist_surface_le {c₁ c₂ : ParamCurve} {L b : ℝ} (hL : 0 ≤ L)
    (h : curveHausdorffWithinTolerance c₁ c₂ L) :
    Metric.hausdorffDist (c₁.surface b) (c₂.surface b) ≤ L := by
  refine Metric.hausdorffDist_le_of_mem_dist hL ?_ ?_
  · intro q hq
    obtain ⟨q', hq', hd⟩ := directedWithin_surface h.1 q hq
    exact ⟨q', hq', hd⟩
  · intro q hq
    obtain ⟨q', hq', hd⟩ := directedWithin_surface h.2 q hq
    exact ⟨q', hq', hd⟩

/-- パラメータごとの 2D 公差から、押し出し曲面の Hausdorff 距離の上界を得る。 -/
theorem hausdorffDist_surface_le_of_curveWithinTolerance {cAct cNom : ParamCurve} {L b : ℝ}
    (hL : 0 ≤ L) (hmin : cAct.tMin = cNom.tMin) (hmax : cAct.tMax = cNom.tMax)
    (h : curveWithinTolerance cAct cNom L) :
    Metric.hausdorffDist (cAct.surface b) (cNom.surface b) ≤ L :=
  hausdorffDist_surface_le hL (curveWithinTolerance_hausdorff hmin hmax h)

/-- **公差 `L` 以内の歯車ペアは、歯面（3D 曲面）としても `L` 以内。**

`Tolerance/Deviation.lean` の `within_tolerance` から、押し出した歯面の
Hausdorff 距離の上界が出る。2D の公差論がそのまま 3D の歯面に効く。 -/
theorem within_tolerance_hausdorffDist_surface_le {g' g : GearProfile} {Lr Lp b : ℝ}
    (hL : 0 ≤ Lp)
    (hmin : g'.toothCurve.tMin = g.toothCurve.tMin)
    (hmax : g'.toothCurve.tMax = g.toothCurve.tMax)
    (h : within_tolerance g' g Lr Lp) :
    Metric.hausdorffDist (g'.toothCurve.surface b) (g.toothCurve.surface b) ≤ Lp :=
  hausdorffDist_surface_le_of_curveWithinTolerance hL hmin hmax h.curve_le

end GearMesh2D
