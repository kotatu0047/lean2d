import GearMesh2D.Tolerance.Deviation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff 距離による公差モデル

`Basic/Curve2D.lean` の `curveWithinTolerance` は「同じパラメータ値どうしの
距離」で誤差を測るため、実形状の再パラメータ化に弱い。実際の加工誤差は
曲線を集合として比べるほうが自然なので、ここでは像集合どうしの Hausdorff
距離による公差を定義し、パラメータごとの公差がその十分条件であることを示す。

* `curveDirectedWithin` — 片側（`c₁` の各点が `c₂` 上に相手を持つ）
* `curveHausdorffWithinTolerance` — 両側
* `curveWithinTolerance_hausdorff` — パラメータごとの公差 ⇒ Hausdorff 公差
* `hausdorffDist_image_le` — Mathlib の `Metric.hausdorffDist` による上界
-/

namespace GearMesh2D

open GearProfile

namespace ParamCurve

/-- 曲線の像集合 `γ '' [tMin, tMax]`。 -/
noncomputable def image (c : ParamCurve) : Set Point2D :=
  c.γ '' Set.Icc c.tMin c.tMax

theorem mem_image_of_inDomain (c : ParamCurve) {t : ℝ} (ht : c.InDomain t) :
    c.γ t ∈ c.image :=
  ⟨t, ⟨ht.1, ht.2⟩, rfl⟩

theorem inDomain_of_mem_image (c : ParamCurve) {p : Point2D} (hp : p ∈ c.image) :
    ∃ t, c.InDomain t ∧ c.γ t = p := by
  rcases hp with ⟨t, ht, hpt⟩
  exact ⟨t, ⟨ht.1, ht.2⟩, hpt⟩

theorem image_nonempty (c : ParamCurve) : c.image.Nonempty :=
  ⟨c.γ c.tMin, c.mem_image_of_inDomain ⟨le_rfl, c.tMin_le_tMax⟩⟩

end ParamCurve

/-! ## 片側・両側の Hausdorff 型公差 -/

/-- `c₁` の各点が `c₂` 上に距離 `L` 以内の相手を持つ（片側 Hausdorff 条件）。 -/
def curveDirectedWithin (c₁ c₂ : ParamCurve) (L : ℝ) : Prop :=
  ∀ t, c₁.InDomain t → ∃ s, c₂.InDomain s ∧ dist2D (c₁.γ t) (c₂.γ s) ≤ L

/-- 2 曲線が Hausdorff 距離の意味で公差 `L` 以内にある。 -/
def curveHausdorffWithinTolerance (c₁ c₂ : ParamCurve) (L : ℝ) : Prop :=
  curveDirectedWithin c₁ c₂ L ∧ curveDirectedWithin c₂ c₁ L

theorem curveHausdorffWithinTolerance_comm (c₁ c₂ : ParamCurve) (L : ℝ) :
    curveHausdorffWithinTolerance c₁ c₂ L ↔ curveHausdorffWithinTolerance c₂ c₁ L :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- 公差は単調（`L ≤ L'` なら `L` 以内は `L'` 以内）。 -/
theorem curveHausdorffWithinTolerance_mono {c₁ c₂ : ParamCurve} {L L' : ℝ} (hLL : L ≤ L')
    (h : curveHausdorffWithinTolerance c₁ c₂ L) :
    curveHausdorffWithinTolerance c₁ c₂ L' := by
  constructor <;> intro t ht
  · obtain ⟨s, hs, hd⟩ := h.1 t ht; exact ⟨s, hs, hd.trans hLL⟩
  · obtain ⟨s, hs, hd⟩ := h.2 t ht; exact ⟨s, hs, hd.trans hLL⟩

/-! ## パラメータごとの公差との関係 -/

/-- 定義域が一致するなら、パラメータごとの公差は Hausdorff 型公差より強い。

同じパラメータ値 `s = t` を相手に選べばよい。 -/
theorem curveWithinTolerance_hausdorff {cAct cNom : ParamCurve} {L : ℝ}
    (hmin : cAct.tMin = cNom.tMin) (hmax : cAct.tMax = cNom.tMax)
    (h : curveWithinTolerance cAct cNom L) :
    curveHausdorffWithinTolerance cAct cNom L := by
  have hdom : ∀ t, cAct.InDomain t ↔ cNom.InDomain t := by
    intro t; unfold ParamCurve.InDomain; rw [hmin, hmax]
  refine ⟨fun t ht => ⟨t, (hdom t).mp ht, h t ((hdom t).mp ht)⟩, fun t ht => ⟨t, ?_, ?_⟩⟩
  · exact (hdom t).mpr ht
  · rw [dist2D_comm]; exact h t ht

/-! ## Mathlib の Hausdorff 距離による上界 -/

/-- 両側 Hausdorff 型公差なら、像集合の Hausdorff 距離が `L` 以下。 -/
theorem hausdorffDist_image_le {c₁ c₂ : ParamCurve} {L : ℝ} (hL : 0 ≤ L)
    (h : curveHausdorffWithinTolerance c₁ c₂ L) :
    Metric.hausdorffDist c₁.image c₂.image ≤ L := by
  refine Metric.hausdorffDist_le_of_mem_dist hL ?_ ?_
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := c₁.inDomain_of_mem_image hp
    obtain ⟨s, hs, hd⟩ := h.1 t ht
    exact ⟨c₂.γ s, c₂.mem_image_of_inDomain hs, hd⟩
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := c₂.inDomain_of_mem_image hp
    obtain ⟨s, hs, hd⟩ := h.2 t ht
    exact ⟨c₁.γ s, c₁.mem_image_of_inDomain hs, hd⟩

/-- パラメータごとの公差から直接 Hausdorff 距離の上界を得る。 -/
theorem hausdorffDist_image_le_of_curveWithinTolerance {cAct cNom : ParamCurve} {L : ℝ}
    (hL : 0 ≤ L) (hmin : cAct.tMin = cNom.tMin) (hmax : cAct.tMax = cNom.tMax)
    (h : curveWithinTolerance cAct cNom L) :
    Metric.hausdorffDist cAct.image cNom.image ≤ L :=
  hausdorffDist_image_le hL (curveWithinTolerance_hausdorff hmin hmax h)

/-- Hausdorff 型公差は像集合だけで決まる（再パラメータ化に不変）。

同じ像を持つ曲線どうしなら、どうパラメータを取り直しても公差判定は変わらない。
パラメータごとの `curveWithinTolerance` にはない性質。 -/
theorem curveHausdorffWithinTolerance_congr_image {c₁ c₁' c₂ c₂' : ParamCurve} {L : ℝ}
    (h₁ : c₁.image = c₁'.image) (h₂ : c₂.image = c₂'.image)
    (h : curveHausdorffWithinTolerance c₁ c₂ L) :
    curveHausdorffWithinTolerance c₁' c₂' L := by
  constructor <;> intro t ht
  · obtain ⟨u, hu, hup⟩ := c₁.inDomain_of_mem_image
      (h₁ ▸ c₁'.mem_image_of_inDomain ht)
    obtain ⟨s, hs, hd⟩ := h.1 u hu
    obtain ⟨v, hv, hvp⟩ := c₂'.inDomain_of_mem_image (h₂ ▸ c₂.mem_image_of_inDomain hs)
    exact ⟨v, hv, by rw [← hup, hvp]; exact hd⟩
  · obtain ⟨u, hu, hup⟩ := c₂.inDomain_of_mem_image
      (h₂ ▸ c₂'.mem_image_of_inDomain ht)
    obtain ⟨s, hs, hd⟩ := h.2 u hu
    obtain ⟨v, hv, hvp⟩ := c₁'.inDomain_of_mem_image (h₁ ▸ c₁.mem_image_of_inDomain hs)
    exact ⟨v, hv, by rw [← hup, hvp]; exact hd⟩

/-! ## 歯車プロファイルへの適用 -/

/-- `within_tolerance` の歯廓曲線部分を Hausdorff 距離の上界に読み替える。 -/
theorem within_tolerance_hausdorffDist_le {g' g : GearProfile} {Lr Lp : ℝ} (hL : 0 ≤ Lp)
    (hmin : g'.toothCurve.tMin = g.toothCurve.tMin)
    (hmax : g'.toothCurve.tMax = g.toothCurve.tMax)
    (h : within_tolerance g' g Lr Lp) :
    Metric.hausdorffDist g'.toothCurve.image g.toothCurve.image ≤ Lp :=
  hausdorffDist_image_le_of_curveWithinTolerance hL hmin hmax h.curve_le

end GearMesh2D
