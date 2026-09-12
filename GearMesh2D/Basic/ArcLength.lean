import GearMesh2D.Basic.Curve2D
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# 弧長

パラメータ曲線の弧長を **全変動**（`eVariationOn`）として定義する。

閉曲線歯廓 `closedToothCurve` は 4 区間の貼り合わせで接続点では微分可能でない
ため、`∫ ‖γ'‖` ではなく全変動で定義する。値は `ℝ≥0∞` で、非可測長の曲線では
`⊤` になる。

involute 区間のように滑らかな部分については `Geometry/InvoluteArcLength.lean`
で速さの積分による閉じた式を与える。
-/

namespace GearMesh2D

namespace ParamCurve

/-- 曲線の弧長（定義域 `[tMin, tMax]` 上の全変動）。 -/
noncomputable def arcLength (c : ParamCurve) : ENNReal :=
  eVariationOn c.γ (Set.Icc c.tMin c.tMax)

/-- **弦は弧より短い**（2 点間の距離は弧長以下）。 -/
theorem edist_le_arcLength (c : ParamCurve) {x y : ℝ}
    (hx : c.InDomain x) (hy : c.InDomain y) :
    edist (c.γ x) (c.γ y) ≤ c.arcLength :=
  eVariationOn.edist_le _ ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩

/-- 部分区間の弧長は全体の弧長以下。 -/
theorem eVariationOn_subinterval_le (c : ParamCurve) {a b : ℝ}
    (hab : Set.Icc a b ⊆ Set.Icc c.tMin c.tMax) :
    eVariationOn c.γ (Set.Icc a b) ≤ c.arcLength :=
  eVariationOn.mono _ hab

/-- **弧長は分割に対して加法的。** -/
theorem arcLength_split (c : ParamCurve) {b : ℝ} (hb : c.InDomain b) :
    eVariationOn c.γ (Set.Icc c.tMin b) + eVariationOn c.γ (Set.Icc b c.tMax) =
      c.arcLength := by
  have h := eVariationOn.Icc_add_Icc c.γ (s := Set.Icc c.tMin c.tMax)
    hb.1 hb.2 ⟨hb.1, hb.2⟩
  simp only [Set.Icc_inter_Icc, max_self, min_self, min_eq_right hb.2,
    max_eq_right hb.1] at h
  exact h

/-- 定数曲線の弧長は 0。 -/
theorem arcLength_const (p : Point2D) (tMin tMax : ℝ) (h : tMin ≤ tMax) :
    arcLength ⟨fun _ => p, tMin, tMax, h⟩ = 0 := by
  refine eVariationOn.constant_on ?_
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
  rfl

end ParamCurve

end GearMesh2D
