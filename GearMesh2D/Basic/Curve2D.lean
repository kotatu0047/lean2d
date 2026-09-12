import GearMesh2D.Basic.Real

/-!
# パラメータ曲線

`γ : ℝ → ℝ²` による曲線の基本操作。
-/

namespace GearMesh2D

/-- 実パラメータ上の 2D パラメータ曲線。 -/
structure ParamCurve where
  /-- 曲線上の点を返す。 -/
  γ : ℝ → Point2D
  /-- 有効パラメータ域 `[tMin, tMax]` の下限。 -/
  tMin : ℝ
  /-- 有効パラメータ域 `[tMin, tMax]` の上限。 -/
  tMax : ℝ
  tMin_le_tMax : tMin ≤ tMax

namespace ParamCurve

variable (c : ParamCurve)

/-- パラメータ `t` が曲線の定義域内にある。 -/
def InDomain (t : ℝ) : Prop :=
  c.tMin ≤ t ∧ t ≤ c.tMax

/-- 曲線上の 2 点間距離。 -/
noncomputable def distAt (t₁ t₂ : ℝ) : ℝ :=
  dist2D (c.γ t₁) (c.γ t₂)

end ParamCurve

/-- 2 つの曲線がパラメータごとに距離 `L` 以内にある（法線方向偏差の簡略モデル）。 -/
def curveWithinTolerance (cAct cNom : ParamCurve) (L : ℝ) : Prop :=
  ∀ t, cNom.InDomain t → dist2D (cAct.γ t) (cNom.γ t) ≤ L

end GearMesh2D
