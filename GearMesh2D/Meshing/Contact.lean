import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Meshing.NoRadialInterference
import GearMesh2D.Theorems.NominalMesh

/-!
# 接触条件（弱い版）

ピッチ円上での接触・共役条件の簡略モデル（Phase 3）。
-/

namespace GearMesh2D

open GearProfile

/-- ピッチ円が標準中心距離で外接している。 -/
def pitchCirclesTangent (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  a = standardCenterDistance g₁ g₂

theorem baseRadius_div_pitchRadius (g : GearProfile) :
    baseRadius g / pitchRadius g = Real.cos g.pressureAngle := by
  rw [div_eq_iff (pitchRadius_ne_zero g)]
  unfold baseRadius pitchRadius
  ring

/-- **かみ合わせられる対であるための、歯車 2 枚だけで決まる条件。**

モジュールと圧力角が一致すること。中心距離も歯形の誤差も関係しない、
純粋に 2 枚の諸元の条件である。

これは基礎円ピッチ `p_b = π m cos α` が一致することと同値で（`basePitch_eq`）、
かみあい率が意味を持つための前提でもある——`contactRatio` は
`lengthOfAction / basePitch g₁` と `g₁` のピッチで割るので、2 枚のピッチが
違えば「かみあい率」という量自体が定義できない。 -/
def MeshablePair (g₁ g₂ : GearProfile) : Prop :=
  g₁.module = g₂.module ∧ g₁.pressureAngle = g₂.pressureAngle

theorem MeshablePair.module_eq {g₁ g₂ : GearProfile} (h : MeshablePair g₁ g₂) :
    g₁.module = g₂.module := h.1

theorem MeshablePair.pressureAngle_eq {g₁ g₂ : GearProfile} (h : MeshablePair g₁ g₂) :
    g₁.pressureAngle = g₂.pressureAngle := h.2

/-- かみ合わせられる対なら基礎円ピッチが一致する。 -/
theorem MeshablePair.basePitch_eq {g₁ g₂ : GearProfile} (h : MeshablePair g₁ g₂) :
    basePitch g₁ = basePitch g₂ :=
  GearMesh2D.basePitch_eq g₁ g₂ h.1 h.2

/-- 基円とピッチ円の比も一致する（involute の共役性が要求する形）。 -/
theorem MeshablePair.baseRadius_div_eq {g₁ g₂ : GearProfile} (h : MeshablePair g₁ g₂) :
    g₁.baseRadius / g₁.pitchRadius = g₂.baseRadius / g₂.pitchRadius := by
  rw [baseRadius_div_pitchRadius g₁, baseRadius_div_pitchRadius g₂, h.2]

/-- **共役な involute 対。**`MeshablePair` と同じ条件。

以前は「圧力角が一致」かつ「基円/ピッチ比が一致」の連言だったが、後者は
`baseRadius / pitchRadius = cos α` なので前者から従う冗長な条件だった
（`MeshablePair.baseRadius_div_eq`）。代わりに抜けていたモジュールの
一致を入れてある——圧力角だけが合っていてモジュールが違う 2 枚は
共役ではない。 -/
abbrev conjugateInvolutePair (g₁ g₂ : GearProfile) : Prop := MeshablePair g₁ g₂

theorem conjugateInvolutePair_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂) :
    conjugateInvolutePair g₁ g₂ := by
  exact ⟨h.module_eq, h.pressureAngle_eq⟩

/-- ピッチ点で接触可能（`NoRadialInterference` + ピッチ円外接 + 共役ペア）。 -/
def pitchPointContact (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  NoRadialInterference g₁ g₂ a ∧ pitchCirclesTangent g₁ g₂ a ∧ conjugateInvolutePair g₁ g₂

theorem pitchPointContact_standard (g₁ g₂ : GearProfile)
    (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    pitchPointContact g₁ g₂ (standardCenterDistance g₁ g₂) := by
  exact ⟨nominal_noRadialInterference g₁ g₂ h h₁ h₂ h₃ h₄, rfl,
    conjugateInvolutePair_standard g₁ g₂ h⟩

end GearMesh2D
