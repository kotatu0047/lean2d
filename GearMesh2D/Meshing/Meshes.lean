import GearMesh2D.Meshing.ContactRatio

/-!
# かみ合う（`Meshes`）

**この名前は一番強い主張を指す。**2 つの歯車が「かみ合う」と言えるには、
2 つのことが要る。

* 歯先が相手の歯底に当たらないこと（`NoRadialInterference`）——静的な条件で、
  半径の関係だけで決まる
* 回転しても接触が途切れないこと（かみあい率 `ε ≥ 1`）——動的な条件で、
  かみあい長さと基礎円ピッチの比で決まる

片方だけでは足りない。半径が干渉しなくても `ε < 1` なら歯が離れる瞬間があり、
そこで駆動が途切れる（`ContactRatio.lean` の被覆の議論）。逆に `ε ≥ 1` でも
歯先が歯底を突けば回らない。

弱いほうの条件を `Meshes` と呼んでいた頃は、`Meshes` が成り立っているのに
かみ合わない設計が作れてしまった。名前が主張より弱いのは危ないので、
弱いほうは `NoRadialInterference` に改名してある。
-/

namespace GearMesh2D

open GearProfile

/-- **2 歯車が中心距離 `a`・作用圧力角 `α_w` でかみ合う。**

半径方向の非干渉と、かみあい率 `ε ≥ 1` の両方。 -/
def Meshes (g₁ g₂ : GearProfile) (a αw : ℝ) : Prop :=
  NoRadialInterference g₁ g₂ a ∧ 1 ≤ contactRatio g₁ g₂ a αw

theorem Meshes.noRadialInterference {g₁ g₂ : GearProfile} {a αw : ℝ}
    (h : Meshes g₁ g₂ a αw) : NoRadialInterference g₁ g₂ a := h.1

theorem Meshes.one_le_contactRatio {g₁ g₂ : GearProfile} {a αw : ℝ}
    (h : Meshes g₁ g₂ a αw) : 1 ≤ contactRatio g₁ g₂ a αw := h.2

/-- かみあい率の条件は基礎円ピッチとかみあい長さの比較と同じ。 -/
theorem meshes_iff (g₁ g₂ : GearProfile) (a αw : ℝ) :
    Meshes g₁ g₂ a αw ↔
      NoRadialInterference g₁ g₂ a ∧ basePitch g₁ ≤ lengthOfAction g₁ g₂ a αw := by
  unfold Meshes
  rw [one_le_contactRatio_iff]

end GearMesh2D
