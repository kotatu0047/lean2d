import GearMesh2D.Extrusion.HelicalContact
import GearMesh2D.Meshing.ContactInterval

/-!
# はすば歯車の接触線

平歯車では接触は作用線上の 1 点だが、はすば歯車では歯が高さとともにねじれて
いるので、高さ `z` の断面は `k z` だけ余分に回った状態にある。したがって
接触点は作用線上を `r_b k z` だけ進み、**作用平面（作用線 × 歯幅）の中で
斜めの直線**（接触線）を描く。

* 接触位置が高さの 1 次関数であること（`contactPos_helical`）— これが
  `Extrusion/HelicalContact.lean` の重なりかみあい率の根拠
* 接触線の傾きは基礎円筒上のねじれ角 `tan β_b = r_b k = cos α tan β`
* 接触している高さの範囲は区間（接触線が作用平面の矩形を横切る区間）
-/

namespace GearMesh2D

open GearProfile

/-! ## 接触位置の高さ依存 -/

/-- **高さ `z` の断面では歯車が `k z` だけ余分に回っているので、接触点は
作用線上を `r_b k z` だけ進む。**

`Extrusion/HelicalContact.lean` の重なりかみあい率が仮定していた「ずれ」の導出。 -/
theorem contactPos_helical (g : GearProfile) (k αw θ z : ℝ) :
    contactPos (baseRadius g) αw (θ + k * z) =
      contactPos (baseRadius g) αw θ + baseRadius g * k * z := by
  unfold contactPos
  ring

/-- はすば歯車の高さ `z` での接触点（3D）。 -/
noncomputable def helicalContactPoint (g : GearProfile) (k αw θ z : ℝ) : Point3D :=
  extrude (contactPoint (baseRadius g) αw (θ + k * z)) z

/-- **接触点は作用平面内の直線上を動く。**

高さ `z` の接触点は、作用線上の位置 `s(z) = s(0) + r_b k z` の点を高さ `z` に
押し出したもの。`(s, z)` 平面で見れば傾き `r_b k` の直線。 -/
theorem helicalContactPoint_eq (g : GearProfile) (k αw θ z : ℝ) :
    helicalContactPoint g k αw θ z =
      extrude (lineOfActionPoint (baseRadius g) αw
        (contactPos (baseRadius g) αw θ + baseRadius g * k * z)) z := by
  unfold helicalContactPoint
  rw [contactPoint_eq_lineOfActionPoint, contactPos_helical]

/-- 平歯車（`k = 0`）ではどの高さでも同じ接触位置。 -/
theorem helicalContactPoint_zero (g : GearProfile) (αw θ z : ℝ) :
    helicalContactPoint g 0 αw θ z = extrude (contactPoint (baseRadius g) αw θ) z := by
  unfold helicalContactPoint
  norm_num

/-! ## 基礎円筒上のねじれ角 -/

/-- **接触線の傾き（基礎円筒上のねじれ角）は `tan β_b = cos α tan β`。**

ピッチ円筒上のねじれ角 `β`（ねじれ率 `k = tan β / r_p`）に対する古典的な関係。 -/
theorem baseRadius_mul_helixRate (g : GearProfile) (β : ℝ) :
    baseRadius g * (Real.tan β / pitchRadius g) = Real.cos g.pressureAngle * Real.tan β := by
  have hz : (0 : ℝ) < (g.teeth : ℝ) := by exact_mod_cast g.teeth_pos
  have hm := g.module_pos
  have hp : pitchRadius g ≠ 0 := by unfold pitchRadius; positivity
  unfold baseRadius
  field_simp

/-! ## 接触している高さの範囲 -/

/-- **接触線が作用平面の矩形を横切る高さの範囲は区間。**

接触位置が高さの 1 次関数なので、接触区間 `[lo, hi]` に入る高さの集合は
区間になる（接触線は矩形に 1 回だけ出入りする）。 -/
theorem contactHeights_eq_Icc (g : GearProfile) (k s₀ lo hi b : ℝ)
    (hk : 0 < baseRadius g * k) :
    {z : ℝ | z ∈ Set.Icc 0 b ∧ s₀ + baseRadius g * k * z ∈ Set.Icc lo hi} =
      Set.Icc (max 0 ((lo - s₀) / (baseRadius g * k)))
        (min b ((hi - s₀) / (baseRadius g * k))) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff,
    le_div_iff₀ hk, div_le_iff₀ hk]
  constructor
  · rintro ⟨⟨hz0, hzb⟩, hlo, hhi⟩
    exact ⟨⟨hz0, by linarith⟩, hzb, by linarith⟩
  · rintro ⟨⟨hz0, hlo⟩, hzb, hhi⟩
    exact ⟨⟨hz0, hzb⟩, by linarith, by linarith⟩

/-- **総かみあい率が 1 以上なら、どの回転角でも歯幅のどこかの高さで接触している。**

`Meshing/ContactRatio.lean` の `exists_contact_at_angle`（平歯車）のはすば版で、
接触位置を回転角の言葉で書いたもの。 -/
theorem exists_contact_at_angle_helical (g₁ g₂ : GearProfile) (a αw k b : ℝ)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hL : 0 ≤ lengthOfAction g₁ g₂ a αw)
    (h : 1 ≤ totalContactRatio g₁ g₂ a αw k b) (θ : ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) b, ∃ n : ℤ,
      contactPos (baseRadius g₁) αw (θ + k * z) ∈
        contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) n := by
  obtain ⟨z, hz, n, hn⟩ :=
    exists_contact_of_one_le_totalContactRatio g₁ g₂ a αw k b hk hb hL h
      (contactPos (baseRadius g₁) αw θ)
  exact ⟨z, hz, n, by rw [contactPos_helical]; exact hn⟩

end GearMesh2D
