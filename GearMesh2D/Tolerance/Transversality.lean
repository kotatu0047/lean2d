import GearMesh2D.Geometry.PitchCrossing
import GearMesh2D.Geometry.ClosedToothFillet
import GearMesh2D.Geometry.TrigBounds

/-!
# 横断性 — 歯形の偏差がピッチ円上でどれだけの周方向のずれになるか

歯形公差 `L` は歯面に垂直な方向の許容差である。噛み合いに効くのはピッチ円上の
**周方向**のずれなので、両者を繋ぐ係数が要る。ピッチ点での歯形の法線（作用線）は
円周方向と圧力角 `α` をなすので、周方向に `d` ずれると法線方向のずれは `d cos α`。
つまり法線方向の `L` は周方向の `L / cos α` に化ける。この係数 `1 / cos α` を
**近似ではなく等式から**導くのがこのファイル。

## 鍵になる事実: involute は互いに平行曲線

同じ基円 `r_b` の involute を基準角だけずらした族 `I_β` は、互いに距離 `r_b |β|` の
平行曲線になっている（糸の巻き出しで見ると、糸を `r_b β` だけ余分に繰り出した曲線）。
したがって

> `I_β` 上の点は、`I_0` の **どの点からも** `r_b |β|` 以上離れている

が成り立つ（`mul_abs_le_dist2D_rotate_involutePoint`）。証明は、`I_0` の法線が基円の
接線であることを使って距離を法線方向に射影し、残る 1 変数の不等式
`w - sin w ≤ a (1 - cos w)`（凸側）と `sin w - w cos w ≤ u (1 - cos w)`（凹側）に
帰着させる。どちらも `Geometry/TrigBounds.lean` の多項式評価で片が付く。

## 歯車への適用

ピッチ円上で公称交点から角度 `Δ` ずれた点は、`β = -Δ` の involute に乗っている。
上の評価から、その点はノミナル歯形のどの点からも `r_b |Δ|` 以上離れている。
対偶を取れば「ノミナル歯形から `L` 以内にあるなら `r_b |Δ| ≤ L`」、すなわち

`r_p |Δ| ≤ L / cos α`  （`r_b = r_p cos α` より）

で、これが横断性の係数である（`pitchCircle_shift_le_of_dist_le`）。

## 注意: 基円の近くでは成り立たない

`|β| ≤ a` という仮定が要る（`a` は点の involute パラメータ）。基円上（`a = 0`）では
involute に尖点があり、平行曲線の関係が壊れる。歯車では `a = tan α` なので、
`|Δ| ≤ tan α`（20° なら 0.36 rad ≈ 20.9°）は実際の公差に比べて桁違いに緩い。
-/

namespace GearMesh2D

/-! ## 1 変数の不等式 -/

/-- `sin v - v cos v ≥ 0`（`0 ≤ v ≤ 2`）。 -/
theorem zero_le_sin_sub_mul_cos {v : ℝ} (hv : 0 ≤ v) (hv2 : v ≤ 2) :
    0 ≤ Real.sin v - v * Real.cos v := by
  have hsin := sin_ge_septic hv
  have hcos := cos_le_quartic hv
  have hdrop : 0 ≤ v ^ 5 * (42 - v ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h1 : v - v ^ 3 / 6 ≤ Real.sin v := by nlinarith [hsin, hdrop]
  have h2 : v * Real.cos v ≤ v * (1 - v ^ 2 / 2 + v ^ 4 / 24) :=
    mul_le_mul_of_nonneg_left hcos hv
  have h3 : (0 : ℝ) ≤ v ^ 3 * (8 - v ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  nlinarith [h1, h2, h3]

/-- 凸側で要る不等式 `w - sin w ≤ a (1 - cos w)`（`w ≤ 2a`, `w ≤ 2`）。 -/
theorem sub_sin_le_mul_one_sub_cos {a w : ℝ} (ha : 0 ≤ a) (hw : w ≤ 2 * a) (hw2 : w ≤ 2) :
    w - Real.sin w ≤ a * (1 - Real.cos w) := by
  rcases le_or_gt w 0 with hle | hpos
  · have h1 : w - Real.sin w ≤ 0 := by linarith [Real.le_sin hle]
    have h2 : 0 ≤ a * (1 - Real.cos w) :=
      mul_nonneg ha (by linarith [Real.cos_le_one w])
    linarith
  · have hsin := sin_ge_septic hpos.le
    have hcos := cos_le_quartic hpos.le
    have h1 : w - Real.sin w ≤ w ^ 3 / 6 := by
      have hdrop : 0 ≤ w ^ 5 * (42 - w ^ 2) :=
        mul_nonneg (by positivity) (by nlinarith [hpos, hw2])
      nlinarith [hsin, hdrop]
    have h2 : a * (w ^ 2 / 2 - w ^ 4 / 24) ≤ a * (1 - Real.cos w) := by
      nlinarith [hcos, ha]
    have hw3 : (0 : ℝ) < w ^ 2 := by positivity
    have key : 4 * w ≤ a * (12 - w ^ 2) := by
      have k1 : 0 ≤ (a - w / 2) * (12 - w ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith [hpos, hw2])
      have k2 : 0 ≤ w * (4 - w ^ 2) := mul_nonneg hpos.le (by nlinarith [hpos, hw2])
      nlinarith [k1, k2]
    have h3 : w ^ 3 / 6 ≤ a * (w ^ 2 / 2 - w ^ 4 / 24) := by
      nlinarith [key, hw3]
    linarith

/-- 凹側で要る不等式 `sin w - w cos w ≤ u (1 - cos w)`（`w ≤ u`, `|w| ≤ 2`）。 -/
theorem sin_sub_mul_cos_le {u w : ℝ} (hu : 0 ≤ u) (hwu : w ≤ u)
    (hlo : -2 ≤ w) (hhi : w ≤ 2) :
    Real.sin w - w * Real.cos w ≤ u * (1 - Real.cos w) := by
  rcases le_or_gt w 0 with hle | hpos
  · have hv := zero_le_sin_sub_mul_cos (v := -w) (by linarith) (by linarith)
    rw [Real.sin_neg, Real.cos_neg] at hv
    have h2 : 0 ≤ u * (1 - Real.cos w) :=
      mul_nonneg hu (by linarith [Real.cos_le_one w])
    linarith
  · have hsin := sin_le_quintic hpos.le
    have hcos := cos_le_quartic hpos.le
    have h1 : Real.sin w - w * Real.cos w ≤ w ^ 3 / 3 := by
      have hc := cos_ge_sextic hpos.le
      have hmul := mul_le_mul_of_nonneg_left hc hpos.le
      have hdrop : 0 ≤ w ^ 5 * (24 - w ^ 2) :=
        mul_nonneg (by positivity) (by nlinarith [hpos, hhi])
      nlinarith [hsin, hmul, hdrop]
    have h2 : u * (w ^ 2 / 2 - w ^ 4 / 24) ≤ u * (1 - Real.cos w) := by nlinarith [hcos, hu]
    have h3 : w ^ 3 / 3 ≤ u * (w ^ 2 / 2 - w ^ 4 / 24) := by
      have k1 : 0 ≤ (u - w) * (12 - w ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith [hpos, hhi])
      have k2 : 0 ≤ w * (4 - w ^ 2) := mul_nonneg hpos.le (by nlinarith [hpos, hhi])
      have hw3 : (0 : ℝ) < w ^ 2 := by positivity
      nlinarith [k1, k2, hw3, hpos]
    linarith

/-! ## 点の補題 -/

theorem mkPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPoint x₁ y₁ - mkPoint x₂ y₂ = mkPoint (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp [mkPoint]

/-- 回転した involute は「糸を角度 `β` 進めた」形に書ける。 -/
theorem rotatePoint_involutePoint (r_b a β : ℝ) :
    rotatePoint β (involutePoint r_b a) =
      mkPoint (r_b * (Real.cos (a + β) + a * Real.sin (a + β)))
        (r_b * (Real.sin (a + β) - a * Real.cos (a + β))) := by
  unfold involutePoint
  rw [rotatePoint_mkPoint, Real.cos_add, Real.sin_add]
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

/-- 単位ベクトル `(sin θ, -cos θ)` 方向の成分は長さ以下。 -/
theorem abs_proj_le_norm_mkPoint (x y θ : ℝ) :
    |x * Real.sin θ - y * Real.cos θ| ≤ ‖mkPoint x y‖ := by
  rw [norm_mkPoint]
  have hsq : (x * Real.sin θ - y * Real.cos θ) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x * Real.cos θ + y * Real.sin θ), Real.sin_sq_add_cos_sq θ]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at this

theorem dist2D_rotatePoint (θ : ℝ) (p q : Point2D) :
    dist2D (rotatePoint θ p) (rotatePoint θ q) = dist2D p q := by
  have hp : p = mkPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp [mkPoint]
  have hq : q = mkPoint (q 0) (q 1) := by ext i; fin_cases i <;> simp [mkPoint]
  rw [dist2D, dist2D, dist_eq_norm, dist_eq_norm]
  conv_lhs => rw [hp, hq, rotatePoint_mkPoint, rotatePoint_mkPoint, mkPoint_sub]
  conv_rhs => rw [hp, hq, mkPoint_sub]
  rw [norm_mkPoint, norm_mkPoint]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem dist2D_mirrorPoint (p q : Point2D) :
    dist2D (mirrorPoint p) (mirrorPoint q) = dist2D p q := by
  have hp : p = mkPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp [mkPoint]
  have hq : q = mkPoint (q 0) (q 1) := by ext i; fin_cases i <;> simp [mkPoint]
  rw [dist2D, dist2D, dist_eq_norm, dist_eq_norm]
  conv_lhs => rw [hp, hq]
  conv_rhs => rw [hp, hq]
  unfold mirrorPoint
  rw [mkPoint_sub, mkPoint_sub, norm_mkPoint, norm_mkPoint]
  congr 1
  simp [mkPoint]
  ring

/-! ## involute の平行曲線としての性質 -/

/-- 凸側（`0 ≤ β`）。法線は `I_0` 側の糸の方向 `n(b)` を取る。 -/
theorem mul_le_dist2D_rotate_involutePoint {r_b a b β : ℝ} (hrb : 0 ≤ r_b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hβa : β ≤ a) (hab : a + β ≤ 2) :
    r_b * β ≤ dist2D (rotatePoint β (involutePoint r_b a)) (involutePoint r_b b) := by
  set w := a + β - b with hwdef
  set Dx := r_b * (Real.cos (a + β) + a * Real.sin (a + β)) -
    r_b * (Real.cos b + b * Real.sin b) with hDx
  set Dy := r_b * (Real.sin (a + β) - a * Real.cos (a + β)) -
    r_b * (Real.sin b - b * Real.cos b) with hDy
  have hsub : rotatePoint β (involutePoint r_b a) - involutePoint r_b b = mkPoint Dx Dy := by
    rw [rotatePoint_involutePoint]
    unfold involutePoint
    rw [mkPoint_sub]
  have hproj : Dx * Real.sin b - Dy * Real.cos b = r_b * (a * Real.cos w - Real.sin w - b) := by
    have hab' : a + β = w + b := by rw [hwdef]; ring
    rw [hDx, hDy, hab', Real.cos_add, Real.sin_add]
    linear_combination (r_b * (a * Real.cos w - Real.sin w - b)) * Real.sin_sq_add_cos_sq b
  have hw1 : w ≤ 2 * a := by rw [hwdef]; linarith
  have hw2 : w ≤ 2 := by rw [hwdef]; linarith
  have hkey := sub_sin_le_mul_one_sub_cos ha hw1 hw2
  have hscal : a * Real.cos w - Real.sin w - b ≤ -β := by
    have hβw : β = w - a + b := by rw [hwdef]; ring
    rw [hβw]
    nlinarith [hkey]
  have hdist : dist2D (rotatePoint β (involutePoint r_b a)) (involutePoint r_b b)
      = ‖mkPoint Dx Dy‖ := by rw [dist2D, dist_eq_norm, hsub]
  have hle := abs_proj_le_norm_mkPoint Dx Dy b
  rw [hproj] at hle
  have hneg : r_b * (a * Real.cos w - Real.sin w - b) ≤ -(r_b * β) := by nlinarith [hscal, hrb]
  have : r_b * β ≤ |r_b * (a * Real.cos w - Real.sin w - b)| := by
    rw [abs_of_nonpos (by nlinarith [hneg, hrb, hβ])]
    linarith
  rw [hdist]
  linarith

/-- 凹側（`β ≤ 0`）。法線は `P` 側の糸の方向 `n(a + β)` を取る。 -/
theorem neg_mul_le_dist2D_rotate_involutePoint {r_b a b β : ℝ} (hrb : 0 ≤ r_b)
    (hu : 0 ≤ a + β) (hb : 0 ≤ b) (hβ : β ≤ 0)
    (hlo : -2 ≤ a + β - b) (hhi : a + β - b ≤ 2) :
    r_b * (-β) ≤ dist2D (rotatePoint β (involutePoint r_b a)) (involutePoint r_b b) := by
  set w := a + β - b with hwdef
  set Dx := r_b * (Real.cos (a + β) + a * Real.sin (a + β)) -
    r_b * (Real.cos b + b * Real.sin b) with hDx
  set Dy := r_b * (Real.sin (a + β) - a * Real.cos (a + β)) -
    r_b * (Real.sin b - b * Real.cos b) with hDy
  have hsub : rotatePoint β (involutePoint r_b a) - involutePoint r_b b = mkPoint Dx Dy := by
    rw [rotatePoint_involutePoint]
    unfold involutePoint
    rw [mkPoint_sub]
  have habw : a + β = w + b := by rw [hwdef]; ring
  have hproj : Dx * Real.sin (a + β) - Dy * Real.cos (a + β) =
      r_b * (a - Real.sin w - b * Real.cos w) := by
    rw [hDx, hDy, habw, Real.cos_add, Real.sin_add]
    linear_combination (r_b * a * (Real.sin w ^ 2 + Real.cos w ^ 2) - r_b * b * Real.cos w -
        r_b * Real.sin w) * Real.sin_sq_add_cos_sq b +
      (r_b * a) * Real.sin_sq_add_cos_sq w
  have hkey := sin_sub_mul_cos_le (u := a + β) (w := w) hu (by rw [hwdef]; linarith) hlo hhi
  have hscal : -β ≤ a - Real.sin w - b * Real.cos w := by
    have hbw : b = a + β - w := by rw [hwdef]; ring
    rw [hbw]
    nlinarith [hkey]
  have hdist : dist2D (rotatePoint β (involutePoint r_b a)) (involutePoint r_b b)
      = ‖mkPoint Dx Dy‖ := by rw [dist2D, dist_eq_norm, hsub]
  have hle := abs_proj_le_norm_mkPoint Dx Dy (a + β)
  rw [hproj] at hle
  have hnn : 0 ≤ r_b * (a - Real.sin w - b * Real.cos w) :=
    mul_nonneg hrb (by linarith)
  have : r_b * (-β) ≤ |r_b * (a - Real.sin w - b * Real.cos w)| := by
    rw [abs_of_nonneg hnn]
    nlinarith [hscal, hrb]
  rw [hdist]
  linarith

/-- **同じ基円の involute は互いに距離 `r_b |β|` 以上離れている。**

基準角を `β` ずらした involute 上の点は、元の involute の **どの点からも**
`r_b |β|` 以上離れている。`|β| ≤ a` は基円上の尖点を避けるための仮定。 -/
theorem mul_abs_le_dist2D_rotate_involutePoint {r_b a b β : ℝ} (hrb : 0 ≤ r_b)
    (hb : 0 ≤ b) (hβa : |β| ≤ a) (hab : a + |β| ≤ 2) (hlo : -2 ≤ a + β - b) :
    r_b * |β| ≤ dist2D (rotatePoint β (involutePoint r_b a)) (involutePoint r_b b) := by
  have ha : 0 ≤ a := le_trans (abs_nonneg β) hβa
  rcases le_or_gt 0 β with hpos | hneg
  · rw [abs_of_nonneg hpos] at hβa hab ⊢
    exact mul_le_dist2D_rotate_involutePoint hrb ha hb hpos hβa hab
  · rw [abs_of_neg hneg] at hβa hab ⊢
    exact neg_mul_le_dist2D_rotate_involutePoint hrb (by linarith) hb hneg.le hlo
      (by linarith)

/-! ## 歯車への適用 -/

open GearProfile

/-- ピッチ円上の公称交点から角度 `Δ` ずれた点は、`β = -Δ` の involute に乗っている。 -/
theorem pitchCirclePoint_eq_rotate_involutePoint (g : GearProfile) (Δ : ℝ) :
    circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ) =
      rotatePoint (toothHalfAngle g)
        (mirrorPoint (rotatePoint (-Δ)
          (involutePoint (baseRadius g) (Real.tan g.pressureAngle)))) := by
  rw [involutePoint_eq_circularArcPoint_polar, baseRadius_mul_sqrt_eq_pitchRadius,
    involutePolarShift_at_pitch, rotatePoint_circularArc, mirrorPoint_circularArcPoint,
    rotatePoint_circularArc]
  congr 1
  rw [toothHalfAngle_eq_pitchHalfAngle_add]
  ring

/-- **ピッチ円上で角度 `Δ` ずれた点は、右フランクのどの involute 点からも
`r_b |Δ|` 以上離れている。** -/
theorem mul_abs_le_dist_pitchCircle_rightFlank (g : GearProfile) (Δ t : ℝ)
    (hb : 0 ≤ baseRadius g) (ht : 0 ≤ t)
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t) :
    baseRadius g * |Δ| ≤
      dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
        (rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t)) := by
  rw [pitchCirclePoint_eq_rotate_involutePoint, ← mirrorPoint_involutePoint,
    dist2D_rotatePoint, dist2D_mirrorPoint]
  have habs : |(-Δ)| = |Δ| := abs_neg Δ
  have := mul_abs_le_dist2D_rotate_involutePoint (r_b := baseRadius g)
    (a := Real.tan g.pressureAngle) (b := t) (β := -Δ) hb ht
    (by rw [habs]; exact hΔ) (by rw [habs]; exact hab) (by linarith)
  rwa [habs] at this

/-- **横断性の係数 `1 / cos α`。**

ピッチ円上の点がノミナル歯形から `L` 以内にあるなら、公称交点からの
**周方向のずれ** は `L / cos α` 以内。`r_b = r_p cos α` から出る。 -/
theorem pitchCircle_shift_le_of_dist_le (g : GearProfile) (Δ t L : ℝ)
    (hp : 0 ≤ pitchRadius g) (ht : 0 ≤ t)
    (hΔ : |Δ| ≤ Real.tan g.pressureAngle)
    (hab : Real.tan g.pressureAngle + |Δ| ≤ 2)
    (hlo : -2 ≤ Real.tan g.pressureAngle - Δ - t)
    (hd : dist2D (circularArcPoint (pitchRadius g) (pitchHalfAngle g + Δ))
      (rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t)) ≤ L) :
    pitchRadius g * |Δ| ≤ L / Real.cos g.pressureAngle := by
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hb : 0 ≤ baseRadius g := by
    unfold baseRadius; exact mul_nonneg hp hcos.le
  have hkey := mul_abs_le_dist_pitchCircle_rightFlank g Δ t hb ht hΔ hab hlo
  have hbr : baseRadius g = pitchRadius g * Real.cos g.pressureAngle := rfl
  rw [hbr] at hkey
  rw [le_div_iff₀ hcos]
  calc pitchRadius g * |Δ| * Real.cos g.pressureAngle
      = pitchRadius g * Real.cos g.pressureAngle * |Δ| := by ring
    _ ≤ _ := hkey
    _ ≤ L := hd

end GearMesh2D
