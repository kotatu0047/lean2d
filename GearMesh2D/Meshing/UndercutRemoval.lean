import GearMesh2D.Geometry.RackGeneration
import GearMesh2D.Meshing.LineOfAction

/-!
# 切下げは実際に歯面を削り取る

`Geometry/RackGeneration.lean` では切下げを「工具の歯先線が干渉点より深いところで
作用線を横切ること」と **定義** した。ここではそれが本当に歯面を削ることを示す。

## 筋道

工具のフランクは直線なので、その直線からの符号付き距離
`flankSignedDist`（作用線方向を正）で「どちら側にあるか」が測れる。
工具の材料は負の側、歯車の材料は正の側にある。

歯車座標系では、転がり角 `φ` の工具フランク線は involute のパラメータ
`t' = tan α - φ` の点における接線である（創成定理）。involute 上の点
（パラメータ `t`）とこの接線との符号付き距離は

`σ(t, t') = r_b (sin(t - t') - t cos(t - t') + t')`

と閉じた式で書ける。ここから

* **`t, t' ≥ 0` なら `σ ≥ 0`** — 工具が基円の接点より手前で切っている限り、
  歯面は決して工具の材料側に入らない（＝削られない）
* **`t' < 0` なら `σ < 0` となる `t > 0` が存在する** — 工具が基円の接点を
  越えて切ると、基円のすぐ外側の歯面が工具の材料側に入る（＝削られる）

が出る。工具が基円の接点を越えて切ることは
`rackCutDistance > interferenceDistance`、すなわち切下げの条件そのものなので、
**切下げが起きること ⟺ 歯面が削り取られること** が確定する。

## モデル化について

工具の 1 歯はフランク線で囲まれた半平面 `{σ ≤ 0}` に含まれる（凸領域が境界直線の
片側にあることによる）。したがって

* `σ ≥ 0` ⇒ その点は工具の中にない（削られない）— こちら向きは半平面の包含
  だけで済むので、切下げなしの主張は完全に厳密
* `σ < 0` ⇒ 削られる — こちら向きには、点が工具の刃が通る範囲にあることも要る。
  ここでは深さが `0` と切り込み深さ `rackCutDepth` の間にあることまで示す。
  ラック歯の **歯厚方向の広がり**（隣のフランクまでの幅）はモデル化していない
  が、見つかる点は刃の中ほどから距離 `|σ|` の位置にあるので実際の工具でも内部にある
-/

namespace GearMesh2D

open GearProfile RigidTransform RealInnerProductSpace

/-! ## 回転と内積 -/

theorem inner_rotatePoint_left (θ : ℝ) (p q : Point2D) :
    ⟪rotatePoint θ p, q⟫ = ⟪p, rotatePoint (-θ) q⟫ := by
  have hp : p = mkPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp [mkPoint]
  have hq : q = mkPoint (q 0) (q 1) := by ext i; fin_cases i <;> simp [mkPoint]
  rw [hp, hq, rotatePoint_mkPoint, rotatePoint_mkPoint, inner_mkPoint, inner_mkPoint]
  simp [Real.cos_neg, Real.sin_neg]
  ring

/-! ## involute と接線の符号付き距離 -/

/-- **involute 上の点と、パラメータ `t'` での法線方向との内積。**

`involuteNormalDir t'` はパラメータ `t'` の点での接線の法線なので、これは
その接線からの符号付き距離にあたる。 -/
theorem inner_involutePoint_sub_involuteNormalDir (r_b t t' : ℝ) :
    ⟪involutePoint r_b t - involutePoint r_b t', involuteNormalDir t'⟫ =
      r_b * (Real.sin (t - t') - t * Real.cos (t - t') + t') := by
  have hsub : involutePoint r_b t - involutePoint r_b t' =
      mkPoint (r_b * (Real.cos t + t * Real.sin t) - r_b * (Real.cos t' + t' * Real.sin t'))
        (r_b * (Real.sin t - t * Real.cos t) - r_b * (Real.sin t' - t' * Real.cos t')) := by
    unfold involutePoint
    ext i
    fin_cases i <;> simp [mkPoint]
  rw [hsub, involuteNormalDir, inner_mkPoint, Real.sin_sub, Real.cos_sub]
  linear_combination (r_b * t') * Real.sin_sq_add_cos_sq t'

/-! ## 符号付き距離の符号

`sin δ - δ cos δ ≥ 0`（`0 ≤ δ ≤ π`）が鍵。導関数は `δ sin δ ≥ 0`。 -/

theorem sin_sub_mul_cos_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (hπ : δ ≤ Real.pi) :
    0 ≤ Real.sin δ - δ * Real.cos δ := by
  set f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * Real.sin x) x := by
    intro x
    have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun y : ℝ => y * Real.cos y)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id' (𝕜 := ℝ) x).mul (Real.hasDerivAt_cos x)
    have h3 := h1.sub h2
    have heq : x * Real.sin x = Real.cos x - (1 * Real.cos x + x * (-Real.sin x)) := by ring
    rw [hf, heq]
    exact h3
  have hcont : ContinuousOn f (Set.Icc 0 Real.pi) := fun x _ =>
    ((hderiv x).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 Real.pi)) := fun x _ =>
    ((hderiv x).differentiableAt).differentiableWithinAt
  have hnn : ∀ x ∈ interior (Set.Icc 0 Real.pi), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) hcont hdiff hnn
  have hle := hmono (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨h0, hπ⟩) h0
  simp only [hf] at hle
  simpa using hle

/-- **工具が基円の接点より手前で切っている限り（`t' ≥ 0`）、歯面は工具の
材料側に入らない。** すなわち歯面は削られない。 -/
theorem signedDist_nonneg {r_b t t' : ℝ} (hb : 0 ≤ r_b) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hπ : t - t' ≤ Real.pi) :
    0 ≤ r_b * (Real.sin (t - t') - t * Real.cos (t - t') + t') := by
  refine mul_nonneg hb ?_
  rcases le_or_gt t' t with hle | hlt
  · -- `δ = t - t' ≥ 0`: `sin δ - δ cos δ ≥ 0` と `t' (1 - cos δ) ≥ 0`
    have hδ0 : 0 ≤ t - t' := by linarith
    have h1 := sin_sub_mul_cos_nonneg hδ0 hπ
    have h2 : 0 ≤ t' * (1 - Real.cos (t - t')) :=
      mul_nonneg ht' (by linarith [Real.cos_le_one (t - t')])
    nlinarith [h1, h2]
  · -- `ε = t' - t > 0`: `t' - t cos ε ≥ t' - t` と `sin ε ≤ ε`
    have hε : 0 ≤ t' - t := by linarith
    have hsin : Real.sin (t' - t) ≤ t' - t := Real.sin_le hε
    have hcos : Real.cos (t' - t) ≤ 1 := Real.cos_le_one _
    have hneg : Real.sin (t - t') = -Real.sin (t' - t) := by
      rw [show t - t' = -(t' - t) by ring, Real.sin_neg]
    have hcos' : Real.cos (t - t') = Real.cos (t' - t) := by
      rw [show t - t' = -(t' - t) by ring, Real.cos_neg]
    rw [hneg, hcos']
    nlinarith [hsin, hcos, ht]

/-- **工具が基円の接点を越えて切ると（`t' = -s < 0`）、基円のすぐ外側の歯面が
工具の材料側に入る。** すなわち削り取られる。 -/
theorem exists_signedDist_neg {r_b s bnd : ℝ} (hb : 0 < r_b) (hs : 0 < s) (hbnd : 0 < bnd) :
    ∃ t, 0 < t ∧ t < bnd ∧
      r_b * (Real.sin (t - -s) - t * Real.cos (t - -s) + -s) < 0 := by
  have hcont : ContinuousAt
      (fun t : ℝ => r_b * (Real.sin (t - -s) - t * Real.cos (t - -s) + -s)) 0 := by
    fun_prop
  have h0 : r_b * (Real.sin ((0 : ℝ) - -s) - 0 * Real.cos ((0 : ℝ) - -s) + -s) < 0 := by
    rw [show (0 : ℝ) - -s = s by ring]
    nlinarith [Real.sin_lt hs, hb]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      r_b * (Real.sin (t - -s) - t * Real.cos (t - -s) + -s) < 0 :=
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually_lt_const h0
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < bnd :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hbnd)
  obtain ⟨t, hft, hlt, hmem⟩ :=
    (hev.and (hev2.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))).exists
  exact ⟨t, hmem, hlt, hft⟩

/-! ## 工具フランクからの符号付き距離（幾何） -/

/-- 転がり角 `φ` での工具フランク線からの符号付き距離（作用線方向が正）。

工具の材料は負の側、歯車の材料は正の側にある。 -/
noncomputable def flankSignedDist (g : GearProfile) (φ : ℝ) (q : Point2D) : ℝ :=
  ⟪q - rackContactPoint g φ, rackLineOfActionDir g⟫

/-- 転がり角 `φ` における、創成される歯面（involute）のパラメータ `t` の点。 -/
noncomputable def flankPointAt (g : GearProfile) (φ t : ℝ) : Point2D :=
  rotatePoint (φ - involuteFunction g.pressureAngle) (involutePoint (baseRadius g) t)

/-- 接触点は、そのときのパラメータ `t' = tan α - φ` の歯面点。 -/
theorem rackContactPoint_eq_flankPointAt (g : GearProfile) (φ : ℝ) :
    rackContactPoint g φ = flankPointAt g φ (Real.tan g.pressureAngle - φ) := by
  rw [rackContactPoint_eq_rotatePoint_involutePoint, flankPointAt]
  congr 1
  unfold involuteFunction
  ring

/-- 作用線の方向は `involuteNormalDir α`。 -/
theorem rackLineOfActionDir_eq (g : GearProfile) :
    rackLineOfActionDir g = involuteNormalDir g.pressureAngle := rfl

/-- **歯面点と工具フランク線の符号付き距離の閉じた式。** -/
theorem flankSignedDist_flankPointAt (g : GearProfile) (φ t : ℝ) :
    flankSignedDist g φ (flankPointAt g φ t) =
      baseRadius g *
        (Real.sin (t - (Real.tan g.pressureAngle - φ)) -
          t * Real.cos (t - (Real.tan g.pressureAngle - φ)) +
          (Real.tan g.pressureAngle - φ)) := by
  set t' := Real.tan g.pressureAngle - φ with ht'
  set χ := φ - involuteFunction g.pressureAngle with hχ
  have hsub : flankPointAt g φ t - rackContactPoint g φ =
      rotatePoint χ (involutePoint (baseRadius g) t - involutePoint (baseRadius g) t') := by
    rw [rackContactPoint_eq_flankPointAt, flankPointAt, flankPointAt, ← ht', rotatePoint_sub]
  have hdir : rotatePoint (-χ) (rackLineOfActionDir g) = involuteNormalDir t' := by
    rw [rackLineOfActionDir_eq, rotatePoint_involuteNormalDir, hχ, ht']
    unfold involuteFunction
    ring_nf
  rw [flankSignedDist, hsub, inner_rotatePoint_left, hdir,
    inner_involutePoint_sub_involuteNormalDir]

/-! ## 歯面点の深さ -/

/-- **歯面点の深さの閉じた式。** -/
theorem rackDepth_flankPointAt (g : GearProfile) (φ t : ℝ) :
    rackDepth g (flankPointAt g φ t) =
      pitchRadius g - baseRadius g *
        (Real.cos (φ - involuteFunction g.pressureAngle + t) +
          t * Real.sin (φ - involuteFunction g.pressureAngle + t)) := by
  set χ := φ - involuteFunction g.pressureAngle with hχ
  have hinv : involutePoint (baseRadius g) t =
      mkPoint (baseRadius g * (Real.cos t + t * Real.sin t))
        (baseRadius g * (Real.sin t - t * Real.cos t)) := rfl
  rw [rackDepth, flankPointAt, ← hχ, hinv, rotatePoint_mkPoint]
  simp only [mkPoint]
  rw [Real.cos_add, Real.sin_add]
  simp
  ring

/-- 干渉点の深さは `r_p - r_b cos α`。 -/
theorem interferenceDepth_eq_sub (g : GearProfile) :
    interferenceDepth g = pitchRadius g - baseRadius g * Real.cos g.pressureAngle := by
  unfold interferenceDepth baseRadius
  linear_combination (pitchRadius g) * Real.sin_sq_add_cos_sq g.pressureAngle

/-- 基円はピッチ円より真に内側（`0 < α < π/2` なので `cos α < 1`）。 -/
theorem baseRadius_lt_pitchRadius (g : GearProfile) :
    baseRadius g < pitchRadius g := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hp : 0 < pitchRadius g := by
    unfold baseRadius at hb; nlinarith [hb, hcos]
  have hlt : Real.cos g.pressureAngle < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := g.pressureAngle) le_rfl
      (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos]) g.pressureAngle_pos
    simpa using this
  unfold baseRadius
  nlinarith [hp, hlt]

/-! ## 主定理 -/

/-- **切下げがなければ、工具は歯面を削らない。**

工具が切っている間（`t' = tan α - φ ≥ 0`、すなわち接触が基円の接点より手前）、
歯面のどの点も工具の材料側（負の側）に入らない。 -/
theorem flankSignedDist_nonneg_of_noUndercut (g : GearProfile) (φ t : ℝ)
    (ht : 0 ≤ t) (ht' : 0 ≤ Real.tan g.pressureAngle - φ)
    (hπ : t - (Real.tan g.pressureAngle - φ) ≤ Real.pi) :
    0 ≤ flankSignedDist g φ (flankPointAt g φ t) := by
  rw [flankSignedDist_flankPointAt]
  exact signedDist_nonneg (baseRadius_pos g).le ht ht' hπ

/-- **切下げがなければ、工具が切っている間ずっと歯面は削られない。**

工具がまだ切っている転がり角（接触点の深さが切り込み深さ以内）では、
切下げがなければ接触は基円の接点より手前にあり、歯面のどの点も
工具の材料側に入らない。 -/
theorem flankSignedDist_nonneg_of_noUndercut_of_cutting (g : GearProfile) (φ t : ℝ)
    (hu : NoUndercut g)
    (hcut : rackDepth g (rackContactPoint g φ) ≤ rackCutDepth g)
    (ht : 0 ≤ t) (hπ : t - (Real.tan g.pressureAngle - φ) ≤ Real.pi) :
    0 ≤ flankSignedDist g φ (flankPointAt g φ t) := by
  have hb := baseRadius_pos g
  have hsin := sin_pressureAngle_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  -- 切っている条件から `r_b φ ≤ rackCutDistance`
  have hdepth : rackCutDistance g * Real.sin g.pressureAngle = rackCutDepth g := by
    rw [← rackDepth_rackLineOfActionPoint g (rackCutDistance g)]
    exact rackDepth_rackCutDistance g
  rw [rackContactPoint, rackDepth_rackLineOfActionPoint] at hcut
  have hle : baseRadius g * φ ≤ rackCutDistance g := by
    nlinarith [hcut, hdepth, hsin]
  -- 切下げなしから `rackCutDistance ≤ r_b tan α`
  have hint : interferenceDistance g = baseRadius g * Real.tan g.pressureAngle := by
    unfold interferenceDistance baseRadius
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hu' := (noUndercut_iff_distance_le g).mp hu
  rw [hint] at hu'
  have hφ : φ ≤ Real.tan g.pressureAngle := by
    have : baseRadius g * φ ≤ baseRadius g * Real.tan g.pressureAngle := le_trans hle hu'
    exact le_of_mul_le_mul_left this (baseRadius_pos g)
  exact flankSignedDist_nonneg_of_noUndercut g φ t ht (by linarith) hπ

/-- 工具が基円の接点を越えて切るのは、切下げが起きるときに限る。 -/
theorem tan_lt_rackCutDistance_div_baseRadius_iff (g : GearProfile) :
    ¬ NoUndercut g ↔
      Real.tan g.pressureAngle < rackCutDistance g / baseRadius g := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hint : interferenceDistance g = baseRadius g * Real.tan g.pressureAngle := by
    unfold interferenceDistance baseRadius
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [noUndercut_iff_distance_le, not_le, lt_div_iff₀ hb, hint]
  constructor <;> intro h <;> nlinarith [h, hb]

/-- **切下げが起きるなら、工具は基円のすぐ外側の歯面を実際に削り取る。**

工具がまだ切っている転がり角 `φ`（接触点の深さが切り込み深さ以内）で、
基円より外側の歯面点（`t > 0`）が

* 工具の切り込み深さの範囲内（深さが `0` と `rackCutDepth` の間）にあり、
* 工具の材料側（符号付き距離が負）に入る

ことを示す。つまりその歯面点は工具に削り取られる。 -/
theorem exists_removed_flankPoint_of_undercut (g : GearProfile)
    (h : ¬ NoUndercut g) :
    ∃ φ t : ℝ, rackDepth g (rackContactPoint g φ) ≤ rackCutDepth g ∧ 0 < t ∧
      0 < rackDepth g (flankPointAt g φ t) ∧
      rackDepth g (flankPointAt g φ t) < rackCutDepth g ∧
      flankSignedDist g φ (flankPointAt g φ t) < 0 := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hsin := sin_pressureAngle_pos g
  have hsin1 : Real.sin g.pressureAngle ≤ 1 := Real.sin_le_one _
  have hpb := baseRadius_lt_pitchRadius g
  have hid : interferenceDepth g < rackCutDepth g := by
    unfold NoUndercut at h
    linarith [not_le.mp h]
  set Δ := rackCutDepth g - interferenceDepth g with hΔ
  have hΔpos : 0 < Δ := by rw [hΔ]; linarith
  set s := Δ / (2 * baseRadius g) with hsdef
  have hspos : 0 < s := by rw [hsdef]; positivity
  have hsbound : baseRadius g * s = Δ / 2 := by
    rw [hsdef]; field_simp
  set φ := Real.tan g.pressureAngle + s with hφ
  -- 接触点の深さ
  have hkey : baseRadius g * Real.tan g.pressureAngle * Real.sin g.pressureAngle =
      interferenceDepth g := by
    unfold interferenceDepth baseRadius
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hcontact : rackDepth g (rackContactPoint g φ) =
      interferenceDepth g + baseRadius g * s * Real.sin g.pressureAngle := by
    rw [rackContactPoint, rackDepth_rackLineOfActionPoint, hφ]
    linear_combination hkey
  -- 歯面点の深さの評価
  have harg : ∀ t : ℝ, φ - involuteFunction g.pressureAngle + t = g.pressureAngle + s + t := by
    intro t
    rw [hφ]
    unfold involuteFunction
    ring
  have hdepth : ∀ t : ℝ, rackDepth g (flankPointAt g φ t) =
      pitchRadius g - baseRadius g *
        (Real.cos (g.pressureAngle + s + t) + t * Real.sin (g.pressureAngle + s + t)) := by
    intro t
    rw [rackDepth_flankPointAt, harg t]
  have hlip : ∀ t : ℝ, 0 ≤ t → Real.cos g.pressureAngle - (s + t) ≤
      Real.cos (g.pressureAngle + s + t) := by
    intro t ht
    have hab := Real.abs_cos_sub_cos_le (g.pressureAngle + s + t) g.pressureAngle
    rw [show g.pressureAngle + s + t - g.pressureAngle = s + t by ring] at hab
    have h1 := (abs_le.mp hab).1
    have h2 : |s + t| = s + t := abs_of_nonneg (by linarith [hspos])
    rw [h2] at h1
    linarith
  -- `t` の上界
  set bnd := min (Δ / (4 * baseRadius g)) ((pitchRadius g - baseRadius g) / (2 * baseRadius g))
    with hbnddef
  have hbnd : 0 < bnd := lt_min (by positivity) (by positivity)
  obtain ⟨t, htpos, htlt, hneg⟩ := exists_signedDist_neg hb hspos hbnd
  have ht1 : t < Δ / (4 * baseRadius g) := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht2 : t < (pitchRadius g - baseRadius g) / (2 * baseRadius g) :=
    lt_of_lt_of_le htlt (min_le_right _ _)
  have ht1' : baseRadius g * t < Δ / 4 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4 * baseRadius g)] at ht1
    linarith
  have ht2' : baseRadius g * t < (pitchRadius g - baseRadius g) / 2 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * baseRadius g)] at ht2
    linarith
  refine ⟨φ, t, ?_, htpos, ?_, ?_, ?_⟩
  · -- 接触点の深さは切り込み深さ以内
    rw [hcontact]
    nlinarith [hsbound, hsin1, hsin, hb, hspos, hΔpos]
  · -- 歯面点の深さは正
    rw [hdepth t]
    have h1 : Real.cos (g.pressureAngle + s + t) ≤ 1 := Real.cos_le_one _
    have h2 : t * Real.sin (g.pressureAngle + s + t) ≤ t := by
      nlinarith [Real.sin_le_one (g.pressureAngle + s + t), htpos.le]
    nlinarith [h1, h2, hb, ht2']
  · -- 歯面点の深さは切り込み深さ未満
    rw [hdepth t, interferenceDepth_eq_sub] at *
    have h2 : t * Real.sin (g.pressureAngle + s + t) ≥ -t := by
      nlinarith [Real.neg_one_le_sin (g.pressureAngle + s + t), htpos.le]
    nlinarith [hlip t htpos.le, h2, hb, hsbound, ht1', hΔ]
  · -- 符号付き距離は負
    rw [flankSignedDist_flankPointAt]
    have hts : Real.tan g.pressureAngle - φ = -s := by rw [hφ]; ring
    rw [hts]
    exact hneg

end GearMesh2D
