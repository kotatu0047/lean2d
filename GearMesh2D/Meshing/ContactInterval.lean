import GearMesh2D.Geometry.PitchCrossing
import GearMesh2D.Meshing.LineOfAction

/-!
# 接触区間の端点は歯先円と作用線の交点

`Meshing/LineOfAction.lean` はかみあい長さが、両フランクのパラメータ域
`t ∈ [0, t_max]` が作用線上で覆う区間の共通部分の長さであることを示した
（`lengthOfAction_eq_contactInterval_length`）。しかし「その区間の端が
歯先円と作用線の交点である」ことは未証明のままだった。ここではそれを与える。

## 筋道

作用線上、基円の接点 `F₁` から距離 `s` の点を `lineOfActionPoint r_b α_w s` と
書く。`F₁` は中心から作用線への垂線の足なので、三平方の定理から

* 中心 1 からの距離は `√(r_b1² + s²)`
* 中心 2 からの距離は `√(r_b2² + (a sin α_w - s)²)`

になる。どちらも `s` の単調関数なので、歯先円の内側にある条件がそのまま
区間の条件になり、

`flankRange₁ = {s ≥ 0 | 中心 1 からの距離 ≤ r_a1}`
`flankRange₂ = {s ≤ a sin α_w | 中心 2 からの距離 ≤ r_a2}`

が得られる。とくに区間の端 `s = √(r_a² - r_b²) = approachLength` は
**歯先円と作用線の交点そのもの** である。

さらに、接触点を閉曲線歯廓 `closedToothCurve` のパラメータに翻訳する。
右フランクの involute 区間は `u ∈ (1/5, 1]` を `t = ((u - 1/5)/(4/5)) t_max` と
走るので、接触パラメータ `t` は歯廓パラメータ `rightFlankParam g t` に対応し、
区間の上端 `t = t_max` はちょうど歯廓の歯先 `u = 1` である。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-! ## 作用線上の点 -/

/-- 作用線上、基円の接点 `F₁` から測って位置 `s` にある点。 -/
noncomputable def lineOfActionPoint (r₁ αw s : ℝ) : Point2D :=
  lineOfActionFoot₁ r₁ αw + s • lineOfActionDir αw

theorem lineOfActionPoint_mem (r₁ αw s : ℝ) :
    lineOfActionPoint r₁ αw s ∈ lineOfAction r₁ αw := ⟨s, rfl⟩

/-- 接触点は作用線上の `contactPos` の位置の点。 -/
theorem contactPoint_eq_lineOfActionPoint (r₁ αw θ : ℝ) :
    contactPoint r₁ αw θ = lineOfActionPoint r₁ αw (contactPos r₁ αw θ) :=
  contactPoint_eq r₁ αw θ

/-- 歯車 2 側の接触点も作用線上の点。 -/
theorem contactPoint₂_eq_lineOfActionPoint (r₁ r₂ a αw θ₂ : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    contactPoint₂ (mkPoint a 0) r₂ αw θ₂ =
      lineOfActionPoint r₁ αw (contactPos₂ r₂ a αw θ₂) :=
  contactPoint₂_eq r₁ r₂ a αw θ₂ hcos

/-- 作用線上の点の直交座標。 -/
theorem lineOfActionPoint_eq (r₁ αw s : ℝ) :
    lineOfActionPoint r₁ αw s =
      mkPoint (r₁ * Real.cos αw + s * Real.sin αw) (-(r₁ * Real.sin αw) + s * Real.cos αw) := by
  unfold lineOfActionPoint lineOfActionFoot₁ lineOfActionDir involuteNormalFoot
    involuteNormalDir circularArcPoint
  ext i
  fin_cases i <;> simp [mkPoint, Real.cos_neg, Real.sin_neg]

/-- **中心 1 から作用線上の点までの距離は `√(r_b² + s²)`。**

`F₁` が垂線の足であることによる三平方の定理。 -/
theorem dist_lineOfActionPoint_origin (r₁ αw s : ℝ) :
    dist2D (lineOfActionPoint r₁ αw s) origin = Real.sqrt (r₁ ^ 2 + s ^ 2) := by
  rw [dist2D_origin, lineOfActionPoint_eq, norm_mkPoint]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq αw]

/-- **中心 2 から作用線上の点までの距離は `√(r_b2² + (a sin α_w - s)²)`。** -/
theorem dist_lineOfActionPoint_center₂ (r₁ r₂ a αw s : ℝ)
    (hcos : a * Real.cos αw = r₁ + r₂) :
    dist2D (lineOfActionPoint r₁ αw s) (mkPoint a 0) =
      Real.sqrt (r₂ ^ 2 + (a * Real.sin αw - s) ^ 2) := by
  have hsub : lineOfActionPoint r₁ αw s - mkPoint a 0 =
      mkPoint (r₁ * Real.cos αw + s * Real.sin αw - a)
        (-(r₁ * Real.sin αw) + s * Real.cos αw) := by
    rw [lineOfActionPoint_eq]
    ext i
    fin_cases i <;> simp [mkPoint]
  rw [dist2D, dist_eq_norm, hsub, norm_mkPoint]
  congr 1
  linear_combination (a * Real.cos αw - r₁ + r₂) * hcos +
    (r₁ ^ 2 + s ^ 2 - a ^ 2) * Real.sin_sq_add_cos_sq αw

/-! ## 歯先円との交点 -/

/-- **作用線が歯先円と交わるのはちょうど `s = √(r_a² - r_b²) = approachLength g`。**

`Meshing/ContactRatio.lean` の `approachLength` が「歯先円と作用線の交点までの
距離」であることの証明。 -/
theorem dist_lineOfActionPoint_eq_addendumRadius_iff (g : GearProfile) (αw s : ℝ)
    (hb : 0 < baseRadius g) (hab : baseRadius g ≤ addendumRadius g) (hs : 0 ≤ s) :
    dist2D (lineOfActionPoint (baseRadius g) αw s) origin = addendumRadius g ↔
      s = approachLength g := by
  have hra : 0 ≤ addendumRadius g := le_trans hb.le hab
  have hdiff : 0 ≤ addendumRadius g ^ 2 - baseRadius g ^ 2 := by nlinarith
  rw [dist_lineOfActionPoint_origin, show addendumRadius g = Real.sqrt (addendumRadius g ^ 2) from
    (Real.sqrt_sq hra).symm, Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro h
    rw [approachLength, show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs).symm]
    congr 1
    linarith
  · intro h
    rw [h, approachLength, Real.sq_sqrt hdiff]
    ring

/-- 歯先円と作用線の交点は `s = approachLength g` の位置にある。 -/
theorem dist_lineOfActionPoint_approachLength (g : GearProfile) (αw : ℝ)
    (hb : 0 < baseRadius g) (hab : baseRadius g ≤ addendumRadius g) :
    dist2D (lineOfActionPoint (baseRadius g) αw (approachLength g)) origin =
      addendumRadius g :=
  (dist_lineOfActionPoint_eq_addendumRadius_iff g αw _ hb hab (approachLength_nonneg g)).mpr rfl

/-- 区間の下端 `s = 0` は基円との接点。 -/
theorem dist_lineOfActionPoint_zero (r₁ αw : ℝ) (hr : 0 ≤ r₁) :
    dist2D (lineOfActionPoint r₁ αw 0) origin = r₁ := by
  rw [dist_lineOfActionPoint_origin]
  simp [Real.sqrt_sq hr]

/-- **歯車 1 のフランクが覆う区間は、作用線のうち歯先円の内側にある部分そのもの。**

`flankRange₁` の定義（`[0, √(r_a²-r_b²)]`）が幾何的に何を意味するかの特定。 -/
theorem flankRange₁_eq_setOf (g : GearProfile) (αw : ℝ)
    (hb : 0 < baseRadius g) (hab : baseRadius g ≤ addendumRadius g) :
    flankRange₁ g =
      {s : ℝ | 0 ≤ s ∧ dist2D (lineOfActionPoint (baseRadius g) αw s) origin ≤
        addendumRadius g} := by
  have hra : 0 ≤ addendumRadius g := le_trans hb.le hab
  have hdiff : 0 ≤ addendumRadius g ^ 2 - baseRadius g ^ 2 := by nlinarith
  ext s
  simp only [flankRange₁, Set.mem_Icc, Set.mem_ofPred_eq, dist_lineOfActionPoint_origin,
    Real.sqrt_le_left hra]
  constructor
  · rintro ⟨hs0, hs1⟩
    refine ⟨hs0, ?_⟩
    have : s ^ 2 ≤ addendumRadius g ^ 2 - baseRadius g ^ 2 := by
      rw [approachLength] at hs1
      nlinarith [Real.sq_sqrt hdiff, Real.sqrt_nonneg (addendumRadius g ^ 2 - baseRadius g ^ 2)]
    linarith
  · rintro ⟨hs0, hs1⟩
    refine ⟨hs0, ?_⟩
    rw [approachLength, Real.le_sqrt hs0 hdiff]
    linarith

/-- **歯車 2 のフランクが覆う区間も、作用線のうち相手の歯先円の内側にある部分。** -/
theorem flankRange₂_eq_setOf (g₂ : GearProfile) (r₁ a αw : ℝ)
    (hb : 0 < baseRadius g₂) (hab : baseRadius g₂ ≤ addendumRadius g₂)
    (hcos : a * Real.cos αw = r₁ + baseRadius g₂) :
    flankRange₂ g₂ a αw =
      {s : ℝ | s ≤ a * Real.sin αw ∧
        dist2D (lineOfActionPoint r₁ αw s) (mkPoint a 0) ≤ addendumRadius g₂} := by
  have hra : 0 ≤ addendumRadius g₂ := le_trans hb.le hab
  have hdiff : 0 ≤ addendumRadius g₂ ^ 2 - baseRadius g₂ ^ 2 := by nlinarith
  ext s
  simp only [flankRange₂, Set.mem_Icc, Set.mem_ofPred_eq,
    dist_lineOfActionPoint_center₂ r₁ (baseRadius g₂) a αw s hcos, Real.sqrt_le_left hra]
  constructor
  · rintro ⟨hs0, hs1⟩
    refine ⟨hs1, ?_⟩
    have hle : a * Real.sin αw - s ≤ approachLength g₂ := by linarith
    have h0 : 0 ≤ a * Real.sin αw - s := by linarith
    have : (a * Real.sin αw - s) ^ 2 ≤ addendumRadius g₂ ^ 2 - baseRadius g₂ ^ 2 := by
      rw [approachLength] at hle
      nlinarith [Real.sq_sqrt hdiff, Real.sqrt_nonneg (addendumRadius g₂ ^ 2 - baseRadius g₂ ^ 2)]
    linarith
  · rintro ⟨hs0, hs1⟩
    refine ⟨?_, hs0⟩
    have h0 : 0 ≤ a * Real.sin αw - s := by linarith
    have : a * Real.sin αw - s ≤ approachLength g₂ := by
      rw [approachLength, ← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith

/-- **かみあい区間は、作用線のうち両方の歯先円の内側にある部分。**

`lengthOfAction_eq_contactInterval_length` と合わせて、かみあい長さが
「作用線が両歯先円で切り取られる線分の長さ」であることが確定する。 -/
theorem flankRange_inter_eq_setOf (g₁ g₂ : GearProfile) (a αw : ℝ)
    (hb₁ : 0 < baseRadius g₁) (hab₁ : baseRadius g₁ ≤ addendumRadius g₁)
    (hb₂ : 0 < baseRadius g₂) (hab₂ : baseRadius g₂ ≤ addendumRadius g₂)
    (hcos : a * Real.cos αw = baseRadius g₁ + baseRadius g₂) :
    flankRange₁ g₁ ∩ flankRange₂ g₂ a αw =
      {s : ℝ | 0 ≤ s ∧ s ≤ a * Real.sin αw ∧
        dist2D (lineOfActionPoint (baseRadius g₁) αw s) origin ≤ addendumRadius g₁ ∧
        dist2D (lineOfActionPoint (baseRadius g₁) αw s) (mkPoint a 0) ≤ addendumRadius g₂} := by
  rw [flankRange₁_eq_setOf g₁ αw hb₁ hab₁,
    flankRange₂_eq_setOf g₂ (baseRadius g₁) a αw hb₂ hab₂ hcos]
  ext s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-! ## 接触パラメータと区間の端 -/

/-- 接触位置が区間の上端に達するのは、フランクのパラメータが上限 `t_max` のとき。 -/
theorem contactPos_eq_approachLength_iff (g : GearProfile) (αw θ : ℝ) (hb : 0 < baseRadius g) :
    contactPos (baseRadius g) αw θ = approachLength g ↔ contactParam αw θ = involuteTMax g := by
  rw [contactPos_eq_mul, approachLength_eq_baseRadius_mul_involuteTMax g hb]
  exact ⟨fun h => mul_left_cancel₀ hb.ne' h, fun h => by rw [h]⟩

/-- 歯車 2 側も同様に、区間の下端はパラメータの上限に対応する。 -/
theorem contactPos₂_eq_sub_approachLength_iff (g : GearProfile) (a αw θ₂ : ℝ)
    (hb : 0 < baseRadius g) :
    contactPos₂ (baseRadius g) a αw θ₂ = a * Real.sin αw - approachLength g ↔
      contactParam₂ αw θ₂ = involuteTMax g := by
  rw [contactPos₂_eq_sub, approachLength_eq_baseRadius_mul_involuteTMax g hb]
  constructor
  · intro h
    exact mul_left_cancel₀ hb.ne' (by linarith)
  · intro h
    rw [h]

/-- **接触点が歯先円上にあること ⟺ 接触位置が区間の端にあること。** -/
theorem dist_contactPoint_eq_addendumRadius_iff (g : GearProfile) (αw θ : ℝ)
    (hb : 0 < baseRadius g) (hab : baseRadius g ≤ addendumRadius g)
    (ht : 0 ≤ contactParam αw θ) :
    dist2D (contactPoint (baseRadius g) αw θ) origin = addendumRadius g ↔
      contactParam αw θ = involuteTMax g := by
  have hs : 0 ≤ contactPos (baseRadius g) αw θ := by
    rw [contactPos_eq_mul]; positivity
  rw [contactPoint_eq_lineOfActionPoint,
    dist_lineOfActionPoint_eq_addendumRadius_iff g αw _ hb hab hs,
    contactPos_eq_approachLength_iff g αw θ hb]

/-! ## 閉曲線歯廓のパラメータとの対応

右フランクは `u ∈ (1/5, 1]` で involute 区間を `t = ((u - 1/5)/(4/5)) t_max` と
走る。したがって接触パラメータ `t` は歯廓パラメータ `rightFlankParam g t` に
対応し、区間の上端 `t = t_max` は歯廓の歯先 `u = 1` に一致する。 -/

/-- involute パラメータ `t` に対応する閉曲線歯廓（右フランク）のパラメータ。 -/
noncomputable def rightFlankParam (g : GearProfile) (t : ℝ) : ℝ :=
  1 / 5 + 4 / 5 * (t / involuteTMax g)

/-- ピッチ円の交点パラメータはその特別な場合。 -/
theorem rightFlankPitchParam_eq (g : GearProfile) :
    rightFlankPitchParam g = rightFlankParam g (Real.tan g.pressureAngle) := rfl

/-- **歯先はちょうど歯廓パラメータ `u = 1`。** -/
theorem rightFlankParam_involuteTMax (g : GearProfile) (htm : 0 < involuteTMax g) :
    rightFlankParam g (involuteTMax g) = 1 := by
  unfold rightFlankParam
  field_simp
  norm_num

/-- 基円上の点は歯廓パラメータ `u = 1/5`。 -/
theorem rightFlankParam_zero (g : GearProfile) : rightFlankParam g 0 = 1 / 5 := by
  unfold rightFlankParam
  simp

/-- 歯廓パラメータ `rightFlankParam g t` の点は、鏡像 involute を半歯角だけ回した点。 -/
theorem rightFlankγ_rightFlankParam (g : GearProfile) (t : ℝ)
    (htm : 0 < involuteTMax g) (ht : 0 < t) :
    g.rightFlankγ (rightFlankParam g t) =
      rotatePoint (toothHalfAngle g) (mirrorInvolutePoint (baseRadius g) t) := by
  have hq : 0 < t / involuteTMax g := div_pos ht htm
  have hnot : ¬ rightFlankParam g t ≤ 1 / 5 := by
    unfold rightFlankParam; linarith
  have hparam : (rightFlankParam g t - 1 / 5) / (4 / 5) * involuteTMax g = t := by
    unfold rightFlankParam
    field_simp
    ring
  simp only [rightFlankγ]
  rw [ite_eq_right hnot, hparam]

/-- **接触点は、歯廓の右フランク上の点を回転させたもの。**

接触パラメータ `t` の接触点は、歯廓パラメータ `rightFlankParam g t` の点を
`θ - ψ` だけ回した位置にある。 -/
theorem contactPoint_eq_rotate_rightFlank (g : GearProfile) (αw θ : ℝ)
    (htm : 0 < involuteTMax g) (ht : 0 < contactParam αw θ) :
    contactPoint (baseRadius g) αw θ =
      rotatePoint (θ - toothHalfAngle g)
        (g.rightFlankγ (rightFlankParam g (contactParam αw θ))) := by
  rw [rightFlankγ_rightFlankParam g _ htm ht, rotatePoint_rotatePoint, sub_add_cancel]
  rfl

/-- **かみあい区間の上端は歯廓の歯先（`u = 1`）であり、そこは歯先円と作用線の交点。**

残っていた「接触区間の端が歯先円と作用線の交点であることを閉曲線歯廓の
パラメータで特定する」課題への解答。 -/
theorem contactPoint_tip (g : GearProfile) (αw θ : ℝ)
    (hb : 0 < baseRadius g) (hab : baseRadius g ≤ addendumRadius g)
    (htm : 0 < involuteTMax g) (htip : contactParam αw θ = involuteTMax g) :
    contactPoint (baseRadius g) αw θ =
        rotatePoint (θ - toothHalfAngle g) (g.rightFlankγ 1) ∧
      contactPos (baseRadius g) αw θ = approachLength g ∧
      dist2D (contactPoint (baseRadius g) αw θ) origin = addendumRadius g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contactPoint_eq_rotate_rightFlank g αw θ htm (by rw [htip]; exact htm), htip,
      rightFlankParam_involuteTMax g htm]
  · exact (contactPos_eq_approachLength_iff g αw θ hb).mpr htip
  · exact (dist_contactPoint_eq_addendumRadius_iff g αw θ hb hab (by rw [htip]; exact htm.le)).mpr
      htip

/-- **かみあい区間の下端（歯車 1 側）は歯廓の基円端（`u = 1/5`）で、基円との接点。** -/
theorem contactPoint_base (g : GearProfile) (αw θ : ℝ) (hb : 0 < baseRadius g)
    (hbase : contactParam αw θ = 0) :
    contactPoint (baseRadius g) αw θ =
        rotatePoint (θ - toothHalfAngle g) (g.rightFlankγ (1 / 5)) ∧
      contactPos (baseRadius g) αw θ = 0 ∧
      dist2D (contactPoint (baseRadius g) αw θ) origin = baseRadius g := by
  have hmirror : mirrorInvolutePoint (baseRadius g) 0 = involutePoint (baseRadius g) 0 := by
    unfold mirrorInvolutePoint
    ext i
    fin_cases i <;> simp [involutePoint, mkPoint]
  refine ⟨?_, ?_, ?_⟩
  · unfold contactPoint
    rw [hbase, hmirror, right_flank_radial_involute_join, rotatePoint_rotatePoint,
      sub_add_cancel]
  · rw [contactPos_eq_mul, hbase, mul_zero]
  · rw [contactPoint_eq_lineOfActionPoint, contactPos_eq_mul, hbase, mul_zero,
      dist_lineOfActionPoint_zero _ _ hb.le]

/-- **接触位置が一致すれば、両歯車の接触点は同一の点。**

`Meshing/LineOfAction.lean` の `contact_iff` が「接触」と呼んでいた条件が、
実際に 2 つの歯面が同じ点で接することを意味する、という確認。 -/
theorem contactPoint_eq_contactPoint₂ (g₁ g₂ : GearProfile) (a αw θ₁ θ₂ : ℝ)
    (hcos : a * Real.cos αw = baseRadius g₁ + baseRadius g₂)
    (h : contactPos (baseRadius g₁) αw θ₁ = contactPos₂ (baseRadius g₂) a αw θ₂) :
    contactPoint (baseRadius g₁) αw θ₁ =
      contactPoint₂ (mkPoint a 0) (baseRadius g₂) αw θ₂ := by
  rw [contactPoint_eq, contactPoint₂_eq (baseRadius g₁) (baseRadius g₂) a αw θ₂ hcos, h]

/-! ## 区間モデルの根拠

`Meshing/ContactRatio.lean` は歯 `k` の接触区間を `[k p_b, k p_b + L_a]` と
**仮定** していた。ここではそれが、幾何から定まる接触区間
`flankRange₁ ∩ flankRange₂` を基礎円ピッチの `k` 倍だけ平行移動したもので
あることを示す。接触点が回転角に比例して動くこと（`contactPos_sub`）と、
1 歯分の回転で基礎円ピッチだけ進むこと（`contactPos_add_toothPitchAngle`）と
合わせて、区間モデルは involute の幾何から導かれたことになる。 -/

/-- `ContactRatio.lean` の `contactPointParam` は、作用線上の接触位置から
定数 `r_b α_w` を引いたもの。原点の取り方だけが違う。 -/
theorem contactPointParam_eq_contactPos_sub (g : GearProfile) (αw θ : ℝ) :
    contactPointParam g θ = contactPos (baseRadius g) αw θ - baseRadius g * αw := by
  unfold contactPointParam contactPos
  ring

/-- **歯 `k` の接触区間は、幾何から定まる接触区間を `k p_b` 平行移動したもの。** -/
theorem contactInterval_eq_image (g₁ g₂ : GearProfile) (a αw : ℝ) (k : ℤ)
    (h₁ : approachLength g₁ ≤ a * Real.sin αw)
    (h₂ : approachLength g₂ ≤ a * Real.sin αw) :
    contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) k =
      (fun s => s + ((k : ℝ) * basePitch g₁ - (a * Real.sin αw - approachLength g₂))) ''
        (flankRange₁ g₁ ∩ flankRange₂ g₂ a αw) := by
  rw [flankRange_inter, min_eq_left h₁,
    max_eq_right (by linarith : (0 : ℝ) ≤ a * Real.sin αw - approachLength g₂),
    Set.image_add_const_Icc]
  unfold contactInterval lengthOfAction
  congr 1 <;> ring

end GearMesh2D
