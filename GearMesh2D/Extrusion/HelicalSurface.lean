import GearMesh2D.Extrusion.ContactLine
import GearMesh2D.Meshing.UndercutRemoval

/-!
# はすば歯面を 3D 曲面として扱う

これまで 3D は「2D 断面の押し出し」として扱ってきた。ここでは歯面そのものを
2 変数（involute のパラメータ `t` と高さ `z`）の **曲面** として定義し、
接ベクトル・法線を微分から求める。

## 内容

はすば歯面（ねじれ率 `k`）を

`S(t, z) = (R(k z) γ(t), z)`（`γ` は基円半径 `r_b` の involute、`R` は回転）

と定義すると、

* `∂S/∂t = (R(k z) γ'(t), 0)`、`∂S/∂z = (k · R(k z) γ(t)^⊥, 1)`
* **法線は `n = (R(k z) n_inv(t), -k r_b)`**（`n_inv` は involute の 2D 法線）
  — 横断面成分は involute の法線（＝作用線の方向）、軸方向成分は `-k r_b`。
  傾きの比 `k r_b = cos α tan β = tan β_b` は基礎円筒上のねじれ角
* **接触線上（`t + θ + k z` が一定）では、固定座標系で見た法線が同一のベクトル**
  になる（3D の共役作用／作用平面が固定平面であること）

平歯車（`k = 0`）では法線は横断面の involute 法線そのもの、すなわち作用線の方向。
-/

namespace GearMesh2D

open GearProfile RigidTransform RealInnerProductSpace

/-! ## 3D の補助 -/

theorem inner_mkPoint3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪mkPoint3 x₁ y₁ z₁, mkPoint3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [mkPoint3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

@[simp] theorem mkPoint3_apply_zero (x y z : ℝ) : (mkPoint3 x y z) 0 = x := by simp [mkPoint3]
@[simp] theorem mkPoint3_apply_one (x y z : ℝ) : (mkPoint3 x y z) 1 = y := by simp [mkPoint3]
@[simp] theorem mkPoint3_apply_two (x y z : ℝ) : (mkPoint3 x y z) 2 = z := by simp [mkPoint3]

@[simp] theorem mkPoint_apply_zero' (x y : ℝ) : (mkPoint x y) 0 = x := by simp [mkPoint]
@[simp] theorem mkPoint_apply_one' (x y : ℝ) : (mkPoint x y) 1 = y := by simp [mkPoint]

theorem inner_point2D (p q : Point2D) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 押し出した 2 つのベクトルの内積。 -/
theorem inner_extrude (p q : Point2D) (a b : ℝ) :
    ⟪extrude p a, extrude q b⟫ = ⟪p, q⟫ + a * b := by
  unfold extrude
  rw [inner_mkPoint3, inner_point2D]

@[simp] theorem extrude_apply_zero (p : Point2D) (z : ℝ) : (extrude p z) 0 = p 0 := rfl
@[simp] theorem extrude_apply_one (p : Point2D) (z : ℝ) : (extrude p z) 1 = p 1 := rfl
@[simp] theorem extrude_apply_two (p : Point2D) (z : ℝ) : (extrude p z) 2 = z := rfl

/-- 2D の 90° 回転 `p^⊥ = (-p_y, p_x)`。 -/
noncomputable def perpPoint (p : Point2D) : Point2D := mkPoint (-(p 1)) (p 0)

theorem rotatePoint_zero_point (p : Point2D) : rotatePoint 0 p = p := by
  unfold rotatePoint RigidTransform.rotation RigidTransform.apply RigidTransform.origin
  ext i
  fin_cases i <;> simp [mkPoint]

/-- 回転は内積を保つ。 -/
theorem inner_rotatePoint_rotatePoint (θ : ℝ) (p q : Point2D) :
    ⟪rotatePoint θ p, rotatePoint θ q⟫ = ⟪p, q⟫ := by
  rw [inner_rotatePoint_left, rotatePoint_rotatePoint, neg_add_cancel, rotatePoint_zero_point]

/-- 回転と 90° 回転は交換する。 -/
theorem rotatePoint_perpPoint (θ : ℝ) (p : Point2D) :
    rotatePoint θ (perpPoint p) = perpPoint (rotatePoint θ p) := by
  have hp : p = mkPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp [mkPoint]
  rw [hp]
  unfold perpPoint
  rw [rotatePoint_mkPoint, rotatePoint_mkPoint]
  ext i
  fin_cases i <;> simp [mkPoint] <;> ring

/-- **involute の法線と、位置ベクトルの 90° 回転との内積は `r_b`。**

`⟪n_inv(t), γ(t)^⊥⟫ = r_b`（巻き出した糸が常に基円に接することの内積版）。 -/
theorem inner_involuteNormalDir_perp_involutePoint (r_b t : ℝ) :
    ⟪involuteNormalDir t, perpPoint (involutePoint r_b t)⟫ = r_b := by
  unfold involuteNormalDir perpPoint involutePoint
  rw [inner_mkPoint]
  simp [mkPoint]
  linear_combination r_b * Real.sin_sq_add_cos_sq t

/-! ## はすば歯面 -/

/-- はすば歯面（ねじれ率 `k`）: `S(t, z) = (R(k z) γ(t), z)`。 -/
noncomputable def helicalFlankSurface (g : GearProfile) (k t z : ℝ) : Point3D :=
  extrude (rotatePoint (k * z) (involutePoint (baseRadius g) t)) z

/-- `t` 方向の接ベクトル `(R(k z) γ'(t), 0)`。 -/
noncomputable def helicalFlankTangentT (g : GearProfile) (k t z : ℝ) : Point3D :=
  extrude (rotatePoint (k * z) (involuteVelocity (baseRadius g) t)) 0

/-- `z` 方向の接ベクトル `(k · R(k z) γ(t)^⊥, 1)`。 -/
noncomputable def helicalFlankTangentZ (g : GearProfile) (k t z : ℝ) : Point3D :=
  extrude (k • perpPoint (rotatePoint (k * z) (involutePoint (baseRadius g) t))) 1

/-- **はすば歯面の法線 `n = (R(k z) n_inv(t), -k r_b)`。** -/
noncomputable def helicalFlankNormal (g : GearProfile) (k t z : ℝ) : Point3D :=
  extrude (rotatePoint (k * z) (involuteNormalDir t)) (-(k * baseRadius g))

/-! ## 座標と微分 -/

theorem rotatePoint_eq_coords (θ : ℝ) (p : Point2D) :
    rotatePoint θ p =
      mkPoint (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1) := by
  conv_lhs => rw [show p = mkPoint (p 0) (p 1) by ext i; fin_cases i <;> simp [mkPoint]]
  rw [rotatePoint_mkPoint]

theorem helicalFlankSurface_coord (g : GearProfile) (k t z : ℝ) :
    helicalFlankSurface g k t z =
      mkPoint3
        (Real.cos (k * z) * involutePoint (baseRadius g) t 0 -
          Real.sin (k * z) * involutePoint (baseRadius g) t 1)
        (Real.sin (k * z) * involutePoint (baseRadius g) t 0 +
          Real.cos (k * z) * involutePoint (baseRadius g) t 1)
        z := by
  unfold helicalFlankSurface extrude
  rw [rotatePoint_eq_coords]
  simp

theorem helicalFlankTangentT_coord (g : GearProfile) (k t z : ℝ) :
    helicalFlankTangentT g k t z =
      mkPoint3
        (Real.cos (k * z) * involuteVelocity (baseRadius g) t 0 -
          Real.sin (k * z) * involuteVelocity (baseRadius g) t 1)
        (Real.sin (k * z) * involuteVelocity (baseRadius g) t 0 +
          Real.cos (k * z) * involuteVelocity (baseRadius g) t 1)
        0 := by
  unfold helicalFlankTangentT extrude
  rw [rotatePoint_eq_coords]
  simp

/-- **`t` 方向の偏微分は `(R(k z) γ'(t), 0)`**（第 0 成分）。 -/
theorem hasDerivAt_helicalFlankSurface_t_zero (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun s => helicalFlankSurface g k s z 0) (helicalFlankTangentT g k t z 0) t := by
  simp only [helicalFlankSurface_coord, helicalFlankTangentT_coord, mkPoint3_apply_zero]
  exact ((hasDerivAt_involutePoint_fst (baseRadius g) t).const_mul (Real.cos (k * z))).sub
    ((hasDerivAt_involutePoint_snd (baseRadius g) t).const_mul (Real.sin (k * z)))

/-- **`t` 方向の偏微分**（第 1 成分）。 -/
theorem hasDerivAt_helicalFlankSurface_t_one (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun s => helicalFlankSurface g k s z 1) (helicalFlankTangentT g k t z 1) t := by
  simp only [helicalFlankSurface_coord, helicalFlankTangentT_coord, mkPoint3_apply_one]
  exact ((hasDerivAt_involutePoint_fst (baseRadius g) t).const_mul (Real.sin (k * z))).add
    ((hasDerivAt_involutePoint_snd (baseRadius g) t).const_mul (Real.cos (k * z)))

/-- **`t` 方向の偏微分**（第 2 成分は高さなので 0）。 -/
theorem hasDerivAt_helicalFlankSurface_t_two (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun s => helicalFlankSurface g k s z 2) (helicalFlankTangentT g k t z 2) t := by
  simp only [helicalFlankSurface_coord, helicalFlankTangentT_coord, mkPoint3_apply_two]
  exact hasDerivAt_const t z

theorem helicalFlankTangentZ_coord (g : GearProfile) (k t z : ℝ) :
    helicalFlankTangentZ g k t z =
      mkPoint3
        (k * (-(Real.sin (k * z) * involutePoint (baseRadius g) t 0 +
          Real.cos (k * z) * involutePoint (baseRadius g) t 1)))
        (k * (Real.cos (k * z) * involutePoint (baseRadius g) t 0 -
          Real.sin (k * z) * involutePoint (baseRadius g) t 1))
        1 := by
  unfold helicalFlankTangentZ extrude perpPoint
  rw [rotatePoint_eq_coords]
  simp

/-- **`z` 方向の偏微分**（第 0 成分）。 -/
theorem hasDerivAt_helicalFlankSurface_z_zero (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun w => helicalFlankSurface g k t w 0) (helicalFlankTangentZ g k t z 0) z := by
  have hkz : HasDerivAt (fun w : ℝ => k * w) k z := by
    simpa using (hasDerivAt_id z).const_mul k
  have h := ((hkz.cos).mul_const (involutePoint (baseRadius g) t 0)).sub
    ((hkz.sin).mul_const (involutePoint (baseRadius g) t 1))
  have hfun : (fun w => helicalFlankSurface g k t w 0) =
      fun w => Real.cos (k * w) * involutePoint (baseRadius g) t 0 -
        Real.sin (k * w) * involutePoint (baseRadius g) t 1 := by
    funext w
    rw [helicalFlankSurface_coord]
    simp
  have hval : helicalFlankTangentZ g k t z 0 =
      -Real.sin (k * z) * k * involutePoint (baseRadius g) t 0 -
        Real.cos (k * z) * k * involutePoint (baseRadius g) t 1 := by
    rw [helicalFlankTangentZ_coord]
    simp only [mkPoint3_apply_zero]
    ring
  rw [hfun, hval]
  exact h

/-- **`z` 方向の偏微分**（第 1 成分）。 -/
theorem hasDerivAt_helicalFlankSurface_z_one (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun w => helicalFlankSurface g k t w 1) (helicalFlankTangentZ g k t z 1) z := by
  have hkz : HasDerivAt (fun w : ℝ => k * w) k z := by
    simpa using (hasDerivAt_id z).const_mul k
  have h := ((hkz.sin).mul_const (involutePoint (baseRadius g) t 0)).add
    ((hkz.cos).mul_const (involutePoint (baseRadius g) t 1))
  have hfun : (fun w => helicalFlankSurface g k t w 1) =
      fun w => Real.sin (k * w) * involutePoint (baseRadius g) t 0 +
        Real.cos (k * w) * involutePoint (baseRadius g) t 1 := by
    funext w
    rw [helicalFlankSurface_coord]
    simp
  have hval : helicalFlankTangentZ g k t z 1 =
      Real.cos (k * z) * k * involutePoint (baseRadius g) t 0 +
        -Real.sin (k * z) * k * involutePoint (baseRadius g) t 1 := by
    rw [helicalFlankTangentZ_coord]
    simp only [mkPoint3_apply_one]
    ring
  rw [hfun, hval]
  exact h

/-- **`z` 方向の偏微分**（第 2 成分は高さそのもの）。 -/
theorem hasDerivAt_helicalFlankSurface_z_two (g : GearProfile) (k t z : ℝ) :
    HasDerivAt (fun w => helicalFlankSurface g k t w 2) (helicalFlankTangentZ g k t z 2) z := by
  simp only [helicalFlankSurface_coord, helicalFlankTangentZ_coord, mkPoint3_apply_two]
  exact hasDerivAt_id z

/-! ## 法線の直交性 -/

/-- **法線は `t` 方向の接ベクトルと直交する。** -/
theorem inner_helicalFlankNormal_tangentT (g : GearProfile) (k t z : ℝ) :
    ⟪helicalFlankNormal g k t z, helicalFlankTangentT g k t z⟫ = 0 := by
  have hzero : ⟪involuteNormalDir t, involuteVelocity (baseRadius g) t⟫ = 0 := by
    rw [involuteVelocity_eq_smul, real_inner_smul_right, real_inner_comm,
      inner_tangent_normal, mul_zero]
  rw [helicalFlankNormal, helicalFlankTangentT, inner_extrude,
    inner_rotatePoint_rotatePoint, hzero]
  ring

/-- **法線は `z` 方向の接ベクトルとも直交する。**

軸方向成分 `-k r_b` は、`⟪n_inv, γ^⊥⟫ = r_b` をちょうど打ち消すために必要な値。 -/
theorem inner_helicalFlankNormal_tangentZ (g : GearProfile) (k t z : ℝ) :
    ⟪helicalFlankNormal g k t z, helicalFlankTangentZ g k t z⟫ = 0 := by
  have hperp : ⟪rotatePoint (k * z) (involuteNormalDir t),
      k • perpPoint (rotatePoint (k * z) (involutePoint (baseRadius g) t))⟫ =
      k * baseRadius g := by
    rw [real_inner_smul_right, ← rotatePoint_perpPoint, inner_rotatePoint_rotatePoint,
      inner_involuteNormalDir_perp_involutePoint]
  rw [helicalFlankNormal, helicalFlankTangentZ, inner_extrude, hperp]
  ring

/-! ## 法線の大きさと傾き -/

theorem mkPoint_coords (p : Point2D) : mkPoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [mkPoint]

theorem norm_extrude (p : Point2D) (a : ℝ) :
    ‖extrude p a‖ = Real.sqrt (‖p‖ ^ 2 + a ^ 2) := by
  have hp : ‖p‖ = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
    conv_lhs => rw [← mkPoint_coords p]
    rw [norm_mkPoint]
  rw [extrude, norm_mkPoint3, hp, Real.sq_sqrt (by positivity)]

/-- **法線の大きさは `√(1 + (k r_b)²)`。** 横断面成分は単位ベクトル。 -/
theorem norm_helicalFlankNormal (g : GearProfile) (k t z : ℝ) :
    ‖helicalFlankNormal g k t z‖ = Real.sqrt (1 + (k * baseRadius g) ^ 2) := by
  rw [helicalFlankNormal, norm_extrude, norm_rotatePoint, norm_involuteNormalDir]
  congr 1
  ring

/-- **法線の軸方向成分は `-k r_b`。**

ねじれ角 `β`（`k = tan β / r_p`）なら `k r_b = cos α tan β = tan β_b`
（基礎円筒上のねじれ角）。 -/
theorem helicalFlankNormal_axial (g : GearProfile) (β t z : ℝ) :
    (helicalFlankNormal g (helixRate g β) t z) 2 =
      -(Real.cos g.pressureAngle * Real.tan β) := by
  rw [helicalFlankNormal, extrude_apply_two, mul_comm, baseRadius_mul_helixRate_eq]

/-! ## 平歯車の場合 -/

theorem helicalFlankSurface_zero_rate (g : GearProfile) (t z : ℝ) :
    helicalFlankSurface g 0 t z = extrude (involutePoint (baseRadius g) t) z := by
  rw [helicalFlankSurface, zero_mul, rotatePoint_zero_point]

/-- **平歯車（`k = 0`）では法線は横断面の involute 法線そのもの。**

`Meshing/LineOfAction.lean` の作用線の方向（`involuteNormalDir`）と一致する。 -/
theorem helicalFlankNormal_zero_rate (g : GearProfile) (t z : ℝ) :
    helicalFlankNormal g 0 t z = extrude (involuteNormalDir t) 0 := by
  rw [helicalFlankNormal, zero_mul, rotatePoint_zero_point]
  norm_num

/-! ## 3D の共役作用 -/

/-- 軸まわりの回転（3D）。 -/
noncomputable def rotate3D (θ : ℝ) (q : Point3D) : Point3D :=
  extrude (rotatePoint θ (mkPoint (q 0) (q 1))) (q 2)

theorem rotate3D_extrude (θ : ℝ) (p : Point2D) (a : ℝ) :
    rotate3D θ (extrude p a) = extrude (rotatePoint θ p) a := by
  rw [rotate3D, extrude_apply_zero, extrude_apply_one, extrude_apply_two, mkPoint_coords]

/-- 固定座標系（歯車が `θ` 回った状態）で見た歯面の法線。 -/
theorem rotate3D_helicalFlankNormal (g : GearProfile) (k t z θ : ℝ) :
    rotate3D θ (helicalFlankNormal g k t z) =
      extrude (involuteNormalDir (t + k * z + θ)) (-(k * baseRadius g)) := by
  rw [helicalFlankNormal, rotate3D_extrude, rotatePoint_involuteNormalDir,
    rotatePoint_involuteNormalDir]

/-- **3D の共役作用（作用平面が固定平面であること）。**

接触線上では `t + k z + θ` が一定なので、固定座標系で見た歯面の法線は
どの高さでも同一のベクトルになる。平歯車の「共通法線が作用線に固定される」
（`Meshing/LineOfAction.lean`）の 3D 版。 -/
theorem rotate3D_helicalFlankNormal_eq (g : GearProfile) (k t₁ z₁ θ₁ t₂ z₂ θ₂ : ℝ)
    (h : t₁ + k * z₁ + θ₁ = t₂ + k * z₂ + θ₂) :
    rotate3D θ₁ (helicalFlankNormal g k t₁ z₁) =
      rotate3D θ₂ (helicalFlankNormal g k t₂ z₂) := by
  rw [rotate3D_helicalFlankNormal, rotate3D_helicalFlankNormal, h]

/-- **接触時の法線の横断面成分は作用線の方向そのもの。**

`t + k z + θ = -α_w` は「法線の足が基円上の固定点に来る」条件
（`Meshing/LineOfAction.lean` の接触条件）。 -/
theorem rotate3D_helicalFlankNormal_lineOfAction (g : GearProfile) (k t z θ αw : ℝ)
    (hc : t + k * z + θ = -αw) :
    rotate3D θ (helicalFlankNormal g k t z) =
      extrude (lineOfActionDir αw) (-(k * baseRadius g)) := by
  rw [rotate3D_helicalFlankNormal, hc, lineOfActionDir]

/-- 接触線に沿って（`z` を動かし、回転角を `θ - k z` に取る）法線は変わらない。 -/
theorem rotate3D_helicalFlankNormal_along_contactLine (g : GearProfile) (k t θ z : ℝ) :
    rotate3D (θ - k * z) (helicalFlankNormal g k t z) =
      rotate3D θ (helicalFlankNormal g k t 0) :=
  rotate3D_helicalFlankNormal_eq g k t z (θ - k * z) t 0 θ (by ring)

end GearMesh2D
