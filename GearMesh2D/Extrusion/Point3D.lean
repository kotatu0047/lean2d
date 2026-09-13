import GearMesh2D.Basic.Curve2D

/-!
# 3D への押し出し（基礎）

`gear_mesh_2d_prototype.md` の「3D への拡張パス」の第一歩。平歯車は 2D 歯廓を
軸方向に押し出した立体なので、3D の距離は

`dist3D = √(2D 距離² + 高さの差²)`

で決まる。とくに **同じ高さで比べれば 3D の距離は 2D の距離に一致する** ので、
2D で作った公差・非干渉の議論をそのまま 3D に持ち上げられる。
-/

namespace GearMesh2D

/-- 3 次元ユークリッド空間上の点。 -/
abbrev Point3D := EuclideanSpace ℝ (Fin 3)

/-- 3D の 2 点間距離。 -/
noncomputable def dist3D (p q : Point3D) : ℝ := dist p q

/-- 標準的な 3 次元ベクトル `(x, y, z)`。 -/
noncomputable def mkPoint3 (x y z : ℝ) : Point3D :=
  WithLp.toLp 2 ![x, y, z]

theorem norm_mkPoint3 (x y z : ℝ) :
    ‖mkPoint3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [mkPoint3, PiLp.norm_eq_of_L2, Fin.sum_univ_three, sq]

/-- 2D 点を高さ `z` に押し出す。 -/
noncomputable def extrude (p : Point2D) (z : ℝ) : Point3D :=
  mkPoint3 (p 0) (p 1) z

theorem extrude_sub (p q : Point2D) (z w : ℝ) :
    extrude p z - extrude q w = mkPoint3 (p 0 - q 0) (p 1 - q 1) (z - w) := by
  unfold extrude mkPoint3
  ext i
  fin_cases i <;> simp

theorem point2D_sub (p q : Point2D) : p - q = mkPoint (p 0 - q 0) (p 1 - q 1) := by
  ext i
  fin_cases i <;> simp [mkPoint]

theorem dist2D_sq (p q : Point2D) : dist2D p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist2D, dist_eq_norm, point2D_sub, norm_mkPoint,
    Real.sq_sqrt (by positivity)]

/-- **押し出した 2 点の距離は `√(2D 距離² + 高さの差²)`。** -/
theorem dist3D_extrude (p q : Point2D) (z w : ℝ) :
    dist3D (extrude p z) (extrude q w) = Real.sqrt (dist2D p q ^ 2 + (z - w) ^ 2) := by
  rw [dist3D, dist_eq_norm, extrude_sub, norm_mkPoint3, dist2D_sq]

/-- **同じ高さなら 3D の距離は 2D の距離に一致する。** -/
theorem dist3D_extrude_same (p q : Point2D) (z : ℝ) :
    dist3D (extrude p z) (extrude q z) = dist2D p q := by
  rw [dist3D_extrude, sub_self]
  simp [Real.sqrt_sq (dist2D_nonneg p q)]

/-- 3D の距離は 2D の距離以上。 -/
theorem dist2D_le_dist3D_extrude (p q : Point2D) (z w : ℝ) :
    dist2D p q ≤ dist3D (extrude p z) (extrude q w) := by
  rw [dist3D_extrude, Real.le_sqrt (dist2D_nonneg p q) (by positivity)]
  nlinarith [sq_nonneg (z - w)]

/-- 高さの差も 3D の距離以下。 -/
theorem abs_sub_le_dist3D_extrude (p q : Point2D) (z w : ℝ) :
    |z - w| ≤ dist3D (extrude p z) (extrude q w) := by
  rw [dist3D_extrude, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist2D p q)])

/-- 押し出しは単射（2D 点と高さの両方が決まる）。 -/
theorem extrude_eq_iff {p q : Point2D} {z w : ℝ} :
    extrude p z = extrude q w ↔ p = q ∧ z = w := by
  constructor
  · intro h
    have h0 : p 0 = q 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : p 1 = q 1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : z = w := congrFun (congrArg WithLp.ofLp h) 2
    refine ⟨?_, h2⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## 押し出し曲面と公差 -/

/-- パラメータ曲線を軸方向に押し出した曲面。 -/
noncomputable def extrudeSurface (c : ParamCurve) (t z : ℝ) : Point3D :=
  extrude (c.γ t) z

/-- **2D の公差はそのまま押し出し曲面の公差になる。**

`curveWithinTolerance`（2D）が成り立てば、同じ高さで比べた 3D の曲面間距離も
`L` 以内。2D で作った公差の議論を 3D に持ち上げる基本補題。 -/
theorem dist3D_extrudeSurface_le {cAct cNom : ParamCurve} {L : ℝ}
    (h : curveWithinTolerance cAct cNom L) {t : ℝ} (ht : cNom.InDomain t) (z : ℝ) :
    dist3D (extrudeSurface cAct t z) (extrudeSurface cNom t z) ≤ L := by
  rw [extrudeSurface, extrudeSurface, dist3D_extrude_same]
  exact h t ht

end GearMesh2D
