import GearMesh2D.Geometry.RackGeneration

/-!
# 歯元のトロコイド（フィレット）

`Geometry/ClosedTooth.lean` の歯廓は、歯元を「半径方向の線分＋歯底円アーク」で
近似していた。本当の歯元は、ラック工具の歯先角が描くトロコイドである。

ここではそのトロコイド弧を定義し、

* **工具コーナーが接触点に来る瞬間（`φ_c = h/(r_b sin α)`）に、トロコイドは
  創成された involute 歯面とちょうど出会う**（`filletTrochoid_cornerContact_eq_involute`）
* トロコイドが最も深くなるのは `φ_min = h tan α / r_p` で、そこでの半径は
  `r_p - h`（頂隙込みの工具歯先なら歯底円半径）
* `φ ∈ [φ_min, φ_c]` で半径は単調増加

を示す。これで「歯底円からフォーム点まで」の歯元曲線が、始点・終点とも
きちんと定まった 1 本の弧として得られる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- 工具の歯先角の、ピッチ線に沿う位置（深さ `h` のフランク上の点）。 -/
noncomputable def filletCornerOffset (g : GearProfile) (h : ℝ) : ℝ :=
  -(h * Real.tan g.pressureAngle)

/-- 歯元トロコイド: 深さ `h` の工具コーナーが歯車座標系に描く軌跡。 -/
noncomputable def filletTrochoid (g : GearProfile) (h φ : ℝ) : Point2D :=
  trochoidPoint g h (filletCornerOffset g h) φ

/-- 工具コーナーが接触点に一致する転がり角 `φ_c = h / (r_b sin α)`。 -/
noncomputable def cornerContactRollAngle (g : GearProfile) (h : ℝ) : ℝ :=
  h / (baseRadius g * Real.sin g.pressureAngle)

/-- トロコイドが最も深くなる転がり角 `φ_min = h tan α / r_p`。 -/
noncomputable def filletMinRollAngle (g : GearProfile) (h : ℝ) : ℝ :=
  h * Real.tan g.pressureAngle / pitchRadius g

theorem pitchRadius_pos_of_baseRadius_pos (g : GearProfile) :
    0 < pitchRadius g := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  unfold baseRadius at hb
  nlinarith [hb, hcos]

/-! ## フォーム点での接続 -/

/-- **工具コーナーが接触点に来る瞬間、トロコイドは接触点そのもの。** -/
theorem filletTrochoid_cornerContact (g : GearProfile) (h : ℝ) :
    filletTrochoid g h (cornerContactRollAngle g h) =
      rotatePoint (-(cornerContactRollAngle g h))
        (rackContactPoint g (cornerContactRollAngle g h)) := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hsin := sin_pressureAngle_pos g
  have hp := pitchRadius_pos_of_baseRadius_pos g
  set φ := cornerContactRollAngle g h with hφ
  have hdepth : baseRadius g * φ * Real.sin g.pressureAngle = h := by
    rw [hφ, cornerContactRollAngle]
    field_simp
  have hy : filletCornerOffset g h + pitchRadius g * φ =
      baseRadius g * φ * Real.cos g.pressureAngle := by
    rw [filletCornerOffset, hφ, cornerContactRollAngle, Real.tan_eq_sin_div_cos, baseRadius]
    field_simp
    linear_combination (-h) * Real.sin_sq_add_cos_sq g.pressureAngle
  unfold filletTrochoid trochoidPoint rackContactPoint rackLineOfActionPoint
  congr 1
  ext i
  fin_cases i <;> simp [mkPoint]
  · linarith [hdepth]
  · linarith [hy]

/-- **歯元トロコイドは、創成された involute 歯面とフォーム点でつながる。**

これで歯元曲線と歯面が 1 本につながることが保証される。 -/
theorem filletTrochoid_cornerContact_eq_involute (g : GearProfile) (h : ℝ)
    :
    filletTrochoid g h (cornerContactRollAngle g h) =
      rotatePoint (-involuteFunction g.pressureAngle)
        (involutePoint (baseRadius g)
          (Real.tan g.pressureAngle - cornerContactRollAngle g h)) := by
  have hb := baseRadius_pos g
  rw [filletTrochoid_cornerContact g h, rotatePoint_rackContactPoint]

/-! ## 最深点と半径 -/

theorem dist_filletTrochoid (g : GearProfile) (h φ : ℝ) :
    dist2D (filletTrochoid g h φ) origin =
      Real.sqrt ((pitchRadius g - h) ^ 2 +
        (pitchRadius g * φ - h * Real.tan g.pressureAngle) ^ 2) := by
  rw [filletTrochoid, dist_trochoidPoint_origin, filletCornerOffset]
  congr 2
  ring

/-- **最深点はちょうど `φ_min`**、そこでの半径は `r_p - h`。 -/
theorem filletTrochoid_min (g : GearProfile) (h : ℝ) :
    filletTrochoid g h (filletMinRollAngle g h) =
      circularArcPoint (pitchRadius g - h) (-filletMinRollAngle g h) := by
  have hb := baseRadius_pos g
  have hp := pitchRadius_pos_of_baseRadius_pos g
  have hzero : filletCornerOffset g h + pitchRadius g * filletMinRollAngle g h = 0 := by
    rw [filletCornerOffset, filletMinRollAngle]
    field_simp
    ring
  unfold filletTrochoid trochoidPoint
  rw [hzero]
  have : mkPoint (pitchRadius g - h) 0 = circularArcPoint (pitchRadius g - h) 0 := by
    unfold circularArcPoint
    ext i
    fin_cases i <;> simp [mkPoint]
  rw [this, rotatePoint_circularArc]
  congr 1
  ring

theorem dist_filletTrochoid_min (g : GearProfile) (h : ℝ)
    (hh : 0 ≤ pitchRadius g - h) :
    dist2D (filletTrochoid g h (filletMinRollAngle g h)) origin = pitchRadius g - h := by
  have hb := baseRadius_pos g
  rw [filletTrochoid_min g h, dist2D_origin, norm_circularArcPoint _ _ hh]

/-- 歯元トロコイドは半径 `r_p - h` の円の外側。 -/
theorem dist_filletTrochoid_ge (g : GearProfile) (h φ : ℝ) (hh : 0 ≤ pitchRadius g - h) :
    pitchRadius g - h ≤ dist2D (filletTrochoid g h φ) origin :=
  dist_trochoidPoint_ge g h _ φ hh

/-- `φ_min ≤ φ_c`（最深点はフォーム点より手前）。 -/
theorem filletMinRollAngle_le_cornerContactRollAngle (g : GearProfile) (h : ℝ)
    (hh : 0 ≤ h) :
    filletMinRollAngle g h ≤ cornerContactRollAngle g h := by
  have hb := baseRadius_pos g
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  have hsin := sin_pressureAngle_pos g
  have hp := pitchRadius_pos_of_baseRadius_pos g
  have hsin1 : Real.sin g.pressureAngle ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq g.pressureAngle, sq_nonneg (Real.cos g.pressureAngle)]
  have hdiff : cornerContactRollAngle g h - filletMinRollAngle g h =
      h * Real.cos g.pressureAngle / (pitchRadius g * Real.sin g.pressureAngle) := by
    rw [cornerContactRollAngle, filletMinRollAngle, Real.tan_eq_sin_div_cos, baseRadius]
    field_simp
    linear_combination (-h) * Real.sin_sq_add_cos_sq g.pressureAngle
  have hnn : 0 ≤ cornerContactRollAngle g h - filletMinRollAngle g h := by
    rw [hdiff]
    positivity
  linarith

/-- **`φ_min` から先では半径は単調増加。** -/
theorem dist_filletTrochoid_mono (g : GearProfile) (h : ℝ)
    {φ₁ φ₂ : ℝ} (h1 : filletMinRollAngle g h ≤ φ₁) (h12 : φ₁ ≤ φ₂) :
    dist2D (filletTrochoid g h φ₁) origin ≤ dist2D (filletTrochoid g h φ₂) origin := by
  have hb := baseRadius_pos g
  have hp := pitchRadius_pos_of_baseRadius_pos g
  have hkey : ∀ φ : ℝ, filletMinRollAngle g h ≤ φ →
      0 ≤ pitchRadius g * φ - h * Real.tan g.pressureAngle := by
    intro φ hφ
    rw [filletMinRollAngle, div_le_iff₀ hp] at hφ
    nlinarith [hφ, hp]
  rw [dist_filletTrochoid, dist_filletTrochoid]
  refine Real.sqrt_le_sqrt ?_
  have h1' := hkey φ₁ h1
  have h2' := hkey φ₂ (le_trans h1 h12)
  have hA : pitchRadius g * φ₁ - h * Real.tan g.pressureAngle ≤
      pitchRadius g * φ₂ - h * Real.tan g.pressureAngle := by
    have := mul_le_mul_of_nonneg_left h12 hp.le
    linarith
  nlinarith [h1', hA]

/-! ## `[0, 1]` に正規化した歯元弧 -/

/-- 歯元弧（歯底円 `u = 0` からフォーム点 `u = 1` へ）。 -/
noncomputable def filletγ (g : GearProfile) (h u : ℝ) : Point2D :=
  filletTrochoid g h
    (filletMinRollAngle g h + u * (cornerContactRollAngle g h - filletMinRollAngle g h))

@[simp] theorem filletγ_zero (g : GearProfile) (h : ℝ) :
    filletγ g h 0 = filletTrochoid g h (filletMinRollAngle g h) := by
  unfold filletγ
  norm_num

@[simp] theorem filletγ_one (g : GearProfile) (h : ℝ) :
    filletγ g h 1 = filletTrochoid g h (cornerContactRollAngle g h) := by
  unfold filletγ
  ring_nf

/-- 歯元弧は半径 `r_p - h` の円の外側。 -/
theorem dist_filletγ_ge (g : GearProfile) (h u : ℝ) (hh : 0 ≤ pitchRadius g - h) :
    pitchRadius g - h ≤ dist2D (filletγ g h u) origin :=
  dist_filletTrochoid_ge g h _ hh

/-- 歯元弧の半径はフォーム点での半径以下。 -/
theorem dist_filletγ_le (g : GearProfile) (h u : ℝ) (hh : 0 ≤ h)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dist2D (filletγ g h u) origin ≤ dist2D (filletγ g h 1) origin := by
  have hb := baseRadius_pos g
  have hle := filletMinRollAngle_le_cornerContactRollAngle g h hh
  rw [filletγ_one]
  refine dist_filletTrochoid_mono g h ?_ ?_
  · nlinarith [hu0, hle]
  · nlinarith [hu1, hle]

end GearMesh2D
