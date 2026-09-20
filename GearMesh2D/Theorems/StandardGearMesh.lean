import GearMesh2D.Theorems.TransmissionMesh
import GearMesh2D.Meshing.Kinematics
import GearMesh2D.Geometry.ClosedTooth

/-!
# 任意歯数の標準歯車に対する一般定理

`Theorems/NominalMesh.lean` 以下の定理は具体例 `gear20` / `gear40` ごとに
数値評価して適用されていた。ここでは設計パラメータ `(m, z, α)` を変数のまま
扱い、噛み合い・公差・伝達比・閉曲線歯廓の各性質を一括で与える。

共通の前提は次の 3 つ。

* 標準歯（`addendumOffset = dedendumOffset = 0`）
* 切下げ限界 `z ≥ 17`
* 実用的な圧力角 `cos α ≥ 3/4`（`α ≤ 41.4°`、14.5°/20°/25° を含む）
-/

namespace GearMesh2D

open GearProfile

/-! ## 公差下での頂隙の保存

各方向の頂隙 `a - (r_a + r_d)` が保存されるのは、一方の歯頂偏差と他方の歯底
偏差が打ち消し合うとき。歯頂が `δ` 伸びた分だけ相手の歯底が `δ` 深くなる、
という組み合わせに当たる。 -/

/-- 交差する偏差が逆符号なら、両方向の頂隙が保存される。 -/
theorem clearance_coupling_of_cross_offsets
    (g₁ g₂ g₁' g₂' : GearProfile) (Lr₁ Lp₁ Lr₂ Lp₂ : ℝ)
    (h_tol1 : within_tolerance g₁' g₁ Lr₁ Lp₁) (h_tol2 : within_tolerance g₂' g₂ Lr₂ Lp₂)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (hcross₁ : g₂'.dedendumOffset = -g₁'.addendumOffset)
    (hcross₂ : g₁'.dedendumOffset = -g₂'.addendumOffset) :
    addendumRadius g₁' + dedendumRadius g₂' = addendumRadius g₁ + dedendumRadius g₂ ∧
      addendumRadius g₂' + dedendumRadius g₁' = addendumRadius g₂ + dedendumRadius g₁ := by
  rcases h_tol1 with ⟨hm₁, hz₁, _, hx₁, hΔ₁, _, _, _⟩
  rcases h_tol2 with ⟨hm₂, hz₂, _, hx₂, hΔ₂, _, _, _⟩
  have hp₁ : pitchRadius g₁' = pitchRadius g₁ := by simp [pitchRadius, hm₁, hz₁]
  have hp₂ : pitchRadius g₂' = pitchRadius g₂ := by simp [pitchRadius, hm₂, hz₂]
  constructor <;>
    · unfold addendumRadius dedendumRadius
      simp only [ha₁, hd₁, ha₂, hd₂, hcross₁, hcross₂, hp₁, hp₂, hm₁, hm₂, hx₁, hx₂, hΔ₁, hΔ₂]
      ring

/-! ## 標準歯ペアの主定理（任意歯数） -/

/-- 任意歯数の標準歯車ペアに対する噛み合い保存定理。

`L_max = m/4` と `nominal_noRadialInterference` を内部で使うので、利用側は
「標準設計」「ノミナル偏差 0」「実形状の偏差が逆符号」「`L ≤ m/4`」
だけを与えればよい。 -/
theorem tolerance_implies_mesh_standard
    (g₁ g₂ g₁' g₂' : GearProfile) (Lr₁ Lp₁ Lr₂ Lp₂ : ℝ)
    (hdesign : standard_design g₁ g₂)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (h_tol1 : within_tolerance g₁' g₁ Lr₁ Lp₁) (h_tol2 : within_tolerance g₂' g₂ Lr₂ Lp₂)
    (hcross₁ : g₂'.dedendumOffset = -g₁'.addendumOffset)
    (hcross₂ : g₁'.dedendumOffset = -g₂'.addendumOffset)
    (hL₀ : 0 ≤ Lr₁) (hL : Lr₁ ≤ g₁.module / 4) :
    NoRadialInterference g₁' g₂' (actualCenterDistance g₁' g₂') := by
  have hm : g₁.module = g₂.module := hdesign.module_eq
  have hLmax : Lr₁ ≤ L_max g₁ g₂ := by
    rw [L_max_standard g₁ g₂ hm hdesign.profileShift_sum hdesign.addendumShortening₁
      hdesign.addendumShortening₂ ha₁ hd₁ ha₂ hd₂]; exact hL
  exact tolerance_implies_mesh g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2 hL₀ hLmax
    (nominal_noRadialInterference g₁ g₂ hdesign ha₁ hd₁ ha₂ hd₂)
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).1
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).2

/-- 任意歯数の標準歯車ペアに対する伝達比保存定理。 -/
theorem tolerance_preserves_transmission_standard
    (g₁ g₂ g₁' g₂' : GearProfile) (Lr₁ Lp₁ Lr₂ Lp₂ : ℝ)
    (hdesign : standard_design g₁ g₂)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (h_tol1 : within_tolerance g₁' g₁ Lr₁ Lp₁) (h_tol2 : within_tolerance g₂' g₂ Lr₂ Lp₂)
    (hcross₁ : g₂'.dedendumOffset = -g₁'.addendumOffset)
    (hcross₂ : g₁'.dedendumOffset = -g₂'.addendumOffset)
    (hL₀ : 0 ≤ Lr₁) (hL : Lr₁ ≤ g₁.module / 4) :
    correctTransmission g₁' g₂' (actualCenterDistance g₁' g₂') := by
  have hm : g₁.module = g₂.module := hdesign.module_eq
  have hLmax : Lr₁ ≤ L_max g₁ g₂ := by
    rw [L_max_standard g₁ g₂ hm hdesign.profileShift_sum hdesign.addendumShortening₁
      hdesign.addendumShortening₂ ha₁ hd₁ ha₂ hd₂]; exact hL
  exact tolerance_preserves_transmission g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
    hL₀ hLmax
    (correctTransmission_standard g₁ g₂ hdesign ha₁ hd₁ ha₂ hd₂)
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).1
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).2

/-! ## 運動学を含む伝達条件の公差保存 -/

/-- 公差内でも運動学的伝達条件（すべりなし ⇒ 歯数比）が保たれる。

`within_tolerance` はモジュールと歯数を保つのでピッチ半径が変わらず、
すべりなし条件そのものが実形状とノミナル形状で一致する。 -/
theorem tolerance_preserves_kinematicTransmission
    (g₁ g₂ g₁' g₂' : GearProfile) (Lr₁ Lp₁ Lr₂ Lp₂ : ℝ)
    (h_tol1 : within_tolerance g₁' g₁ Lr₁ Lp₁) (h_tol2 : within_tolerance g₂' g₂ Lr₂ Lp₂)
    (hL₀ : 0 ≤ Lr₁) (h_L : Lr₁ ≤ L_max g₁ g₂)
    (h_nom : kinematicTransmission g₁ g₂ (standardCenterDistance g₁ g₂))
    (h_couple₁ : addendumRadius g₁' + dedendumRadius g₂' =
      addendumRadius g₁ + dedendumRadius g₂)
    (h_couple₂ : addendumRadius g₂' + dedendumRadius g₁' =
      addendumRadius g₂ + dedendumRadius g₁) :
    kinematicTransmission g₁' g₂' (actualCenterDistance g₁' g₂') := by
  refine ⟨tolerance_preserves_transmission g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
    hL₀ h_L h_nom.1 h_couple₁ h_couple₂, ?_⟩
  intro ω₁ ω₂ hroll hω₂
  have hz₁ : g₁'.teeth = g₁.teeth := h_tol1.teeth_eq
  have hz₂ : g₂'.teeth = g₂.teeth := h_tol2.teeth_eq
  have hp₁ : pitchRadius g₁' = pitchRadius g₁ := by simp [pitchRadius, h_tol1.module_eq, hz₁]
  have hp₂ : pitchRadius g₂' = pitchRadius g₂ := by simp [pitchRadius, h_tol2.module_eq, hz₂]
  have hroll' : rollingContact g₁ g₂ ω₁ ω₂ := by
    unfold rollingContact at hroll ⊢
    rw [← hp₁, ← hp₂]
    exact hroll
  rw [hz₁, hz₂]
  exact h_nom.2 ω₁ ω₂ hroll' hω₂

/-- 任意歯数の標準歯車ペアに対する運動学的伝達条件の保存。 -/
theorem tolerance_preserves_kinematicTransmission_standard
    (g₁ g₂ g₁' g₂' : GearProfile) (Lr₁ Lp₁ Lr₂ Lp₂ : ℝ)
    (hdesign : standard_design g₁ g₂)
    (ha₁ : g₁.addendumOffset = 0) (hd₁ : g₁.dedendumOffset = 0)
    (ha₂ : g₂.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (h_tol1 : within_tolerance g₁' g₁ Lr₁ Lp₁) (h_tol2 : within_tolerance g₂' g₂ Lr₂ Lp₂)
    (hcross₁ : g₂'.dedendumOffset = -g₁'.addendumOffset)
    (hcross₂ : g₁'.dedendumOffset = -g₂'.addendumOffset)
    (hL₀ : 0 ≤ Lr₁) (hL : Lr₁ ≤ g₁.module / 4) :
    kinematicTransmission g₁' g₂' (actualCenterDistance g₁' g₂') := by
  have hm : g₁.module = g₂.module := hdesign.module_eq
  have hLmax : Lr₁ ≤ L_max g₁ g₂ := by
    rw [L_max_standard g₁ g₂ hm hdesign.profileShift_sum hdesign.addendumShortening₁
      hdesign.addendumShortening₂ ha₁ hd₁ ha₂ hd₂]; exact hL
  exact tolerance_preserves_kinematicTransmission g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
    hL₀ hLmax
    (kinematicTransmission_standard g₁ g₂ hdesign ha₁ hd₁ ha₂ hd₂)
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).1
    (clearance_coupling_of_cross_offsets g₁ g₂ g₁' g₂' Lr₁ Lp₁ Lr₂ Lp₂ h_tol1 h_tol2
      ha₁ hd₁ ha₂ hd₂ hcross₁ hcross₂).2

/-! ## `mkStandard` による任意パラメータの歯車

設計パラメータ `(m, z, α)` を変数のまま固定し、`gear20` / `gear40` で
個別に証明していた性質をすべて一般形で与える。 -/

section MkStandard

variable {m α : ℝ} {z z₁ z₂ : ℕ}
  (hm : 0 < m) (hα : 0 < α) (hα' : α < Real.pi / 2)

@[simp] theorem mkStandard_module (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').module = m := rfl

@[simp] theorem mkStandard_teeth (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').teeth = z := rfl

@[simp] theorem mkStandard_pressureAngle (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').pressureAngle = α := rfl

@[simp] theorem mkStandard_addendumOffset (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').addendumOffset = 0 := rfl

@[simp] theorem mkStandard_dedendumOffset (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').dedendumOffset = 0 := rfl

@[simp] theorem mkStandard_profileShift (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').profileShift = 0 := rfl

@[simp] theorem mkStandard_addendumShortening (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').addendumShortening = 0 := rfl

@[simp] theorem mkStandard_toothThinning (hz : 0 < z) :
    (mkStandard m z α hm hz hα hα').toothThinning = 0 := rfl

/-- `z ≥ 17` の同一モジュール・同一圧力角ペアは標準設計。 -/
theorem standard_design_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h₁ : 17 ≤ z₁) (h₂ : 17 ≤ z₂) :
    standard_design (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα') :=
  ⟨hm, hm, rfl, h₁, h₂, rfl, by norm_num, rfl, rfl⟩

/-- 任意歯数の標準歯車ペアは標準中心距離で噛み合う。 -/
theorem nominal_noRadialInterference_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h₁ : 17 ≤ z₁) (h₂ : 17 ≤ z₂) :
    NoRadialInterference (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα')
      (standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
        (mkStandard m z₂ α hm hz₂ hα hα')) :=
  nominal_noRadialInterference _ _
    (standard_design_mkStandard hm hα hα' hz₁ hz₂ h₁ h₂) rfl rfl rfl rfl

/-- 標準中心距離は `a₀ = m (z₁ + z₂) / 2`。 -/
theorem standardCenterDistance_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
        (mkStandard m z₂ α hm hz₂ hα hα') = m * ((z₁ : ℝ) + (z₂ : ℝ)) / 2 :=
  rfl

/-- 任意歯数ペアの臨界公差は `L_max = m/4`。 -/
theorem L_max_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    L_max (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα') = m / 4 :=
  L_max_standard _ _ rfl (by norm_num) rfl rfl rfl rfl rfl rfl

/-- 任意歯数ペアの角速度比は歯数比 `z₂ / z₁`。 -/
theorem angularVelocityRatio_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    angularVelocityRatio (mkStandard m z₁ α hm hz₁ hα hα')
      (mkStandard m z₂ α hm hz₂ hα hα') = (z₂ : ℝ) / (z₁ : ℝ) :=
  rfl

/-- 任意歯数ペアは設計通りの伝達比で噛み合う。 -/
theorem correctTransmission_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h₁ : 17 ≤ z₁) (h₂ : 17 ≤ z₂) :
    correctTransmission (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα')
      (standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
        (mkStandard m z₂ α hm hz₂ hα hα')) :=
  correctTransmission_standard _ _ (standard_design_mkStandard hm hα hα' hz₁ hz₂ h₁ h₂)
    rfl rfl rfl rfl

/-! ### 閉曲線歯廓 -/

/-- `z ≥ 17`、`cos α ≥ 3/4` の標準歯車は閉曲線歯廓の仮定を満たす。 -/
theorem closedToothHypotheses_mkStandard (hz : 0 < z) (h : 17 ≤ z)
    (hcos : 3 / 4 ≤ Real.cos α) :
    ClosedToothHypotheses (mkStandard m z α hm hz hα hα') :=
  ClosedToothHypotheses.of_standard _ rfl h hcos (by simp) (by simp) (by simp)

/-- 任意歯数の標準歯車の 1 歯分外郭は閉曲線。 -/
theorem closedTooth_is_closed_mkStandard (hz : 0 < z) :
    (closedToothCurve (mkStandard m z α hm hz hα hα')).γ 4 =
      (closedToothCurve (mkStandard m z α hm hz hα hα')).γ 0 :=
  closedTooth_is_closed _

/-- 任意歯数の標準歯車の右フランクと歯頂アークは C⁰ で接続する。 -/
theorem closedTooth_join_at_one_mkStandard (hz : 0 < z) (h : 17 ≤ z)
    (hcos : 3 / 4 ≤ Real.cos α) :
    (closedToothCurve (mkStandard m z α hm hz hα hα')).γ 1 =
      addendumArcγ (mkStandard m z α hm hz hα hα') 0 :=
  closedTooth_join_at_one _ (closedToothHypotheses_mkStandard hm hα hα' hz h hcos)

/-- 任意歯数の標準歯車の歯頂アークと左フランクは C⁰ で接続する。 -/
theorem addendum_left_flank_join_mkStandard (hz : 0 < z) (h : 17 ≤ z)
    (hcos : 3 / 4 ≤ Real.cos α) :
    addendumArcγ (mkStandard m z α hm hz hα hα') 1 =
      leftFlankγ (mkStandard m z α hm hz hα hα') 0 :=
  addendum_left_flank_join _ (closedToothHypotheses_mkStandard hm hα hα' hz h hcos)

/-- 全歯外郭のパラメータ域は `[0, z]`。 -/
theorem fullGearOutline_domain_mkStandard (hz : 0 < z) :
    (fullGearOutlineCurve (mkStandard m z α hm hz hα hα')).tMin = 0 ∧
      (fullGearOutlineCurve (mkStandard m z α hm hz hα hα')).tMax = (z : ℝ) :=
  ⟨rfl, rfl⟩

/-- 任意歯数ペアは運動学的伝達条件を満たす。 -/
theorem kinematicTransmission_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (h₁ : 17 ≤ z₁) (h₂ : 17 ≤ z₂) :
    kinematicTransmission (mkStandard m z₁ α hm hz₁ hα hα') (mkStandard m z₂ α hm hz₂ hα hα')
      (standardCenterDistance (mkStandard m z₁ α hm hz₁ hα hα')
        (mkStandard m z₂ α hm hz₂ hα hα')) :=
  kinematicTransmission_standard _ _ (standard_design_mkStandard hm hα hα' hz₁ hz₂ h₁ h₂)
    rfl rfl rfl rfl

/-- 任意歯数ペア: すべりなしで回るなら角速度比は歯数比 `z₂ / z₁`。 -/
theorem transmission_ratio_mkStandard (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ω₁ ω₂ : ℝ)
    (hroll : rollingContact (mkStandard m z₁ α hm hz₁ hα hα')
      (mkStandard m z₂ α hm hz₂ hα hα') ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = (z₂ : ℝ) / (z₁ : ℝ) :=
  transmission_ratio_from_kinematics (mkStandard m z₁ α hm hz₁ hα hα')
    (mkStandard m z₂ α hm hz₂ hα hα') ω₁ ω₂ rfl hroll hω₂

/-- 設計歯厚は `s = π m / 2`（標準歯なので転位項は 0）。 -/
theorem pitchToothThickness_mkStandard (hz : 0 < z) :
    pitchToothThickness (mkStandard m z α hm hz hα hα') = Real.pi * m / 2 := by
  unfold pitchToothThickness
  change m * (Real.pi / 2 + 2 * 0 * Real.tan α) - 0 = Real.pi * m / 2
  ring

end MkStandard

end GearMesh2D
