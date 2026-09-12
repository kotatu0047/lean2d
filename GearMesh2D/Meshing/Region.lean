import GearMesh2D.Meshing.Interference
import GearMesh2D.Geometry.OutlineBounds
import GearMesh2D.Tolerance.Hausdorff
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# 領域レベルの非干渉

`Meshing/Interference.lean` の `noTipInterference` は半径の不等式だけを述べて
いて、「歯車が実際に食い込まない」という幾何的な主張とは直接つながっていない。
ここでは各歯車を **点集合** として扱い、集合が交わらないことを証明する。

* `rootCore`     — 歯底円の内側。ここは必ず材料で埋まっている
* `tipEnvelope`  — 歯頂円の内側。歯車の材料はここに収まる
* `noCoreOverlap` — 一方の歯頂包絡と他方の芯が交わらない（領域レベルの非干渉）

標準歯ペアではこの隙間がちょうど **頂隙 `c = 0.25 m`** になる。
-/

namespace GearMesh2D

open GearProfile Metric RigidTransform

/-! ## 歯車の占める領域 -/

/-- 中心 `c` に置いた歯車の芯（歯底円の内側）。ここは必ず材料。 -/
noncomputable def rootCore (g : GearProfile) (c : Point2D) : Set Point2D :=
  closedBall c (dedendumRadius g)

/-- 中心 `c` に置いた歯車の外側包絡（歯頂円の内側）。材料はここに収まる。 -/
noncomputable def tipEnvelope (g : GearProfile) (c : Point2D) : Set Point2D :=
  closedBall c (addendumRadius g)

theorem rootCore_subset_tipEnvelope (g : GearProfile) (c : Point2D) :
    rootCore g c ⊆ tipEnvelope g c :=
  closedBall_subset_closedBall (addendumRadius_gt_dedendumRadius g).le

/-- 領域レベルの非干渉: 互いの歯頂包絡と芯が交わらない。 -/
def noCoreOverlap (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) : Prop :=
  Disjoint (tipEnvelope g₁ c₁) (rootCore g₂ c₂) ∧
    Disjoint (rootCore g₁ c₁) (tipEnvelope g₂ c₂)

/-! ## 距離不等式から領域の分離へ -/

/-- 半径の和が中心間距離より小さければ、2 つの閉球は交わらない。 -/
theorem disjoint_closedBall_of_add_lt_dist {c₁ c₂ : Point2D} {r₁ r₂ : ℝ}
    (h : r₁ + r₂ < dist c₁ c₂) :
    Disjoint (closedBall c₁ r₁) (closedBall c₂ r₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h₁ : dist c₁ p ≤ r₁ := by
    rw [dist_comm]; exact mem_closedBall.mp hp₁
  have h₂ : dist p c₂ ≤ r₂ := mem_closedBall.mp hp₂
  exact absurd ((dist_triangle c₁ p c₂).trans (add_le_add h₁ h₂)) (not_le.mpr h)

/-- **半径方向の隙間があれば領域レベルで非干渉。** -/
theorem noCoreOverlap_of_radial_gap (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    (h₁ : addendumRadius g₁ + dedendumRadius g₂ < dist c₁ c₂)
    (h₂ : dedendumRadius g₁ + addendumRadius g₂ < dist c₁ c₂) :
    noCoreOverlap g₁ g₂ c₁ c₂ :=
  ⟨disjoint_closedBall_of_add_lt_dist h₁, disjoint_closedBall_of_add_lt_dist h₂⟩

/-! ## 頂隙（bottom clearance）

標準歯（`δ = 0`）で転位量の和が 0 のペアでは、歯頂円と相手の歯底円の隙間が
モジュールだけで決まる `c = 0.25 m` になる。 -/

/-- 歯頂円と相手の歯底円の半径方向の隙間。 -/
noncomputable def radialGap (g₁ g₂ : GearProfile) (a : ℝ) : ℝ :=
  a - (addendumRadius g₁ + dedendumRadius g₂)

/-- 標準歯ペアの頂隙は `0.25 m`（転位量は打ち消し合う）。 -/
theorem radialGap_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    radialGap g₁ g₂ (standardCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  unfold radialGap addendumRadius dedendumRadius standardCenterDistance pitchRadius
  rw [h₁, h₄, hΔ₁, ← hm]
  linear_combination (-g₁.module) * hx

/-- 標準歯ペアの逆向きの頂隙も `0.25 m`。 -/
theorem radialGap_standard' (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₂ : g₂.addendumShortening = 0)
    (h₂ : g₁.dedendumOffset = 0) (h₃ : g₂.addendumOffset = 0) :
    radialGap g₂ g₁ (standardCenterDistance g₁ g₂) = 0.25 * g₁.module := by
  unfold radialGap addendumRadius dedendumRadius standardCenterDistance pitchRadius
  rw [h₂, h₃, hΔ₂, ← hm]
  linear_combination (-g₁.module) * hx

/-- **標準歯ペアは領域レベルで非干渉**（中心間距離が標準中心距離のとき）。

頂隙 `0.25 m > 0` があるので、歯頂包絡は相手の芯に届かない。 -/
theorem noCoreOverlap_standard (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0)
    (hdist : dist c₁ c₂ = standardCenterDistance g₁ g₂) :
    noCoreOverlap g₁ g₂ c₁ c₂ := by
  have hgap₁ := radialGap_standard g₁ g₂ hm hx hΔ₁ h₁ h₄
  have hgap₂ := radialGap_standard' g₁ g₂ hm hx hΔ₂ h₂ h₃
  unfold radialGap at hgap₁ hgap₂
  refine noCoreOverlap_of_radial_gap g₁ g₂ c₁ c₂ ?_ ?_ <;> rw [hdist] <;>
    linarith [g₁.module_pos]

/-! ## 歯廓が歯頂包絡に収まること

`tipEnvelope` が単なる近似ではなく、構成した歯廓を実際に囲むことを示す。 -/

/-- 回転させた 1 歯分歯廓の点も歯頂円の内側。 -/
theorem rotatedClosedToothPoint_norm_le (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    ‖rotatedClosedToothPoint g k s‖ ≤ addendumRadius g := by
  have := closedTooth_norm_le g h hd0 hs0 hs4
  rwa [rotatedClosedToothPoint, ← rotatePoint, norm_rotatePoint]

/-- **1 歯分の閉曲線歯廓は歯頂包絡に含まれる。** -/
theorem closedToothCurve_image_subset_tipEnvelope (g : GearProfile)
    (h : ClosedToothHypotheses g) (hd0 : 0 ≤ dedendumRadius g) :
    (closedToothCurve g).image ⊆ tipEnvelope g origin := by
  rintro p ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs4 : s ≤ 4 := hs.2
  simp only [tipEnvelope, mem_closedBall]
  rw [show dist ((closedToothCurve g).γ s) origin = ‖(closedToothCurve g).γ s‖ from
    dist2D_origin _]
  exact closedTooth_norm_le g h hd0 hs0 hs4

/-- **全歯外郭も歯頂包絡に含まれる。** -/
theorem fullGearOutline_image_subset_tipEnvelope (g : GearProfile)
    (h : ClosedToothHypotheses g) (hd0 : 0 ≤ dedendumRadius g) :
    (fullGearOutlineCurve g).image ⊆ tipEnvelope g origin := by
  rintro p ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hsz : s ≤ (g.teeth : ℝ) := hs.2
  simp only [tipEnvelope, mem_closedBall]
  rw [show dist ((fullGearOutlineCurve g).γ s) origin = ‖(fullGearOutlineCurve g).γ s‖ from
    dist2D_origin _]
  -- `k = min ⌊s⌋ (z - 1)` について `k ≤ s ≤ k + 1`
  set k : ℕ := min (Nat.floor s) (g.teeth - 1) with hk
  have hz1 : 1 ≤ g.teeth := g.teeth_pos
  have hkz : (k : ℝ) ≤ (g.teeth : ℝ) - 1 := by
    have : k ≤ g.teeth - 1 := min_le_right _ _
    have hcast : ((g.teeth - 1 : ℕ) : ℝ) = (g.teeth : ℝ) - 1 := by
      rw [Nat.cast_sub hz1, Nat.cast_one]
    exact hcast ▸ (Nat.cast_le.mpr this)
  have hks : (k : ℝ) ≤ s := by
    have : (k : ℝ) ≤ (Nat.floor s : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    exact this.trans (Nat.floor_le hs0)
  have hsk : s ≤ (k : ℝ) + 1 := by
    by_cases hcase : Nat.floor s ≤ g.teeth - 1
    · have hkeq : k = Nat.floor s := min_eq_left hcase
      rw [hkeq]
      exact (Nat.lt_floor_add_one s).le
    · have hkeq : k = g.teeth - 1 := min_eq_right (Nat.le_of_not_le hcase)
      have : (g.teeth : ℝ) - 1 = (k : ℝ) := by
        rw [hkeq, Nat.cast_sub hz1, Nat.cast_one]
      linarith [hsz, this]
  have hlow : (0 : ℝ) ≤ (s - (k : ℝ)) * 4 := by nlinarith
  have hhigh : (s - (k : ℝ)) * 4 ≤ 4 := by nlinarith
  exact rotatedClosedToothPoint_norm_le g h hd0 k hlow hhigh

/-! ## 外郭と相手の芯の分離（領域レベルの主定理） -/

/-- **標準歯ペアでは、一方の全歯外郭が他方の芯に届かない。**

構成した全歯外郭は歯頂包絡に含まれ（`fullGearOutline_image_subset_tipEnvelope`）、
その歯頂包絡は頂隙 `0.25 m > 0` の分だけ相手の芯から離れている。
半径の不等式ではなく、点集合の disjointness として述べた非干渉。 -/
theorem fullGearOutline_disjoint_rootCore (g₁ g₂ : GearProfile) (c₂ : Point2D)
    (h₁ : ClosedToothHypotheses g₁) (hd₁ : 0 ≤ dedendumRadius g₁)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (hd₂ : g₂.dedendumOffset = 0)
    (hdist : dist (origin : Point2D) c₂ = standardCenterDistance g₁ g₂) :
    Disjoint (fullGearOutlineCurve g₁).image (rootCore g₂ c₂) := by
  have hsub := fullGearOutline_image_subset_tipEnvelope g₁ h₁ hd₁
  have hgap := radialGap_standard g₁ g₂ hm hx hΔ₁ ha₁ hd₂
  unfold radialGap at hgap
  refine Set.disjoint_of_subset_left hsub (disjoint_closedBall_of_add_lt_dist ?_)
  rw [hdist]
  linarith [g₁.module_pos]

/-! ## `noTipInterference` との関係 -/

/-- 領域レベルの隙間が両方向とも非負なら、`noTipInterference` が従う。

`noTipInterference` は 2 方向の隙間の **和** に関する条件なので、個別の隙間
条件のほうが強い。中心間距離がピッチ半径の和を超えない（標準中心距離以下で
ある）ことだけ追加で要る。 -/
theorem noTipInterference_of_radialGap (g₁ g₂ : GearProfile) (a : ℝ)
    (ha : a ≤ pitchRadius g₁ + pitchRadius g₂)
    (h₁ : 0 ≤ radialGap g₁ g₂ a) (h₂ : 0 ≤ radialGap g₂ g₁ a) :
    noTipInterference g₁ g₂ a := by
  unfold radialGap at h₁ h₂
  unfold noTipInterference
  rw [← standard_dedendum_depth_eq g₁, ← standard_dedendum_depth_eq g₂]
  linarith

/-! ## 中心距離を固定しない噛み合い述語

`Meshing/Meshes.lean` の `Meshes` は中心距離を標準中心距離 `a₀` に固定する
（公差 0 の許容範囲）ため、角度転位の作用中心距離 `a_w ≠ a₀` では使えない。
ここでは頂隙が両方向とも非負であることを噛み合いの条件とする述語を用意する。

`noTipInterference` が 2 方向の隙間の **和** に関する条件（閾値 `a + a₀`）
なのに対し、`MeshesAt` は各方向を個別に要求する。

* `a = a₀` では和の条件の閾値 `2a₀` と一致するので、`MeshesAt` から
  `noTipInterference` が従う（`MeshesAt.noTipInterference`）。
* `a > a₀` では閾値 `a + a₀` のほうが `2a` より小さく、和の条件は **厳しく
  なりすぎる**。両方向とも頂隙 `0.25 m` を確保した正常なペアでも成り立たなく
  なることがあり、実際 `Theorems/AngleShiftMesh.lean` の角度転位の具体例
  （`x = 0.3` ずつ、`y ≈ 0.563`）がそれに当たる
  （`noTipInterference_working_iff` は `y ≤ 1/2` と同値であることを示す）。

角度転位では `MeshesAt` を使うのはこのため。 -/

/-- 中心距離 `a` で噛み合う（角度転位を含む一般版）。 -/
def MeshesAt (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  0 ≤ radialGap g₁ g₂ a ∧ 0 ≤ radialGap g₂ g₁ a

theorem MeshesAt.symm {g₁ g₂ : GearProfile} {a : ℝ} (h : MeshesAt g₁ g₂ a) :
    MeshesAt g₂ g₁ a := ⟨h.2, h.1⟩

/-- 中心距離がピッチ半径の和を超えなければ、`MeshesAt` から `noTipInterference` が従う。 -/
theorem MeshesAt.noTipInterference {g₁ g₂ : GearProfile} {a : ℝ} (h : MeshesAt g₁ g₂ a)
    (ha : a ≤ pitchRadius g₁ + pitchRadius g₂) : GearMesh2D.noTipInterference g₁ g₂ a :=
  noTipInterference_of_radialGap g₁ g₂ a ha h.1 h.2

/-- 頂隙が正なら領域レベルでも非干渉。 -/
theorem noCoreOverlap_of_radialGap_pos (g₁ g₂ : GearProfile) (c₁ c₂ : Point2D) {a : ℝ}
    (hdist : dist c₁ c₂ = a)
    (h₁ : 0 < radialGap g₁ g₂ a) (h₂ : 0 < radialGap g₂ g₁ a) :
    noCoreOverlap g₁ g₂ c₁ c₂ := by
  unfold radialGap at h₁ h₂
  exact noCoreOverlap_of_radial_gap g₁ g₂ c₁ c₂ (by rw [hdist]; linarith)
    (by rw [hdist]; linarith)

/-- 標準歯ペアは標準中心距離で `MeshesAt` を満たす。 -/
theorem meshesAt_standard (g₁ g₂ : GearProfile)
    (hm : g₁.module = g₂.module)
    (hx : g₁.profileShift + g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    MeshesAt g₁ g₂ (standardCenterDistance g₁ g₂) := by
  have hgap₁ := radialGap_standard g₁ g₂ hm hx hΔ₁ h₁ h₄
  have hgap₂ := radialGap_standard' g₁ g₂ hm hx hΔ₂ h₂ h₃
  exact ⟨by rw [hgap₁]; linarith [g₁.module_pos], by rw [hgap₂]; linarith [g₁.module_pos]⟩

end GearMesh2D
