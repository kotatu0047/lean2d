import GearMesh2D.Meshing.InternalMesh
import GearMesh2D.Tolerance.ToothThickness

/-!
# 遊星歯車機構

太陽歯車（サン）・遊星歯車（プラネット）・内歯車（リング）とキャリヤからなる
機構。外歯どうし（サン↔プラネット）と内歯（プラネット↔リング）の両方の
かみ合いを使うので、`Meshing/InternalMesh.lean` の上に組み立てられる。

* **同心条件** — サン↔プラネットとリング↔プラネットの中心距離が一致
  （`z_r = z_s + 2 z_p`）
* **隣接条件** — 隣り合うプラネットの歯頂円が重ならない
* **等配条件** — `N` 個のプラネットを等間隔に置ける（`N ∣ z_s + z_r`）
* **Willis の式** — `z_s ω_s + z_r ω_r = (z_s + z_r) ω_c`
-/

namespace GearMesh2D

open GearProfile Metric

/-! ## 同心条件 -/

/-- 同心条件: サン↔プラネットの中心距離とリング↔プラネットの中心距離が一致する。 -/
def concentricCondition (s p r : GearProfile) : Prop :=
  standardCenterDistance s p = internalCenterDistance p r

/-- **同心条件は歯数条件 `z_r = z_s + 2 z_p` と同値。** -/
theorem concentricCondition_iff (s p r : GearProfile) (hm : s.module = p.module) :
    concentricCondition s p r ↔ (r.teeth : ℝ) = (s.teeth : ℝ) + 2 * (p.teeth : ℝ) := by
  have hm0 := s.module_pos
  unfold concentricCondition standardCenterDistance internalCenterDistance
  rw [← hm]
  constructor <;> intro h
  · have := mul_left_cancel₀ hm0.ne' (by linarith [h] :
      s.module * ((s.teeth : ℝ) + (p.teeth : ℝ)) =
        s.module * ((r.teeth : ℝ) - (p.teeth : ℝ)))
    linarith
  · rw [h]
    ring

/-- 同心条件が成り立つときの共通の中心距離。 -/
theorem concentricCondition_centerDistance (s p r : GearProfile)
    (h : concentricCondition s p r) :
    internalCenterDistance p r = s.module * ((s.teeth : ℝ) + (p.teeth : ℝ)) / 2 :=
  h.symm

/-! ## 隣接条件

`N` 個のプラネットを半径 `a` の円周上に等間隔に置くと、隣どうしの中心間距離は
`2 a sin(π/N)`。歯頂円が重ならない条件はこれが `2 r_a` を超えること。 -/

/-- 半径 `a` の円周上、角度 `2π/N` 離れた 2 つのプラネットの中心。 -/
noncomputable def planetCenter (a : ℝ) (N k : ℕ) : Point2D :=
  circularArcPoint a (2 * Real.pi * (k : ℝ) / (N : ℝ))

/-- **隣り合うプラネットの中心間距離は `2 a sin(π/N)`。** -/
theorem dist_planetCenter_succ (a : ℝ) (N k : ℕ) (ha : 0 ≤ a) (hN : 0 < N) :
    dist2D (planetCenter a N (k + 1)) (planetCenter a N k) =
      2 * a * |Real.sin (Real.pi / (N : ℝ))| := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold planetCenter
  rw [dist2D_circularArcPoint a _ _ ha]
  congr 2
  push_cast
  field_simp
  ring_nf

/-- 隣接条件: 隣り合うプラネットの歯頂円が重ならない。 -/
def neighborCondition (p : GearProfile) (a : ℝ) (N : ℕ) : Prop :=
  addendumRadius p < a * Real.sin (Real.pi / (N : ℝ))

/-- **隣接条件が成り立てば、隣り合うプラネットの歯頂包絡は交わらない。** -/
theorem planet_tipEnvelope_disjoint (p : GearProfile) (a : ℝ) (N k : ℕ) (ha : 0 ≤ a)
    (hN : 0 < N) (hsin : 0 ≤ Real.sin (Real.pi / (N : ℝ)))
    (h : neighborCondition p a N) :
    Disjoint (tipEnvelope p (planetCenter a N (k + 1))) (tipEnvelope p (planetCenter a N k)) := by
  refine disjoint_closedBall_of_add_lt_dist ?_
  have hd : dist (planetCenter a N (k + 1)) (planetCenter a N k) =
      2 * a * |Real.sin (Real.pi / (N : ℝ))| := dist_planetCenter_succ a N k ha hN
  rw [hd, abs_of_nonneg hsin]
  unfold neighborCondition at h
  linarith

/-! ## 等配条件 -/

/-- 等配条件: `N` 個のプラネットを等間隔に配置できる（`N ∣ z_s + z_r`）。 -/
def equalSpacingCondition (s r : GearProfile) (N : ℕ) : Prop :=
  N ∣ s.teeth + r.teeth

/-! ## Willis の式（伝達比） -/

/-- Willis の式: `z_s ω_s + z_r ω_r = (z_s + z_r) ω_c`。 -/
def willisRelation (s r : GearProfile) (ωs ωr ωc : ℝ) : Prop :=
  (s.teeth : ℝ) * ωs + (r.teeth : ℝ) * ωr = ((s.teeth : ℝ) + (r.teeth : ℝ)) * ωc

/-- **キャリヤ基準の 2 つのかみ合い関係から Willis の式が導かれる。**

キャリヤから見ればサン↔プラネットは外歯ペア（逆回転）、
プラネット↔リングは内歯ペア（同回転）。 -/
theorem willisRelation_of_relative (s p r : GearProfile) (ωs ωp ωr ωc : ℝ)
    (hsp : (s.teeth : ℝ) * (ωs - ωc) = -((p.teeth : ℝ) * (ωp - ωc)))
    (hpr : (p.teeth : ℝ) * (ωp - ωc) = (r.teeth : ℝ) * (ωr - ωc)) :
    willisRelation s r ωs ωr ωc := by
  unfold willisRelation
  linarith

/-- **リング固定なら `z_s ω_s = (z_s + z_r) ω_c`**（減速比 `1 + z_r/z_s`）。 -/
theorem carrier_speed_of_ring_fixed (s r : GearProfile) (ωs ωc : ℝ)
    (h : willisRelation s r ωs 0 ωc) :
    (s.teeth : ℝ) * ωs = ((s.teeth : ℝ) + (r.teeth : ℝ)) * ωc := by
  unfold willisRelation at h
  linarith

/-- リング固定時の減速比 `ω_s / ω_c = 1 + z_r / z_s`。 -/
theorem speedRatio_of_ring_fixed (s r : GearProfile) (ωs ωc : ℝ)
    (h : willisRelation s r ωs 0 ωc) (hωc : ωc ≠ 0) :
    ωs / ωc = 1 + (r.teeth : ℝ) / (s.teeth : ℝ) := by
  have hs : (0 : ℝ) < (s.teeth : ℝ) := by exact_mod_cast s.teeth_pos
  have hkey := carrier_speed_of_ring_fixed s r ωs ωc h
  field_simp
  linarith [hkey]

/-- **キャリヤ固定なら `ω_s / ω_r = - z_r / z_s`**（逆回転）。 -/
theorem ratio_of_carrier_fixed (s r : GearProfile) (ωs ωr : ℝ)
    (h : willisRelation s r ωs ωr 0) :
    (s.teeth : ℝ) * ωs = -((r.teeth : ℝ) * ωr) := by
  unfold willisRelation at h
  linarith

end GearMesh2D
