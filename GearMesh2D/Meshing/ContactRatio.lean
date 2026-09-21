import GearMesh2D.Meshing.NoRadialInterference

/-!
# かみあい率（contact ratio）

`NoRadialInterference` は歯頂円と歯底円の半径関係で噛み合いを判定するだけで、回転に伴って
歯が次々と噛み合っていくことは扱っていなかった。ここでは作用線上の接触区間を
モデル化し、**かみあい率 `ε ≥ 1` なら常に少なくとも 1 対の歯が接触している**
ことを証明する。

## モデル

involute 歯車の接触点は、両基円の共通接線（作用線）上を等速で動く。

* かみあい長さ `L_a = √(r_a1² - r_b1²) + √(r_a2² - r_b2²) - a sin α_w`
  — 1 対の歯が接触している区間の長さ
* 基礎円ピッチ `p_b = π m cos α = 2π r_b / z`
  — 隣り合う歯の接触区間の間隔
* かみあい率 `ε = L_a / p_b`

歯 `k` の接触区間を作用線上の `[k p_b, k p_b + L_a]` とすると、`ε ≥ 1` は
これらが実数直線を覆うことと同値で、そのとき接触が途切れない。

`ε ≥ 2` なら常に 2 対以上が接触している（`two_contacts_of_two_le_contactRatio`）。

## 区間モデルの根拠

接触点が作用線上を等速で動くこと、および 1 歯分の回転が基礎円ピッチに対応する
ことは `Meshing/LineOfAction.lean` で involute の幾何から導出してある
（`contactPos_add_toothPitchAngle`）。ここでの区間モデルはその帰結を
接触区間の言葉に言い換えたもの。
-/

namespace GearMesh2D

open GearProfile

/-! ## 基礎円ピッチ -/

/-- 基礎円ピッチ `p_b = π m cos α`。基円上での歯のピッチ。 -/
noncomputable def basePitch (g : GearProfile) : ℝ :=
  Real.pi * g.module * Real.cos g.pressureAngle

/-- 基礎円ピッチは基円の周長を歯数で割ったもの。 -/
theorem basePitch_eq_baseCircumference_div_teeth (g : GearProfile) :
    basePitch g = 2 * Real.pi * baseRadius g / (g.teeth : ℝ) := by
  have hz : (g.teeth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.teeth_pos.ne'
  unfold basePitch baseRadius pitchRadius
  field_simp

theorem basePitch_pos (g : GearProfile) : 0 < basePitch g := by
  have hcos : 0 < Real.cos g.pressureAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [g.pressureAngle_pos, Real.pi_pos],
      g.pressureAngle_lt_pi_div_two⟩
  unfold basePitch
  exact mul_pos (mul_pos Real.pi_pos g.module_pos) hcos

/-- 同一モジュール・同一圧力角なら基礎円ピッチも等しい（噛み合いの必要条件）。 -/
theorem basePitch_eq (g₁ g₂ : GearProfile) (hm : g₁.module = g₂.module)
    (hα : g₁.pressureAngle = g₂.pressureAngle) : basePitch g₁ = basePitch g₂ := by
  unfold basePitch
  rw [hm, hα]

/-! ## かみあい長さとかみあい率 -/

/-- 作用線上でその歯車が接触に寄与する長さ `√(r_a² - r_b²)`。 -/
noncomputable def approachLength (g : GearProfile) : ℝ :=
  Real.sqrt (addendumRadius g ^ 2 - baseRadius g ^ 2)

theorem approachLength_nonneg (g : GearProfile) : 0 ≤ approachLength g :=
  Real.sqrt_nonneg _

/-- かみあい長さ `L_a = √(r_a1² - r_b1²) + √(r_a2² - r_b2²) - a sin α_w`。 -/
noncomputable def lengthOfAction (g₁ g₂ : GearProfile) (a αw : ℝ) : ℝ :=
  approachLength g₁ + approachLength g₂ - a * Real.sin αw

/-- かみあい率 `ε = L_a / p_b`。 -/
noncomputable def contactRatio (g₁ g₂ : GearProfile) (a αw : ℝ) : ℝ :=
  lengthOfAction g₁ g₂ a αw / basePitch g₁

theorem one_le_contactRatio_iff (g₁ g₂ : GearProfile) (a αw : ℝ) :
    1 ≤ contactRatio g₁ g₂ a αw ↔ basePitch g₁ ≤ lengthOfAction g₁ g₂ a αw := by
  unfold contactRatio
  rw [le_div_iff₀ (basePitch_pos g₁), one_mul]

theorem le_contactRatio_iff (g₁ g₂ : GearProfile) (a αw : ℝ) (n : ℝ) :
    n ≤ contactRatio g₁ g₂ a αw ↔ n * basePitch g₁ ≤ lengthOfAction g₁ g₂ a αw := by
  unfold contactRatio
  rw [le_div_iff₀ (basePitch_pos g₁)]

/-! ## 標準歯ならかみあい率は 1 以上

これは設計者が経験則で知っていることだが、証明しておくと `#mesh` が
「かみ合う」の強いほうを言えるようになる。

鍵は `√(r_a² − r_b²)` を直接評価せず、**1 枚ぶんに分けて**下から押さえる点。
`a₀ sin α = (r_p₁ + r_p₂) sin α` は歯車ごとに `r_p sin α` へ分かれ、基礎円ピッチ
`p_b` も半分ずつに分けられるので、各歯車について

`r_p sin α + p_b / 2 ≤ √(r_a² − r_b²)`

を示せば、足して `p_b ≤ L_a` がそのまま出る。左辺を二乗して整理すると
`sin² + cos² = 1` で `r_p² sin²α` が両辺から消え、残るのは歯数についての
**一次不等式**になる。 -/

/-- 標準歯 1 枚ぶんの `approachLength` の下界。

二乗して `r_a = r_p + m`, `r_b = r_p cos α` を入れると
`π m cos α · r_p sin α + π² m² cos²α/4 ≤ 2 r_p m + m²` に落ち、
`r_p = m z / 2` を使うと仮定 `hz` そのものになる。 -/
theorem le_approachLength_of_standard (g : GearProfile)
    (hx : g.profileShift = 0) (hΔ : g.addendumShortening = 0) (ha : g.addendumOffset = 0)
    (hz : Real.pi ^ 2 * Real.cos g.pressureAngle ^ 2 / 2 - 2
        ≤ (g.teeth : ℝ) * (2 - Real.pi * Real.sin g.pressureAngle * Real.cos g.pressureAngle)) :
    pitchRadius g * Real.sin g.pressureAngle + basePitch g / 2 ≤ approachLength g := by
  set α := g.pressureAngle with hαdef
  have hm : 0 < g.module := g.module_pos
  have hc : 0 < Real.cos α := cos_pressureAngle_pos g
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi g.pressureAngle_pos
    (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos])
  have hrp : pitchRadius g = g.module * (g.teeth : ℝ) / 2 := rfl
  have hra : addendumRadius g = pitchRadius g + g.module := by
    unfold addendumRadius; rw [hx, hΔ, ha]; ring
  have hrb : baseRadius g = pitchRadius g * Real.cos α := rfl
  have hpyth : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hrppos : 0 < pitchRadius g := pitchRadius_pos g
  -- 二乗した不等式
  have hsq : (pitchRadius g * Real.sin α + basePitch g / 2) ^ 2
      ≤ addendumRadius g ^ 2 - baseRadius g ^ 2 := by
    have hbp : basePitch g = Real.pi * g.module * Real.cos α := rfl
    have hkey : pitchRadius g * (2 - Real.pi * Real.sin α * Real.cos α)
        ≥ g.module * (Real.pi ^ 2 * Real.cos α ^ 2 / 4 - 1) := by
      have hstep : (0 : ℝ) ≤ (g.teeth : ℝ) * (2 - Real.pi * Real.sin α * Real.cos α) / 2
          - (Real.pi ^ 2 * Real.cos α ^ 2 / 4 - 1) := by linarith
      have hmul := mul_nonneg hm.le hstep
      rw [hrp]
      nlinarith [hmul]
    have hbr : 0 ≤ pitchRadius g * (2 - Real.pi * Real.sin α * Real.cos α)
        - g.module * (Real.pi ^ 2 * Real.cos α ^ 2 / 4 - 1) := by linarith
    have hmbr := mul_nonneg hm.le hbr
    have hcirc : pitchRadius g ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) = pitchRadius g ^ 2 := by
      rw [hpyth]; ring
    rw [hra, hrb, hbp]
    nlinarith [hmbr, hcirc]
  have hlhs : 0 ≤ pitchRadius g * Real.sin α + basePitch g / 2 := by
    have : 0 < basePitch g := basePitch_pos g
    positivity
  unfold approachLength
  rw [show pitchRadius g * Real.sin α + basePitch g / 2
      = Real.sqrt ((pitchRadius g * Real.sin α + basePitch g / 2) ^ 2) from
    (Real.sqrt_sq hlhs).symm]
  exact Real.sqrt_le_sqrt hsq

/-- **標準歯ペアのかみあい率は 1 以上。**

各歯車について `hz`（歯数についての一次不等式）を満たせばよい。`α = 20°` なら
`z ≥ 3` で足りるので、切下げ限界 `z ≥ 17` を通る設計は必ず満たす。 -/
theorem one_le_contactRatio_of_standard (g₁ g₂ : GearProfile)
    (hmod : g₁.module = g₂.module) (hang : g₁.pressureAngle = g₂.pressureAngle)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (ha₂ : g₂.addendumOffset = 0)
    (hz₁ : Real.pi ^ 2 * Real.cos g₁.pressureAngle ^ 2 / 2 - 2
        ≤ (g₁.teeth : ℝ) * (2 - Real.pi * Real.sin g₁.pressureAngle * Real.cos g₁.pressureAngle))
    (hz₂ : Real.pi ^ 2 * Real.cos g₂.pressureAngle ^ 2 / 2 - 2
        ≤ (g₂.teeth : ℝ) * (2 - Real.pi * Real.sin g₂.pressureAngle * Real.cos g₂.pressureAngle)) :
    1 ≤ contactRatio g₁ g₂ (standardCenterDistance g₁ g₂) g₁.pressureAngle := by
  rw [one_le_contactRatio_iff]
  have h₁ := le_approachLength_of_standard g₁ hx₁ hΔ₁ ha₁ hz₁
  have h₂ := le_approachLength_of_standard g₂ hx₂ hΔ₂ ha₂ hz₂
  have hcd : standardCenterDistance g₁ g₂ = pitchRadius g₁ + pitchRadius g₂ := by
    unfold standardCenterDistance pitchRadius
    rw [hmod]; ring
  have hbp : basePitch g₂ = basePitch g₁ := (basePitch_eq g₁ g₂ hmod hang).symm
  rw [← hang] at h₂
  unfold lengthOfAction
  rw [hcd]
  rw [hbp] at h₂
  linarith

/-- 数値の上界だけから `hz` を落とす版。

生成側（`GearCad`）は `π`・`sin α`・`cos α` を外向きに丸めた上界しか持たない
ので、そのまま使える形にしておく。歯数についての不等式は上界どうしで書けば
安全側に倒れる。 -/
theorem one_le_contactRatio_of_standard_of_bounds (g₁ g₂ : GearProfile)
    (hmod : g₁.module = g₂.module) (hang : g₁.pressureAngle = g₂.pressureAngle)
    (hx₁ : g₁.profileShift = 0) (hx₂ : g₂.profileShift = 0)
    (hΔ₁ : g₁.addendumShortening = 0) (hΔ₂ : g₂.addendumShortening = 0)
    (ha₁ : g₁.addendumOffset = 0) (ha₂ : g₂.addendumOffset = 0)
    {piHi sHi cHi : ℝ}
    (hpi : Real.pi ≤ piHi) (hsHi : Real.sin g₁.pressureAngle ≤ sHi)
    (hcHi : Real.cos g₁.pressureAngle ≤ cHi) (hs0 : 0 ≤ sHi) (hc0 : 0 ≤ cHi)
    (hz₁ : piHi ^ 2 * cHi ^ 2 / 2 - 2 ≤ (g₁.teeth : ℝ) * (2 - piHi * sHi * cHi))
    (hz₂ : piHi ^ 2 * cHi ^ 2 / 2 - 2 ≤ (g₂.teeth : ℝ) * (2 - piHi * sHi * cHi)) :
    1 ≤ contactRatio g₁ g₂ (standardCenterDistance g₁ g₂) g₁.pressureAngle := by
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hc : 0 < Real.cos g₁.pressureAngle := cos_pressureAngle_pos g₁
  have hs : 0 < Real.sin g₁.pressureAngle := Real.sin_pos_of_pos_of_lt_pi g₁.pressureAngle_pos
    (by linarith [g₁.pressureAngle_lt_pi_div_two, Real.pi_pos])
  have hpiHi0 : (0 : ℝ) ≤ piHi := le_trans hpi0 hpi
  -- 上界どうしの積は真の積以上（1 段ずつ掛ける）
  have hps : Real.pi * Real.sin g₁.pressureAngle ≤ piHi * sHi :=
    mul_le_mul hpi hsHi hs.le hpiHi0
  have hprod : Real.pi * Real.sin g₁.pressureAngle * Real.cos g₁.pressureAngle
      ≤ piHi * sHi * cHi :=
    mul_le_mul hps hcHi hc.le (mul_nonneg hpiHi0 hs0)
  have hsqle : Real.pi ^ 2 * Real.cos g₁.pressureAngle ^ 2 ≤ piHi ^ 2 * cHi ^ 2 := by
    have h1 : Real.pi ^ 2 ≤ piHi ^ 2 := by nlinarith
    have h2 : Real.cos g₁.pressureAngle ^ 2 ≤ cHi ^ 2 := by nlinarith [hc.le]
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  refine one_le_contactRatio_of_standard g₁ g₂ hmod hang hx₁ hx₂ hΔ₁ hΔ₂ ha₁ ha₂ ?_ ?_
  · have hz : (0 : ℝ) ≤ (g₁.teeth : ℝ) := Nat.cast_nonneg _
    have hgap := mul_nonneg hz (sub_nonneg.mpr hprod)
    linarith [hz₁, hsqle, hgap]
  · rw [← hang]
    have hz : (0 : ℝ) ≤ (g₂.teeth : ℝ) := Nat.cast_nonneg _
    have hgap := mul_nonneg hz (sub_nonneg.mpr hprod)
    linarith [hz₂, hsqle, hgap]

/-! ## 接触区間の被覆

歯 `k` は作用線上の `[k p_b, k p_b + L_a]` で接触している。 -/

/-- 歯 `k` の接触区間。 -/
def contactInterval (p_b len : ℝ) (k : ℤ) : Set ℝ :=
  Set.Icc ((k : ℝ) * p_b) ((k : ℝ) * p_b + len)

/-- `⌊t / p_b⌋` が与える区間の端点評価。 -/
theorem floor_div_mul_bounds {p_b : ℝ} (hp : 0 < p_b) (t : ℝ) :
    ((⌊t / p_b⌋ : ℤ) : ℝ) * p_b ≤ t ∧ t < (((⌊t / p_b⌋ : ℤ) : ℝ) + 1) * p_b := by
  constructor
  · calc ((⌊t / p_b⌋ : ℤ) : ℝ) * p_b ≤ (t / p_b) * p_b :=
        mul_le_mul_of_nonneg_right (Int.floor_le (t / p_b)) hp.le
      _ = t := by field_simp
  · calc t = (t / p_b) * p_b := by field_simp
      _ < (((⌊t / p_b⌋ : ℤ) : ℝ) + 1) * p_b :=
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / p_b)) hp

/-- **接触区間が実数直線を覆う十分条件は `p_b ≤ len`。**

かみあい率が 1 以上、という条件そのもの。 -/
theorem exists_mem_contactInterval {p_b len : ℝ} (hp : 0 < p_b) (h : p_b ≤ len) (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval p_b len k := by
  obtain ⟨hlo, hhi⟩ := floor_div_mul_bounds hp t
  exact ⟨⌊t / p_b⌋, hlo, by nlinarith [hhi, h]⟩

/-- `2 p_b ≤ len` なら、隣り合う 2 つの接触区間が同時に `t` を含む。 -/
theorem exists_two_mem_contactInterval {p_b len : ℝ} (hp : 0 < p_b) (h : 2 * p_b ≤ len) (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval p_b len k ∧ t ∈ contactInterval p_b len (k - 1) := by
  obtain ⟨hlo, hhi⟩ := floor_div_mul_bounds hp t
  refine ⟨⌊t / p_b⌋, ⟨hlo, by nlinarith [hhi, h]⟩, ?_, ?_⟩ <;> push_cast <;> nlinarith [hlo, hhi, h]

/-- **かみあい率が 1 以上なら、作用線上のどの位置でも少なくとも 1 対の歯が接触する。**

伝達が途切れないことの形式化。 -/
theorem exists_contact_of_one_le_contactRatio (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : 1 ≤ contactRatio g₁ g₂ a αw) (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) k :=
  exists_mem_contactInterval (basePitch_pos g₁) ((one_le_contactRatio_iff g₁ g₂ a αw).mp h) t

/-- **かみあい率が 2 以上なら、常に 2 対以上の歯が接触している。** -/
theorem two_contacts_of_two_le_contactRatio (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : 2 ≤ contactRatio g₁ g₂ a αw) (t : ℝ) :
    ∃ k : ℤ, t ∈ contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) k ∧
      t ∈ contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) (k - 1) :=
  exists_two_mem_contactInterval (basePitch_pos g₁)
    ((le_contactRatio_iff g₁ g₂ a αw 2).mp h) t

/-! ## 回転角との対応

involute 歯車では、歯車 1 が角 `θ` 回ると接触点は作用線上を `r_b θ` だけ進む
（involute の定義から、基円上の巻き出し長がそのまま作用線上の移動量になる）。
したがって 1 歯分の回転 `2π/z` はちょうど基礎円ピッチ `p_b` の移動に対応する。 -/

/-- 歯車 1 の回転角 `θ` に対応する、作用線上の接触点の位置。 -/
noncomputable def contactPointParam (g : GearProfile) (θ : ℝ) : ℝ :=
  baseRadius g * θ

/-- 1 歯分の回転角。 -/
noncomputable def toothPitchAngle (g : GearProfile) : ℝ :=
  2 * Real.pi / (g.teeth : ℝ)

/-- **1 歯分回ると接触点はちょうど基礎円ピッチだけ進む。**

区間モデル（`contactInterval` の間隔が `p_b`）と回転運動の対応。 -/
theorem contactPointParam_add_toothPitchAngle (g : GearProfile) (θ : ℝ) :
    contactPointParam g (θ + toothPitchAngle g) = contactPointParam g θ + basePitch g := by
  have hz : (g.teeth : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.teeth_pos.ne'
  unfold contactPointParam toothPitchAngle basePitch baseRadius pitchRadius
  field_simp

/-- **かみあい率が 1 以上なら、歯車 1 のどの回転角でも接触している歯対がある。**

`exists_contact_of_one_le_contactRatio` を回転角の言葉で述べ直したもの。 -/
theorem exists_contact_at_angle (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : 1 ≤ contactRatio g₁ g₂ a αw) (θ : ℝ) :
    ∃ k : ℤ, contactPointParam g₁ θ ∈
      contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) k :=
  exists_contact_of_one_le_contactRatio g₁ g₂ a αw h (contactPointParam g₁ θ)

/-- かみあい率が 2 以上なら、どの回転角でも 2 対以上が接触している。 -/
theorem two_contacts_at_angle (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : 2 ≤ contactRatio g₁ g₂ a αw) (θ : ℝ) :
    ∃ k : ℤ, contactPointParam g₁ θ ∈
        contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) k ∧
      contactPointParam g₁ θ ∈
        contactInterval (basePitch g₁) (lengthOfAction g₁ g₂ a αw) (k - 1) :=
  two_contacts_of_two_le_contactRatio g₁ g₂ a αw h (contactPointParam g₁ θ)

end GearMesh2D
