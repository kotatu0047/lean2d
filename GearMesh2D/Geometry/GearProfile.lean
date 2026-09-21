import GearMesh2D.Geometry.Involute
import GearMesh2D.Geometry.Transform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Cast.Basic

/-!
# 2D 歯車プロファイル

外歯車の**設計**パラメータと involute 1 歯分の曲線。転位（`profileShift`）、
歯末のたけ減少（`addendumShortening`）、設計上の歯厚減少（`toothThinning`）を
持つので、標準歯はこの構造の `x = Δy = Δs = 0` の場合にあたる。

**ここにあるのは設計だけである。**作った現物の歯形が設計からどれだけずれるかは
`Tolerance/ActualFlank.lean` の `ActualRightFlank`（設計の歯面の近くにある連続
曲線）が持ち、工程の誤差は `GearCad` の `ProcessSpec` が持つ。現物にモジュールや
転位係数は存在しないので、3 つを同じ型に混ぜない。

`addendumOffset` / `dedendumOffset` は現物の誤差ではなく、**設計側で歯先・歯底の
半径を標準からずらす量**である（歯先を落とす、歯底を深く切る）。半径方向の
工程公差は別のチャンネル（`L_radial`）で、`NoRadialInterferenceWithTolerance` が受け取る。
-/

namespace GearMesh2D

/-- 2D 外歯車の設計パラメータと involute 1 歯分の曲線。 -/
structure GearProfile where
  /-- モジュール [mm]。 -/
  module : ℝ
  /-- 歯数。 -/
  teeth : ℕ
  /-- 圧力角 [rad]。 -/
  pressureAngle : ℝ
  /-- 歯先円半径を標準からずらす量 [mm]（標準歯では 0）。

  **設計値であって製造誤差ではない。**歯先を落とす設計などに使う。現物の
  半径のばらつきは工程側の `L_radial` で扱う。 -/
  addendumOffset : ℝ
  /-- 歯底円半径を標準からずらす量 [mm]（標準歯では 0）。 -/
  dedendumOffset : ℝ
  /-- 歯切り量係数 `x`（標準歯では 0）。 -/
  profileShift : ℝ := 0
  /-- 設計上の歯厚減少 `Δs` [mm]（バックラッシュを作るために歯を薄く切る量）。

  JIS が歯厚許容差を負に取るのと同じもの。`0` なら理論歯厚ちょうどで、
  ノミナルどうしのバックラッシュが 0 になる。 -/
  toothThinning : ℝ := 0
  /-- 歯末のたけ減少係数 `Δy`。

  角度転位（`x₁ + x₂ ≠ 0`）では作用中心距離が広がるので、頂隙を `0.25 m` に
  保つために歯先を `m Δy` だけ詰める。標準歯・高さ転位では 0。 -/
  addendumShortening : ℝ := 0
  /-- 1 歯分の involute 曲線。 -/
  toothCurve : ParamCurve
  module_pos : 0 < module
  teeth_pos : 0 < teeth
  pressureAngle_pos : 0 < pressureAngle
  pressureAngle_lt_pi_div_two : pressureAngle < Real.pi / 2
  /-- 歯高が正であること（偏差が標準歯高を壊さない）。 -/
  tooth_profile_valid : dedendumOffset - addendumOffset < module * (2.25 - addendumShortening)
  /-- **歯先円がピッチ円より外側にあること。**

  `addendumRadius = pitchRadius + module (1 + x − Δy) + δ_a` なので、これは
  `pitchRadius ≤ addendumRadius` と同値である（`pitchRadius_le_addendumRadius`）。

  `pitchRadius` や `addendumRadius` を使わず**生の不等式**で書いてあるのは、
  構成時に `norm_num` だけで潰せるようにするため。定義を展開しないと進まない
  形にすると、歯車を 1 つ作るたびに補題が要る。

  これが無いと `involuteTMax` がジャンク値（`r_a < r_b` のときの `0`）になり
  うるので、以前は使う側が `pitchRadius g ≤ addendumRadius g` を仮説として
  持ち回っていた。構造体に入れると 24 個の仮説が消える。 -/
  addendum_valid : 0 ≤ module * (1 + profileShift - addendumShortening) + addendumOffset

namespace GearProfile

open RigidTransform (origin)

/-- ピッチ半径 `r_p = m * z / 2`。 -/
noncomputable def pitchRadius (g : GearProfile) : ℝ :=
  g.module * g.teeth / 2

/-- 基円半径 `r_b = r_p * cos(α)`。 -/
noncomputable def baseRadius (g : GearProfile) : ℝ :=
  pitchRadius g * Real.cos g.pressureAngle

/-- 歯頂円半径 `r_a = r_p + m (1 + x - Δy) + δ_a`。 -/
noncomputable def addendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g + g.module * (1 + g.profileShift - g.addendumShortening) + g.addendumOffset

/-- 歯底円半径 `r_d = r_p - m (1.25 - x) + δ_d`。 -/
noncomputable def dedendumRadius (g : GearProfile) : ℝ :=
  pitchRadius g - g.module * (1.25 - g.profileShift) + g.dedendumOffset

@[simp] theorem addendumRadius_of_profileShift_zero (g : GearProfile) (h : g.profileShift = 0)
    (h' : g.addendumShortening = 0) :
    addendumRadius g = pitchRadius g + g.module + g.addendumOffset := by
  unfold addendumRadius; rw [h, h']; ring

@[simp] theorem dedendumRadius_of_profileShift_zero (g : GearProfile) (h : g.profileShift = 0) :
    dedendumRadius g = pitchRadius g - 1.25 * g.module + g.dedendumOffset := by
  unfold dedendumRadius; rw [h]; ring

/-- involute パラメータの上限。歯先円との交点をとる `t`。

**近似ではなく厳密である。**involute の極形式は `r = r_b √(1 + t²)` なので、
`r = r_a` を `t` について解くと `t = √((r_a/r_b)² − 1)` がそのまま出る。

⚠️ **`r_a < r_b` のときはジャンク値 `0` を返す。**Mathlib の `Real.sqrt` は
負の引数に `0` を返すからで、この場合 `involuteTMax` は歯先円との交点を表さない
（歯先円が基円の内側にあり、そもそも involute 歯形が存在しない）。意味のある値で
あることを使う定理は `pitchRadius g ≤ addendumRadius g` を仮定して
`involuteTMax_pos` を経由すること。`involuteTMax_nonneg` はこの仮定なしでも
成り立つが、**それはジャンク値でも成り立つという意味でしかない**。 -/
noncomputable def involuteTMax (g : GearProfile) : ℝ :=
  Real.sqrt ((addendumRadius g / baseRadius g) ^ 2 - 1)

/-- `involuteTMax` は常に非負。

`Real.sqrt` の値域からすぐ出るので、`r_a < r_b` のジャンク値 `0` でも成り立つ。
**したがってこれは「歯形が存在する」ことを何も言っていない。**曲線の構築
（`mkStandardToothCurve`）が `tMin ≤ tMax` を要求するのを満たすためだけの補題で、
交点として意味があることは `involuteTMax_pos` が担う。 -/
theorem involuteTMax_nonneg (g : GearProfile) : 0 ≤ involuteTMax g := by
  unfold involuteTMax
  exact Real.sqrt_nonneg _

/-- 標準 involute 1 歯分曲線を構築する。 -/
noncomputable def mkStandardToothCurve (g : GearProfile) : ParamCurve :=
  involuteCurve (baseRadius g) 0 (involuteTMax g) (involuteTMax_nonneg g)

theorem pitchRadius_nonneg (g : GearProfile) : 0 ≤ pitchRadius g := by
  unfold pitchRadius
  apply div_nonneg
  · exact mul_nonneg (le_of_lt g.module_pos) (Nat.cast_nonneg _)
  · norm_num

/-! ## 構造体のフィールドから無条件に出る正値性

`0 < r_b` や `0 < r_p` は、モジュール・歯数・圧力角の制約（`module_pos`,
`teeth_pos`, `pressureAngle_pos`, `pressureAngle_lt_pi_div_two`）から直接出る。
以前はこれらを仮説として持ち回っていたが、無条件に証明できるので不要。 -/

/-- 圧力角の余弦は正（`0 < α < π/2`）。 -/
theorem cos_pressureAngle_pos (g : GearProfile) : 0 < Real.cos g.pressureAngle :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [g.pressureAngle_pos, Real.pi_pos], g.pressureAngle_lt_pi_div_two⟩

/-- 圧力角の余弦は 1 未満（`α > 0`）。 -/
theorem cos_pressureAngle_lt_one (g : GearProfile) : Real.cos g.pressureAngle < 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
    (by linarith [g.pressureAngle_lt_pi_div_two, Real.pi_pos]) g.pressureAngle_pos
  simpa using this

theorem pitchRadius_pos (g : GearProfile) : 0 < pitchRadius g := by
  have hz : (0 : ℝ) < (g.teeth : ℝ) := Nat.cast_pos.mpr g.teeth_pos
  have hm := g.module_pos
  unfold pitchRadius
  positivity

theorem pitchRadius_ne_zero (g : GearProfile) : pitchRadius g ≠ 0 := (pitchRadius_pos g).ne'

/-- **基円半径は無条件に正。**`r_b = r_p cos α` で、両方とも正。 -/
theorem baseRadius_pos (g : GearProfile) : 0 < baseRadius g :=
  mul_pos (pitchRadius_pos g) (cos_pressureAngle_pos g)

theorem baseRadius_ne_zero (g : GearProfile) : baseRadius g ≠ 0 := (baseRadius_pos g).ne'

/-- 基円半径はピッチ半径より **真に** 小さい（`cos α < 1`）。 -/
theorem baseRadius_lt_pitchRadius (g : GearProfile) : baseRadius g < pitchRadius g := by
  have hp := pitchRadius_pos g
  have hc := cos_pressureAngle_lt_one g
  unfold baseRadius
  nlinarith

/-- **歯先円はピッチ円の外側。**構造体の `addendum_valid` から直ちに出る。 -/
theorem pitchRadius_le_addendumRadius (g : GearProfile) : pitchRadius g ≤ addendumRadius g := by
  unfold addendumRadius
  linarith [g.addendum_valid]

/-- **involute パラメータの上限は正。**

`r_b < r_p ≤ r_a` なので `(r_a/r_b)² > 1`。右側の不等式は `addendum_valid` から
出るので、仮説は要らない。これで `hb` に続いて `htm` も仮説から外れる。 -/
theorem involuteTMax_pos (g : GearProfile) :
    0 < involuteTMax g := by
  have hb := baseRadius_pos g
  have hlt : baseRadius g < addendumRadius g :=
    lt_of_lt_of_le (baseRadius_lt_pitchRadius g) (pitchRadius_le_addendumRadius g)
  have hratio : 1 < addendumRadius g / baseRadius g := (one_lt_div hb).mpr hlt
  unfold involuteTMax
  exact Real.sqrt_pos.mpr (by nlinarith [hratio])

/-- **`involuteTMax` が本当に歯先円との交点であることの特徴づけ。**

`r_b ≤ r_a` なら `r_b √(1 + t_max²) = r_a`、すなわち `t_max` は歯先円上の点を
与える。ジャンク値（`r_a < r_b` のときの `0`）と区別したいときはこれを使う。 -/
theorem baseRadius_mul_sqrt_involuteTMax (g : GearProfile)
    (hba : baseRadius g ≤ addendumRadius g) :
    baseRadius g * Real.sqrt (1 + involuteTMax g ^ 2) = addendumRadius g := by
  have hb : 0 < baseRadius g := baseRadius_pos g
  have hdiv : (1 : ℝ) ≤ addendumRadius g / baseRadius g := (one_le_div hb).2 hba
  have hsq : 1 + involuteTMax g ^ 2 = (addendumRadius g / baseRadius g) ^ 2 := by
    unfold involuteTMax
    rw [Real.sq_sqrt (by nlinarith)]; ring
  rw [hsq, Real.sqrt_sq (by linarith), mul_div_cancel₀ _ (ne_of_gt hb)]


theorem addendumRadius_gt_dedendumRadius (g : GearProfile) :
    dedendumRadius g < addendumRadius g := by
  unfold addendumRadius dedendumRadius
  nlinarith [g.tooth_profile_valid, g.module_pos]

/-- 標準歯（`x = 0`）のピッチ円上の公称歯厚 `s₀ = π m / 2` [mm]。 -/
noncomputable def nominalToothThickness (g : GearProfile) : ℝ :=
  Real.pi * g.module / 2

/-- 設計歯厚 `s = m(π/2 + 2x tan α) - Δs`。

工具を `m x` だけ外に逃がすと歯溝が `2 m x tan α` 狭くなるので、その分だけ
歯が厚くなる。そこから設計上の歯厚減少 `Δs` を引いたものが実際に切る歯厚。
標準歯（`x = 0`, `Δs = 0`）では `nominalToothThickness` に一致する。 -/
noncomputable def pitchToothThickness (g : GearProfile) : ℝ :=
  g.module * (Real.pi / 2 + 2 * g.profileShift * Real.tan g.pressureAngle) - g.toothThinning

theorem pitchToothThickness_of_profileShift_zero (g : GearProfile) (h : g.profileShift = 0)
    (hs : g.toothThinning = 0) : pitchToothThickness g = nominalToothThickness g := by
  unfold pitchToothThickness nominalToothThickness
  rw [h, hs]; ring

/-! `addendumOffset` / `dedendumOffset` は歯先円・歯底円の**半径**の偏差なので、
ピッチ円上の歯厚には影響しない。設計歯厚は `pitchToothThickness`（= `m(π/2 + 2x tan α)`）
だけで決まる。かつてあった `designToothThickness = s₀ + δ_a - δ_d` は幾何的根拠のない
簡略モデルだったので削除した。 -/

theorem nominalToothThickness_pos (g : GearProfile) : 0 < nominalToothThickness g := by
  unfold nominalToothThickness
  apply div_pos
  · exact mul_pos Real.pi_pos g.module_pos
  · norm_num

/-- 標準中心距離 `a₀ = m (z₁ + z₂) / 2`。 -/
noncomputable def standardCenterDistance (g₁ g₂ : GearProfile) : ℝ :=
  g₁.module * (g₁.teeth + g₂.teeth) / 2

/-- 2 歯車の中心距離許容範囲 `[a_min, a_max]`。 -/
structure CenterDistanceBounds where
  aMin : ℝ
  aMax : ℝ
  aMin_le_aMax : aMin ≤ aMax

/-- 標準中心距離 ± 公差 `δ` の許容範囲（`δ ≥ 0`）。 -/
noncomputable def standardCenterDistanceBounds (g₁ g₂ : GearProfile) (δ : ℝ) (hδ : 0 ≤ δ) :
    CenterDistanceBounds where
  aMin := standardCenterDistance g₁ g₂ - δ
  aMax := standardCenterDistance g₁ g₂ + δ
  aMin_le_aMax := by linarith

/-- ノミナル（偏差 0）の標準歯車を構築する。 -/
noncomputable def mkStandard (m : ℝ) (z : ℕ) (α : ℝ)
    (hm : 0 < m) (hz : 0 < z) (hα : 0 < α) (hα' : α < Real.pi / 2) : GearProfile :=
  let g₀ : GearProfile := {
    module := m, teeth := z, pressureAngle := α,
    addendumOffset := 0, dedendumOffset := 0,
    toothCurve := involuteCurve (m * (z : ℝ) / 2 * Real.cos α) 0 0 le_rfl,
    module_pos := hm, teeth_pos := hz,
    pressureAngle_pos := hα, pressureAngle_lt_pi_div_two := hα',
    tooth_profile_valid := by simp; linarith [hm]
    addendum_valid := by simp; linarith [hm]
  }
  { g₀ with toothCurve := mkStandardToothCurve g₀ }

/-- 設計上の歯厚減少を `Δs` に変更した歯車（バックラッシュを作るために歯を薄く切る）。 -/
noncomputable def withToothThinning (g : GearProfile) (Δs : ℝ) : GearProfile :=
  { g with toothThinning := Δs }

@[simp] theorem withToothThinning_toothThinning (g : GearProfile) (Δs : ℝ) :
    (g.withToothThinning Δs).toothThinning = Δs := rfl

@[simp] theorem withToothThinning_module (g : GearProfile) (Δs : ℝ) :
    (g.withToothThinning Δs).module = g.module := rfl

@[simp] theorem withToothThinning_teeth (g : GearProfile) (Δs : ℝ) :
    (g.withToothThinning Δs).teeth = g.teeth := rfl

@[simp] theorem withToothThinning_pressureAngle (g : GearProfile) (Δs : ℝ) :
    (g.withToothThinning Δs).pressureAngle = g.pressureAngle := rfl

@[simp] theorem withToothThinning_profileShift (g : GearProfile) (Δs : ℝ) :
    (g.withToothThinning Δs).profileShift = g.profileShift := rfl

/-- 歯切り量係数を `x` に変更した歯車。

歯高 `r_a - r_d = 2.25 m + δ_a - δ_d` は `x` に依存しないので、
`tooth_profile_valid` はそのまま引き継げる。 -/
noncomputable def withProfileShift (g : GearProfile) (x : ℝ)
    (h : 0 ≤ g.module * (1 + x - g.addendumShortening) + g.addendumOffset) : GearProfile :=
  { g with profileShift := x, addendum_valid := h }

@[simp] theorem withProfileShift_profileShift (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).profileShift = x := rfl

@[simp] theorem withProfileShift_module (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).module = g.module := rfl

@[simp] theorem withProfileShift_teeth (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).teeth = g.teeth := rfl

@[simp] theorem withProfileShift_pressureAngle (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).pressureAngle = g.pressureAngle := rfl

@[simp] theorem withProfileShift_addendumOffset (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).addendumOffset = g.addendumOffset := rfl

@[simp] theorem withProfileShift_dedendumOffset (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).dedendumOffset = g.dedendumOffset := rfl

@[simp] theorem withProfileShift_addendumShortening (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).addendumShortening = g.addendumShortening := rfl

@[simp] theorem withProfileShift_toothThinning (g : GearProfile) (x : ℝ) (h) :
    (g.withProfileShift x h).toothThinning = g.toothThinning := rfl

/-- 転位は歯頂円半径を `m x` だけ増やす。 -/
theorem addendumRadius_withProfileShift (g : GearProfile) (x : ℝ) (hx : g.profileShift = 0) (h) :
    addendumRadius (g.withProfileShift x h) = addendumRadius g + g.module * x := by
  unfold addendumRadius withProfileShift pitchRadius
  simp [hx]
  ring

/-- 転位は歯底円半径も `m x` だけ増やす（歯高は不変）。 -/
theorem dedendumRadius_withProfileShift (g : GearProfile) (x : ℝ) (hx : g.profileShift = 0) (h) :
    dedendumRadius (g.withProfileShift x h) = dedendumRadius g + g.module * x := by
  unfold dedendumRadius withProfileShift pitchRadius
  simp [hx]
  ring

/-- 歯末のたけ減少係数を `Δy` に変更した歯車。 -/
noncomputable def withAddendumShortening (g : GearProfile) (Δy : ℝ)
    (h : g.dedendumOffset - g.addendumOffset < g.module * (2.25 - Δy))
    (h' : 0 ≤ g.module * (1 + g.profileShift - Δy) + g.addendumOffset) : GearProfile :=
  { g with addendumShortening := Δy, tooth_profile_valid := h, addendum_valid := h' }

@[simp] theorem withAddendumShortening_addendumShortening (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').addendumShortening = Δy := rfl

@[simp] theorem withAddendumShortening_module (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').module = g.module := rfl

@[simp] theorem withAddendumShortening_teeth (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').teeth = g.teeth := rfl

@[simp] theorem withAddendumShortening_pressureAngle (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').pressureAngle = g.pressureAngle := rfl

@[simp] theorem withAddendumShortening_profileShift (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').profileShift = g.profileShift := rfl

@[simp] theorem withAddendumShortening_addendumOffset (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').addendumOffset = g.addendumOffset := rfl

@[simp] theorem withAddendumShortening_toothThinning (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').toothThinning = g.toothThinning := rfl

@[simp] theorem withAddendumShortening_dedendumOffset (g : GearProfile) (Δy : ℝ) (h) (h') :
    (g.withAddendumShortening Δy h h').dedendumOffset = g.dedendumOffset := rfl

/-- 公差 `L` だけ形状偏差を加えた実歯車。 -/
noncomputable def withShapeOffsets (g : GearProfile) (δ_a δ_d : ℝ)
    (h : δ_d - δ_a < g.module * (2.25 - g.addendumShortening))
    (h' : 0 ≤ g.module * (1 + g.profileShift - g.addendumShortening) + δ_a) : GearProfile :=
  { g with
    addendumOffset := δ_a
    dedendumOffset := δ_d
    tooth_profile_valid := h
    addendum_valid := h' }

/-- `t = t_max` で involute 点は歯頂円半径にある。 -/
theorem involutePoint_tMax_dist (g : GearProfile) (hrb : 0 < baseRadius g)
    (hlt : baseRadius g < addendumRadius g) :
    dist2D (involutePoint (baseRadius g) (involuteTMax g)) origin = addendumRadius g := by
  rw [involutePoint_dist_origin (baseRadius g) (involuteTMax g) hrb]
  have addendum_pos : 0 < addendumRadius g := lt_trans hrb hlt
  have hpos : 0 < addendumRadius g / baseRadius g := div_pos addendum_pos hrb
  have hratio : (1 : ℝ) < addendumRadius g / baseRadius g := (one_lt_div hrb).mpr hlt
  have hnonneg : 0 ≤ (addendumRadius g / baseRadius g) ^ 2 - 1 := by
    field_simp [ne_of_gt hrb]
    nlinarith [sq_nonneg (addendumRadius g - baseRadius g),
      sq_nonneg (addendumRadius g + baseRadius g)]
  have hsq : 1 + (involuteTMax g) ^ 2 = (addendumRadius g / baseRadius g) ^ 2 := by
    unfold involuteTMax
    rw [Real.sq_sqrt hnonneg, add_sub_cancel]
  have hsqrt : Real.sqrt (1 + (involuteTMax g) ^ 2) = addendumRadius g / baseRadius g := by
    rw [← Real.sqrt_sq (le_of_lt hpos), hsq, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  rw [hsqrt, mul_div_cancel₀ _ (ne_of_gt hrb)]

/-- `t_max < π/2` なら involute 先端の `x` 成分は正。 -/
theorem involute_tip_x_pos_of_tMax_lt_pi_div_two (g : GearProfile)
    (ht : 0 < involuteTMax g) (hlt : involuteTMax g < Real.pi / 2) :
    0 < (involutePoint (baseRadius g) (involuteTMax g)) 0 := by
  simp only [involutePoint, mkPoint]
  apply mul_pos (baseRadius_pos g)
  have hcos : 0 < Real.cos (involuteTMax g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht, hlt], by linarith [ht, hlt, Real.pi_pos]⟩
  have hsin : 0 < Real.sin (involuteTMax g) :=
    Real.sin_pos_of_pos_of_lt_pi ht (by linarith [hlt, Real.pi_pos])
  linarith [mul_pos ht hsin]

/-! ## involute パラメータ上限の一般評価

具体例ごとに数値計算するのではなく、半径比の有理数上界から
`involuteTMax g < π/2` を導く。 -/

/-- 半径比の二乗が `13/4` 以下なら `involuteTMax g < π/2`。

`π > 3` より `(π/2)² > 9/4` なので、`(r_a/r_b)² - 1 ≤ 9/4` で十分。 -/
theorem involuteTMax_lt_pi_div_two_of_sq_le (g : GearProfile)
    (h : 4 * addendumRadius g ^ 2 ≤ 13 * baseRadius g ^ 2) :
    involuteTMax g < Real.pi / 2 := by
  have hratio_sq : (addendumRadius g / baseRadius g) ^ 2 ≤ 13 / 4 := by
    have hb := baseRadius_pos g
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < baseRadius g ^ 2)]
    linarith
  have hpi : (9 : ℝ) / 4 < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [involuteTMax, Real.sqrt_lt' Real.pi_div_two_pos]
  linarith

/-- `δ_a = 0`、`z ≥ 17`、`cos α ≥ 3/4`、`|x| ≤ 1`、`0 ≤ Δy ≤ 1` なら
`involuteTMax g < π/2`。

実用的な圧力角（14.5°〜41°）、`z ≥ 17`（切下げ限界）、実用的な歯切り量
`|x| ≤ 1`、そして歯先を詰める向き（`Δy ≥ 0`）で歯末のたけ `m (1 + x - Δy)` が
非負であること、をカバーする。 -/
theorem involuteTMax_lt_pi_div_two_of_standard (g : GearProfile)
    (ha : g.addendumOffset = 0) (hz : 17 ≤ g.teeth)
    (hcos : 3 / 4 ≤ Real.cos g.pressureAngle) (hx : |g.profileShift| ≤ 1)
    (hΔ0 : 0 ≤ g.addendumShortening)
    (hΔx : g.addendumShortening ≤ 1 + g.profileShift) :
    involuteTMax g < Real.pi / 2 := by
  have hz' : (17 : ℝ) ≤ (g.teeth : ℝ) := by exact_mod_cast hz
  have hm := g.module_pos
  have hcos_pos : 0 < Real.cos g.pressureAngle := by linarith
  have hp : 0 < pitchRadius g := by
    unfold pitchRadius; nlinarith [hm, hz']
  refine involuteTMax_lt_pi_div_two_of_sq_le g ?_
  have hc2 : 9 / 16 ≤ Real.cos g.pressureAngle ^ 2 := by nlinarith [hcos]
  have hx' := abs_le.mp hx
  have hzsq : 4 * ((g.teeth : ℝ) + 4) ^ 2 ≤ 13 * (g.teeth : ℝ) ^ 2 * (9 / 16) := by
    nlinarith [hz']
  -- `v = z + 2 + 2x - 2Δy` は `[z, z + 4]` に入るので `v² ≤ (z + 4)²`
  have hvlow : (0 : ℝ) < (g.teeth : ℝ) + 2 + 2 * g.profileShift - 2 * g.addendumShortening := by
    linarith [hz', hΔx]
  have hvhigh : (g.teeth : ℝ) + 2 + 2 * g.profileShift - 2 * g.addendumShortening ≤
      (g.teeth : ℝ) + 4 := by linarith [hx'.2, hΔ0]
  have hshift :
      ((g.teeth : ℝ) + 2 + 2 * g.profileShift - 2 * g.addendumShortening) ^ 2 ≤
        ((g.teeth : ℝ) + 4) ^ 2 := by nlinarith [hvlow, hvhigh]
  have hkey :
      4 * ((g.teeth : ℝ) + 2 + 2 * g.profileShift - 2 * g.addendumShortening) ^ 2 ≤
        13 * (g.teeth : ℝ) ^ 2 * Real.cos g.pressureAngle ^ 2 := by
    nlinarith [hc2, hzsq, hshift, sq_nonneg ((g.teeth : ℝ))]
  have hscaled := mul_le_mul_of_nonneg_left hkey (sq_nonneg g.module)
  unfold addendumRadius baseRadius pitchRadius
  rw [ha]
  nlinarith [hscaled]

end GearProfile

end GearMesh2D
