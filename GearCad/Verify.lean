import GearCad.Diagnostics

/-!
# 検証プラン（Lean で確かめる証明義務）

OpenSCAD がパラメータからメッシュを作るように、`gearcad` はパラメータから
**Lean の証明義務** を作る。義務ごとに

* Float 側の判定と、満たすために足りないもの（`Goal.detail` / `Goal.fix`）
* Lean 側で実際に確かめるソース（`Goal.src`）

を持たせる。`gearcad verify` はこれをファイルに書き出し、`GearDsl` の `#mesh`
コマンドは同じものをその場でエラボレートして結果を表示する。

Float の計算は「どの定理が使えるか」「あと何が足りないか」の判断に使い、
結論そのものは Lean の定理が担う。
-/

namespace GearCad

private def pow10 : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10 n

/-- 下界として使うため小さい側に丸める。 -/
def floorTo (n : Nat) (x : Float) : Float := (x * pow10 n).floor / pow10 n

/-- 上界として使うため大きい側に丸める。 -/
def ceilTo (n : Nat) (x : Float) : Float := (x * pow10 n).ceil / pow10 n

/-- 検証したいパラメータ。 -/
structure VerifySpec where
  module : Float := 2.0
  z1 : Nat := 20
  z2 : Nat := 40
  degrees : Float := 20.0
  /-- 転位係数（`0` 以外では標準歯の定理が使えない）。 -/
  x1 : Float := 0.0
  x2 : Float := 0.0
  deriving Repr, Inhabited, BEq

namespace VerifySpec

def spec1 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z1, pressureAngleDeg := v.degrees, profileShift := v.x1 }

def spec2 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z2, pressureAngleDeg := v.degrees, profileShift := v.x2 }

def pair (v : VerifySpec) : PairSpec :=
  PairSpec.shortened { gear1 := v.spec1, gear2 := v.spec2 }

/-- ひとつの角度（度）についての数値の上下界。`α` にも探索上限 `β` にも使う。 -/
structure AngleBounds where
  /-- 度数。 -/
  deg : Float
  /-- `π > 3.1415` から得る下界。 -/
  lo : Float
  /-- `π < 3.1416` から得る上界。 -/
  hi : Float
  sqLo : Float
  sqHi : Float
  cubeHi : Float
  fourHi : Float
  /-- `sin θ ≥ θ - θ³/6`。 -/
  sinLo : Float
  /-- `cos θ ≥ 1 - θ²/2`。 -/
  cosLo : Float
  /-- `Real.cos_bound` による上界（`θ > 1` では `1`）。 -/
  cosHi : Float
  tanLo : Float
  tanHi : Float
  /-- `inv θ = tan θ - θ` の下界。 -/
  invLo : Float
  /-- `inv θ` の上界。 -/
  invHi : Float
  deriving Repr, Inhabited

/-- 度数から上下界をまとめて作る。 -/
def angleBounds (deg : Float) : AngleBounds :=
  let lo := floorTo 6 (3.1415 * deg / 180.0)
  let hi := ceilTo 6 (3.1416 * deg / 180.0)
  let sqLo := floorTo 6 (lo * lo)
  let sqHi := ceilTo 6 (hi * hi)
  let cubeHi := ceilTo 6 (sqHi * hi)
  let fourHi := ceilTo 6 (sqHi * sqHi)
  let sinLo := floorTo 6 (lo - cubeHi / 6.0)
  let cosLo := floorTo 6 (1.0 - sqHi / 2.0)
  let cosHi := if hi ≤ 1.0 then ceilTo 6 (1.0 - sqLo / 2.0 + fourHi * 5.0 / 96.0) else 1.0
  let tanLo := floorTo 6 (sinLo / cosHi)
  let tanHi := ceilTo 6 (hi / cosLo)
  { deg, lo, hi, sqLo, sqHi, cubeHi, fourHi, sinLo, cosLo, cosHi, tanLo, tanHi,
    invLo := floorTo 6 (tanLo - hi), invHi := ceilTo 6 (tanHi - lo) }

/-- 圧力角 `α` の上下界。 -/
def alphaB (v : VerifySpec) : AngleBounds := angleBounds v.degrees

/-- `π > 3.1415` から得る `α` の下界。 -/
def alphaLo (v : VerifySpec) : Float := floorTo 6 (3.1415 * v.degrees / 180.0)

/-- `π < 3.1416` から得る `α` の上界。 -/
def alphaHi (v : VerifySpec) : Float := ceilTo 6 (3.1416 * v.degrees / 180.0)

def alphaSqHi (v : VerifySpec) : Float := ceilTo 6 (v.alphaHi * v.alphaHi)

def alphaCubeHi (v : VerifySpec) : Float := ceilTo 6 (v.alphaSqHi * v.alphaHi)

/-- `sin α ≥ α - α³/6` から得る下界。 -/
def sinLo (v : VerifySpec) : Float := floorTo 6 (v.alphaLo - v.alphaCubeHi / 6.0)

/-- `α²` の下界（`cos α` の上界に使う）。 -/
def alphaSqLo (v : VerifySpec) : Float := floorTo 6 (v.alphaLo * v.alphaLo)

/-- `α⁴` の上界。 -/
def alphaFourHi (v : VerifySpec) : Float := ceilTo 6 (v.alphaSqHi * v.alphaSqHi)

/-- `cos α ≥ 1 - α²/2`（`Real.one_sub_sq_div_two_le_cos`）から得る下界。 -/
def cosLo (v : VerifySpec) : Float := floorTo 6 (1.0 - v.alphaSqHi / 2.0)

/-- `Real.cos_bound`（`|x| ≤ 1` が必要）が使えるか。 -/
def cosBoundUsable (v : VerifySpec) : Bool := v.alphaHi ≤ 1.0

/-- `|cos α - (1 - α²/2)| ≤ 5α⁴/96` から得る上界（使えないときは `1`）。 -/
def cosHi (v : VerifySpec) : Float :=
  if v.cosBoundUsable then
    ceilTo 6 (1.0 - v.alphaSqLo / 2.0 + v.alphaFourHi * 5.0 / 96.0)
  else 1.0

/-- `tan α` の下界 `sin_lo / cos_hi`。 -/
def tanLo (v : VerifySpec) : Float := floorTo 6 (v.sinLo / v.cosHi)

/-- `tan α` の上界 `α_hi / cos_lo`（`sin α ≤ α` による）。 -/
def tanHi (v : VerifySpec) : Float := ceilTo 6 (v.alphaHi / v.cosLo)

/-! ### 角度転位（`x₁ + x₂ > 0`）の探索上限 `β`

`inv α_w = inv α + 2(x₁+x₂) tanα/(z₁+z₂)` を中間値の定理で解くために、
`inv β ≥`（右辺の上界）となる角度 `β` を度数で探す。 -/

/-- 角度転位として扱うか（転位量の和が正）。 -/
def angleShift (v : VerifySpec) : Bool := v.x1 + v.x2 > 0.0

/-- `inv α_w` の目標値の上界。 -/
def workingInvHi (v : VerifySpec) : Float :=
  ceilTo 6 (v.alphaB.invHi +
    2.0 * (v.x1 + v.x2) * v.tanHi / (v.z1.toFloat + v.z2.toFloat))

private def searchBeta : Nat → Float → Float → Option Float
  | 0, _, _ => none
  | n + 1, deg, target =>
    if deg ≥ 57.0 then none
    else if (angleBounds deg).invLo ≥ target then some deg
    else searchBeta n (deg + 1.0) target

/-- 探索上限 `β`（度）。`inv β ≥ inv α_w` となる最小の整数度。 -/
def betaDeg (v : VerifySpec) : Option Float :=
  if v.angleShift then searchBeta 60 (v.degrees + 1.0) v.workingInvHi else none

/-- 転位による半歯角の増分 `2x tanα/z` の下界。`x` の符号で使う `tan` の界が変わる。 -/
def shiftAngleLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 6 (2.0 * x * (if x ≥ 0.0 then v.tanLo else v.tanHi) / z.toFloat)

/-- 歯先円半径 `r_a = m z/2 + m(1 + x)`。 -/
def tipRad (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  v.module * z.toFloat / 2.0 + v.module * (1.0 + x)

/-- 基円半径の下界 `m z/2 · cos_lo`。 -/
def baseLo (v : VerifySpec) (z : Nat) : Float := v.module * z.toFloat / 2.0 * v.cosLo

/-- 基円半径の上界 `m z/2 · cos_hi`。 -/
def baseHi (v : VerifySpec) (z : Nat) : Float := v.module * z.toFloat / 2.0 * v.cosHi

/-- involute パラメータ上限 `t_max` の上界（大きい側に丸める）。 -/
def tMaxHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let r := v.tipRad z x / v.baseLo z
  ceilTo 4 (Float.sqrt (r * r - 1.0))

/-- 7 次評価 `T³/3 - T⁵/5 + T⁷/7` の方が立方評価より鋭いか（`T ≲ 1.18`）。 -/
def tipUsesSeptic (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  let t := v.tMaxHi z x
  t * t < 1.4

/-- `φ(t_max)` の上界（立方評価と 7 次評価の小さい方）。 -/
def tipShiftHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let t := v.tMaxHi z x
  let t3 := t * t * t
  if v.tipUsesSeptic z x then t3 / 3.0 - t3 * t * t / 5.0 + t3 * t * t * t * t / 7.0
  else t3 / 3.0

/-- 半歯角 `ψ = π/(2z) + 2x tanα/z + inv α` の下界。 -/
def halfAngleLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 6 (3.1415 / (2.0 * z.toFloat) + v.shiftAngleLo z x + v.sinLo / v.cosHi - v.alphaHi)

/-- かみあい長さの片側 `√(r_a² - r_b²)` の下界。 -/
def approachLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 4 (Float.sqrt (v.tipRad z x * v.tipRad z x - v.baseHi z * v.baseHi z))

/-- 基礎円ピッチ `p_b = π m cos α` の上界。 -/
def basePitchHi (v : VerifySpec) : Float := ceilTo 6 (3.1416 * v.module * v.cosHi)

/-- 標準中心距離 `a₀ = m(z₁+z₂)/2`。 -/
def centerDist (v : VerifySpec) : Float := v.module * (v.z1 + v.z2).toFloat / 2.0

def standard (v : VerifySpec) : Bool := v.x1 == 0.0 && v.x2 == 0.0

def cosProvable (v : VerifySpec) : Bool := 1.0 - v.alphaHi * v.alphaHi / 2.0 ≥ 0.75

/-- 転位量の和が 0（高さ転位ペア）。標準中心距離の定理がそのまま使える。 -/
def shiftSumZero (v : VerifySpec) : Bool := v.x1 + v.x2 == 0.0

/-- 切下げ限界 `2(1 - x) ≤ z sin²α` を `sin α ≥ sin_lo` で示せるか。 -/
def noUndercutProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  z.toFloat * v.sinLo * v.sinLo ≥ 2.0 * (1.0 - x)

/-- 逆に「切下げが起きる」を `sin α ≤ α_hi` で示せるか。 -/
def undercutProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  z.toFloat * v.alphaHi * v.alphaHi < 2.0 * (1.0 - x)

/-- 「歯先が尖らない」を Lean で証明できるか（`t_max³/3 < ψ` が数値で通るか）。 -/
def tipProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  (v.standard || v.shiftSumZero) && v.cosLo > 0.0 && v.baseLo z > 0.0 &&
    v.tipShiftHi z x < v.halfAngleLo z x

/-- 「かみあい率 ≥ 1」を Lean で証明できるか。 -/
def ratioProvable (v : VerifySpec) : Bool :=
  (v.standard || v.shiftSumZero) && v.cosLo > 0.0 &&
    v.baseHi v.z1 * v.baseHi v.z1 < v.tipRad v.z1 v.x1 * v.tipRad v.z1 v.x1 &&
    v.baseHi v.z2 * v.baseHi v.z2 < v.tipRad v.z2 v.x2 * v.tipRad v.z2 v.x2 &&
    v.basePitchHi ≤ v.approachLo v.z1 v.x1 + v.approachLo v.z2 v.x2 -
      v.centerDist * v.alphaHi

end VerifySpec

/-- 証明義務ひとつ。 -/
structure Goal where
  /-- 表示名。 -/
  label : String
  /-- 数式での主張。 -/
  statement : String
  /-- Lean で確かめるソース（1 コマンド）。空なら Lean では確かめない。 -/
  src : String
  /-- Float 側の判定。 -/
  ok : Bool
  /-- 数値の内訳。 -/
  detail : String
  /-- 満たすために足りないもの（満たしているなら空）。 -/
  fix : String
  deriving Repr, Inhabited

/-- 義務ひとつの検査結果。`leanOk` が `none` なら Lean では確かめていない。 -/
structure GoalResult where
  goal : Goal
  /-- `none` なら Lean では確かめていない（数値のみ）。 -/
  leanOk : Option Bool := none
  /-- Lean 側のエラーメッセージ。 -/
  err : Option String := none
  deriving Inhabited

/-- 表示記号。`✔` は Lean で証明済み、`·` は数値のみ、`✘` は不成立、`⚠` は確かめられず。 -/
def GoalResult.mark (r : GoalResult) : String :=
  if !r.goal.ok then "✘"
  else match r.leanOk with
    | some true => "✔"
    | some false => "⚠"
    | none => "·"

/-- 検証プラン: 前提（必ず通す）と証明義務。 -/
structure VerifyPlan where
  prelude : Array String
  goals : Array Goal
  deriving Inhabited

/-- 最小転位量 `x_min = 1 - z sin²α/2`（`minProfileShift`）。 -/
def minProfileShift (z : Nat) (alpha : Float) : Float :=
  1.0 - z.toFloat * alpha.sin * alpha.sin / 2.0

/-- 生成した各コマンドに付ける `open`（単体でエラボレートできるようにする）。 -/
def withOpens (src : String) : String :=
  if src.isEmpty then src else "open GearMesh2D GearMesh2D.GearProfile in\n" ++ src

/-- 角度転位の探索上限 `β` についての前提（`x₁ + x₂ > 0` のときだけ）。 -/
def betaPrelude (v : VerifySpec) : Array String :=
  match v.betaDeg with
  | none => #[]
  | some bd =>
    let b := VerifySpec.angleBounds bd
    #[
s!"noncomputable def β : ℝ := Real.pi * {fmt6 bd} / 180",
s!"theorem hβ0 : (0 : ℝ) ≤ β := by unfold β; positivity",
s!"theorem hβ_lt : β < Real.pi / 2 := by unfold β; linarith [Real.pi_pos]",
s!"theorem hβ_lo : ({fmt6 b.lo} : ℝ) ≤ β := by unfold β; linarith [Real.pi_gt_d4]",
s!"theorem hβ_hi : β ≤ ({fmt6 b.hi} : ℝ) := by unfold β; linarith [Real.pi_lt_d4]",
s!"theorem hβ_sq_hi : β ^ 2 ≤ ({fmt6 b.sqHi} : ℝ) := by nlinarith [hβ0, hβ_hi]",
s!"theorem hβ_sq_lo : ({fmt6 b.sqLo} : ℝ) ≤ β ^ 2 := by nlinarith [hβ_lo, hβ0]",
s!"theorem hsinβ : ({fmt6 b.sinLo} : ℝ) ≤ Real.sin β := by
  have h := Real.sin_ge_sub_cube (x := β) hβ0
  have h3 : β ^ 3 ≤ ({fmt6 b.cubeHi} : ℝ) := by nlinarith [hβ_sq_hi, hβ0, hβ_hi]
  linarith [hβ_lo]",
s!"theorem hcosβ_lo : ({fmt6 b.cosLo} : ℝ) ≤ Real.cos β := by
  have h := Real.one_sub_sq_div_two_le_cos (x := β)
  linarith [hβ_sq_hi]",
(if b.hi ≤ 1.0 then
s!"theorem hcosβ_hi : Real.cos β ≤ ({fmt6 b.cosHi} : ℝ) := by
  have habs : |β| ≤ 1 := by rw [abs_of_nonneg hβ0]; linarith [hβ_hi]
  have h := Real.cos_bound habs
  rw [abs_of_nonneg hβ0] at h
  have h4 : β ^ 4 ≤ ({fmt6 b.fourHi} : ℝ) := by nlinarith [hβ_sq_hi, sq_nonneg β]
  linarith [(abs_le.mp h).2, hβ_sq_lo]"
 else
s!"theorem hcosβ_hi : Real.cos β ≤ ({fmt6 b.cosHi} : ℝ) := by
  linarith [Real.cos_le_one β]"),
s!"theorem htanβ_lo : ({fmt6 b.tanLo} : ℝ) ≤ Real.tan β :=
  le_trans (by norm_num) (le_tan_of_angle_bounds (S := {fmt6 b.sinLo}) (C := {fmt6 b.cosHi})
    hβ0 hβ_lt (by norm_num) hsinβ (by norm_num) hcosβ_hi)",
s!"theorem hinvβ_lo : ({fmt6 b.invLo} : ℝ) ≤ involuteFunction β := by
  unfold involuteFunction
  linarith [htanβ_lo, hβ_hi]",
s!"theorem hinvα_hi : involuteFunction α ≤ ({fmt6 v.alphaB.invHi} : ℝ) := by
  unfold involuteFunction
  linarith [htan_hi, hα_lo]"]

/-- パラメータから検証プランを組み立てる。 -/
def plan (v : VerifySpec) : VerifyPlan :=
  let m := fmt6 v.module
  let d := fmt6 v.degrees
  let z1 := toString v.z1
  let z2 := toString v.z2
  let alo := fmt6 v.alphaLo
  let ahi := fmt6 v.alphaHi
  let a2 := fmt6 v.alphaSqHi
  let a3 := fmt6 v.alphaCubeHi
  let slo := fmt6 v.sinLo
  let a2lo := fmt6 v.alphaSqLo
  let a4 := fmt6 v.alphaFourHi
  let clo := fmt6 v.cosLo
  let chi := fmt6 v.cosHi
  let cd := fmt6 v.centerDist
  let tlo := fmt6 v.tanLo
  let thi := fmt6 v.tanHi
  let x1 := fmt6 v.x1
  let x2 := fmt6 v.x2
  -- 転位ペアでは `g₁' = g₁.withProfileShift x` を対象にする
  let gn := fun (n : String) => if v.standard then s!"g{n}" else s!"g{n}'"
  -- 歯車 ₂ の転位量は、和が 0 のペアでは `-x₁` と書いて定義に合わせる
  let xArg := fun (n : String) =>
    if n == "₁" then s!"({x1} : ℝ)"
    else if v.shiftSumZero then s!"(-({x1} : ℝ))" else s!"({x2} : ℝ)"
  let g1 := v.spec1
  let g2 := v.spec2
  let p := v.pair
  let alpha := g1.alpha
  let prelude : Array String := #[
s!"noncomputable def α : ℝ := Real.pi * {d} / 180",
s!"theorem hm : (0 : ℝ) < {m} := by norm_num",
s!"theorem hz₁ : 0 < {z1} := by norm_num",
s!"theorem hz₂ : 0 < {z2} := by norm_num",
s!"theorem hα : 0 < α := by unfold α; linarith [Real.pi_pos]",
s!"theorem hα' : α < Real.pi / 2 := by unfold α; linarith [Real.pi_pos]",
s!"noncomputable def g₁ : GearProfile := mkStandard {m} {z1} α hm hz₁ hα hα'",
s!"noncomputable def g₂ : GearProfile := mkStandard {m} {z2} α hm hz₂ hα hα'",
s!"theorem hα_lo : ({alo} : ℝ) ≤ α := by unfold α; linarith [Real.pi_gt_d4]",
s!"theorem hα_hi : α ≤ ({ahi} : ℝ) := by unfold α; linarith [Real.pi_lt_d4]",
s!"theorem hα_sq_hi : α ^ 2 ≤ ({a2} : ℝ) := by nlinarith [hα.le, hα_hi]",
s!"theorem hα_sq_lo : ({a2lo} : ℝ) ≤ α ^ 2 := by nlinarith [hα_lo, hα.le]",
s!"theorem hsin : ({slo} : ℝ) ≤ Real.sin α := by
  have h := Real.sin_ge_sub_cube (x := α) hα.le
  have h3 : α ^ 3 ≤ ({a3} : ℝ) := by nlinarith [hα_sq_hi, hα.le, hα_hi]
  linarith [hα_lo]",
s!"theorem hcos_lo : ({clo} : ℝ) ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  linarith [hα_sq_hi]",
(if v.cosBoundUsable then
s!"theorem hcos_hi : Real.cos α ≤ ({chi} : ℝ) := by
  have habs : |α| ≤ 1 := by rw [abs_of_pos hα]; linarith [hα_hi]
  have h := Real.cos_bound habs
  rw [abs_of_pos hα] at h
  have h4 : α ^ 4 ≤ ({a4} : ℝ) := by nlinarith [hα_sq_hi, sq_nonneg α]
  linarith [(abs_le.mp h).2, hα_sq_lo]"
 else
s!"theorem hcos_hi : Real.cos α ≤ ({chi} : ℝ) := by
  linarith [Real.cos_le_one α]"),
s!"theorem htan_lo : ({tlo} : ℝ) ≤ Real.tan α :=
  le_trans (by norm_num) (le_tan_of_bounds g₁ (S := {slo}) (C := {chi})
    (by norm_num) hsin (by norm_num) hcos_hi)",
s!"theorem htan_hi : Real.tan α ≤ ({thi} : ℝ) :=
  le_trans (tan_le_of_bounds g₁ (U := {ahi}) (D := {clo})
    (le_trans (Real.sin_le hα.le) hα_hi) (by norm_num) hcos_lo) (by norm_num)"] ++
    (if v.standard then #[] else #[
s!"noncomputable def g₁' : GearProfile := g₁.withProfileShift ({x1} : ℝ)",
(if v.shiftSumZero then
s!"noncomputable def g₂' : GearProfile := g₂.withProfileShift (-({x1} : ℝ))"
 else
s!"noncomputable def g₂' : GearProfile := g₂.withProfileShift ({x2} : ℝ)")]) ++ #[
s!"theorem hrb₁ : baseRadius {gn "₁"} = {m} * ({z1} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, {gn "₁"}, g₁]",
s!"theorem hra₁ : addendumRadius {gn "₁"} = {m} * ({z1} : ℝ) / 2 + {m} * (1 + ({x1} : ℝ)) := by
  norm_num [addendumRadius, pitchRadius, {gn "₁"}, g₁]",
s!"theorem hrb₂ : baseRadius {gn "₂"} = {m} * ({z2} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, {gn "₂"}, g₂]",
s!"theorem hra₂ : addendumRadius {gn "₂"} = {m} * ({z2} : ℝ) / 2 + {m} * (1 + {xArg "₂"}) := by
  norm_num [addendumRadius, pitchRadius, {gn "₂"}, g₂]"] ++
    betaPrelude v
  -- 同一設計（同じモジュール・圧力角から 2 つの歯車を作っていること）
  let sameDesign : Array Goal := #[
    { label := "同一モジュール", statement := "m₁ = m₂"
      src := "theorem verified_sameModule : g₁.module = g₂.module := rfl"
      ok := true, detail := s!"m = {m} mm", fix := "" },
    { label := "同一圧力角", statement := "α₁ = α₂"
      src := "theorem verified_samePressureAngle : g₁.pressureAngle = g₂.pressureAngle := rfl"
      ok := true, detail := s!"α = {d}°", fix := "" }]
  -- 標準設計（z ≥ 17）
  let teethGoal (z : Nat) (n : String) : Goal :=
    { label := s!"切下げ限界の歯数（歯車 {n}）"
      statement := s!"17 ≤ z{n}"
      src := if z ≥ 17 then
          s!"theorem verified_teeth{n} : 17 ≤ g{n}.teeth := by norm_num [g{n}]"
        else ""
      ok := z ≥ 17
      detail := s!"z{n} = {z}"
      fix := if z ≥ 17 then "" else s!"z{n} を 17 以上にする（標準設計の前提）" }
  let meshGoals : Array Goal :=
    if v.standard && v.z1 ≥ 17 && v.z2 ≥ 17 then #[
      { label := "かみ合い", statement := "Meshes g₁ g₂ a₀"
        src := s!"theorem verified_meshes : Meshes g₁ g₂ (standardCenterDistance g₁ g₂) :=
  nominal_meshes_mkStandard hm hα hα' hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"頂隙 {fmt6 p.radialGap} / {fmt6 p.radialGap'} mm", fix := "" },
      { label := "臨界公差", statement := "L_max = m/4"
        src := s!"theorem verified_L_max : L_max g₁ g₂ = {m} / 4 :=
  L_max_mkStandard hm hα hα' hz₁ hz₂"
        ok := true, detail := s!"L_max = {fmt6 p.lMax} mm", fix := "" },
      { label := "伝達比", statement := "correctTransmission g₁ g₂ a₀"
        src := s!"theorem verified_transmission :
    correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂) :=
  correctTransmission_mkStandard hm hα hα' hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"{fmt6 (g2.z / g1.z)} : 1", fix := "" }]
    else if v.shiftSumZero && v.z1 ≥ 17 && v.z2 ≥ 17 then #[
      { label := "標準設計", statement := "standard_design g₁ g₂"
        src := s!"theorem verified_standardDesign : standard_design g₁ g₂ :=
  standard_design_mkStandard hm hα hα' hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"x₁ + x₂ = 0（高さ転位ペア）", fix := "" },
      { label := "かみ合い（転位）", statement := "Meshes g₁' g₂' a₀"
        src := s!"theorem verified_meshes : Meshes g₁' g₂' (standardCenterDistance g₁' g₂') :=
  nominal_meshes_withProfileShift g₁ g₂ ({x1} : ℝ) verified_standardDesign rfl rfl rfl rfl"
        ok := true, detail := s!"頂隙 {fmt6 p.radialGap} / {fmt6 p.radialGap'} mm", fix := "" },
      { label := "臨界公差（転位）", statement := "L_max = m/4"
        src := s!"theorem verified_L_max : L_max g₁' g₂' = {m} / 4 :=
  L_max_withProfileShift g₁ g₂ ({x1} : ℝ) rfl rfl rfl rfl rfl rfl rfl"
        ok := true, detail := s!"L_max = {fmt6 p.lMax} mm（転位によらない）", fix := "" },
      { label := "伝達比（転位）", statement := "correctTransmission g₁' g₂' a₀"
        src := s!"theorem verified_transmission :
    correctTransmission g₁' g₂' (standardCenterDistance g₁' g₂') :=
  correctTransmission_withProfileShift g₁ g₂ ({x1} : ℝ) verified_standardDesign
    rfl rfl rfl rfl"
        ok := true, detail := s!"{fmt6 (g2.z / g1.z)} : 1（転位によらない）", fix := "" }]
    else #[]
  let cosGoal : Array Goal :=
    if v.cosProvable then #[
      { label := "実用圧力角", statement := "3/4 ≤ cos α"
        src := "theorem verified_cos : (3 : ℝ) / 4 ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  nlinarith [hα_hi, hα.le]"
        ok := true, detail := s!"cos α = {fmt6 alpha.cos}", fix := "" }]
    else #[
      { label := "実用圧力角", statement := "3/4 ≤ cos α"
        src := "", ok := false
        detail := s!"α = {d}°, cos α = {fmt6 alpha.cos}"
        fix := "α を 40° 以下にする（閉曲線歯廓の前提）" }]
  let closedGoal (z : Nat) (n : String) (x : Float) : Array Goal :=
    if v.cosProvable && z ≥ 17 && (v.standard || x.abs ≤ 1.0) then #[
      { label := s!"閉曲線歯廓（歯車 {n}）", statement := s!"ClosedToothHypotheses {gn n}"
        src := if v.standard then
            s!"theorem verified_closedTooth{n} : ClosedToothHypotheses g{n} :=
  closedToothHypotheses_mkStandard hm hα hα' hz{n} (by norm_num) verified_cos"
          else
            s!"theorem verified_closedTooth{n} : ClosedToothHypotheses {gn n} :=
  closedToothHypotheses_withProfileShift g{n} {xArg n} rfl
    (by norm_num [g{n}]) verified_cos (by norm_num) rfl"
        ok := true, detail := "", fix := "" }]
    else #[]
  let undercutGoal (z : Nat) (n : String) (x : Float) (g : GearSpec) : Goal :=
    let lim := g.undercutTeethLimit
    let xmin := minProfileShift z alpha
    let stmt := s!"2(1 - x{n}) ≤ z{n} sin²α"
    if v.noUndercutProvable z x then
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := if v.standard then
            s!"theorem verified_noUndercut{n} : NoUndercut g{n} :=
  noUndercut_mkStandard hm hα hα' hz{n}
    (by push_cast; nlinarith [hsin, sq_nonneg (Real.sin α - ({slo} : ℝ))])"
          else
            s!"theorem verified_noUndercut{n} : NoUndercut {gn n} := by
  refine noUndercut_of_bounds {gn n} (S := {slo}) (Z := {z})
    (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num) ?_ (by norm_num [{gn n}])
  exact hsin"
        ok := true, detail := s!"z{n} = {z} ≥ 限界 {fmt6 lim}", fix := "" }
    else if v.undercutProvable z x then
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := s!"theorem verified_undercut{n} :
    ((({z} : ℕ) : ℝ)) * Real.sin α ^ 2 < 2 * (1 - {xArg n}) := by
  have h0 : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα.le (by linarith [Real.pi_pos, hα'])
  have hle : Real.sin α ≤ ({ahi} : ℝ) := le_trans (Real.sin_le hα.le) hα_hi
  push_cast
  nlinarith [hle, h0]"
        ok := false
        detail := s!"z{n} = {z} < 限界 {fmt6 lim}（切下げが起きることを証明）"
        fix := s!"z{n} ≥ {toString (lim.ceil.toUInt32.toNat)} にするか、転位 x{n} ≥ {fmt6 xmin}" }
    else
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := "", ok := z.toFloat ≥ lim
        detail := s!"z{n} = {z}, 限界 {fmt6 lim}（π の粗い評価では判定できず）"
        fix := if z.toFloat ≥ lim then "" else s!"転位 x{n} ≥ {fmt6 xmin}" }
  let tipGoal (z : Nat) (g : GearSpec) (n : String) (x : Float) : Goal :=
    let thi := fmt6 (v.tMaxHi z x)
    let blo := fmt6 (v.halfAngleLo z x)
    let xlo := fmt6 (v.shiftAngleLo z x)
    -- 転位項 `X ≤ 2x tanα/z` の出し方は `x` の符号で変わる
    let shiftSrc :=
      if v.standard then s!"(by norm_num [profileShiftAngle, {gn n}, g{n}])"
      else if x ≥ 0.0 then
        s!"(le_profileShiftAngle_of_nonneg {gn n} (Z := {z}) (T := {fmt6 v.tanLo})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) htan_lo
      (by norm_num [{gn n}]))"
      else
        s!"(le_profileShiftAngle_of_nonpos {gn n} (Z := {z}) (T := {fmt6 v.tanHi})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) htan_hi
      (by norm_num [{gn n}]))"
    if v.tipProvable z x then
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := s!"theorem verified_tipNotPointed{n} : ToothTipNotPointed {gn n} := by
  refine {if v.tipUsesSeptic z x then "toothTipNotPointed_of_bounds_septic"
          else "toothTipNotPointed_of_bounds"} {gn n} (T := {thi}) (B := {blo})
    (by norm_num) ?_ ?_ (by norm_num)
  · refine involuteTMax_le_of_sq_le {gn n} (by norm_num) ?_ ?_
    · rw [hrb{n}]; nlinarith [hcos_lo]
    · rw [hrb{n}, hra{n}]; nlinarith [hcos_lo, sq_nonneg (Real.cos α - ({clo} : ℝ))]
  · refine le_toothHalfAngle_of_bounds {gn n} (P := 3.1415) (S := {slo}) (C := {chi})
      (A := {ahi}) (Z := {z}) (X := {xlo}) (by norm_num [{gn n}, g{n}]) (by norm_num)
      (by linarith [Real.pi_gt_d4]) (by norm_num) hsin (by norm_num) hcos_hi hα_hi
      {shiftSrc} (by norm_num)"
        ok := true
        detail := s!"歯先歯厚 {fmt6 (tipThickness g)} mm（φ(t_max) ≤ {fmt6 (v.tipShiftHi z x)} \
< {blo} ≤ ψ）"
        fix := "" }
    else
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := "", ok := g.tipHalfAngle > 0.0
        detail := s!"歯先歯厚 {fmt6 (tipThickness g)} mm"
        fix := if g.tipHalfAngle > 0.0 then "" else "転位を減らすか歯数を増やす" }
  let ratioGoal : Goal :=
    if v.ratioProvable then
      { label := "かみあい率", statement := "1 ≤ ε"
        src := s!"theorem verified_contactRatio :
    1 ≤ contactRatio {gn "₁"} {gn "₂"} (standardCenterDistance {gn "₁"} {gn "₂"}) α := by
  have hcd : standardCenterDistance {gn "₁"} {gn "₂"} = ({cd} : ℝ) := by
    norm_num [standardCenterDistance, {gn "₁"}, {gn "₂"}, g₁, g₂]
  rw [hcd]
  refine one_le_contactRatio_of_bounds {gn "₁"} {gn "₂"} {cd} α
    (A₁ := {fmt6 (v.approachLo v.z1 v.x1)}) (A₂ := {fmt6 (v.approachLo v.z2 v.x2)})
    (P := {fmt6 v.basePitchHi}) (S := {ahi})
    ?_ ?_ (le_trans (Real.sin_le hα.le) hα_hi) (by norm_num) ?_ (by norm_num)
  · refine le_approachLength_of_le_sq {gn "₁"} (by norm_num) ?_
    rw [hrb₁, hra₁]; nlinarith [hcos_hi, hcos_lo]
  · refine le_approachLength_of_le_sq {gn "₂"} (by norm_num) ?_
    rw [hrb₂, hra₂]; nlinarith [hcos_hi, hcos_lo]
  · exact basePitch_le_of_bounds {gn "₁"} (Q := 3.1416) (C := {chi})
      (by linarith [Real.pi_lt_d4]) hcos_hi (by norm_num) {gn "₁"}.module_pos
      (by norm_num [{gn "₁"}, g₁])"
        ok := true
        detail := s!"ε = {fmt6 p.contactRatio}（p_b ≤ {fmt6 v.basePitchHi} ≤ L_a）"
        fix := "" }
    else
      { label := "かみあい率", statement := "1 ≤ ε"
        src := "", ok := p.contactRatio ≥ 1.0
        detail := s!"ε = {fmt6 p.contactRatio}"
        fix := if p.contactRatio ≥ 1.0 then "" else "歯数を増やすか圧力角を下げる" }
  -- 角度転位（`x₁ + x₂ > 0`）: 作用圧力角の存在・作用中心距離・頂隙・かみ合い
  let kBinders :=
    s!"(αw : ℝ) (hw : IsWorkingPressureAngle g₁' g₂' αw)
    (k₁ : g₁'.dedendumOffset - g₁'.addendumOffset <
      g₁'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw))
    (k₂ : g₂'.dedendumOffset - g₂'.addendumOffset <
      g₂'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw))"
  let shiftNote : Array Goal :=
    if v.standard || v.shiftSumZero then #[]
    else match v.betaDeg with
    | none => #[
      { label := "転位量の和", statement := "0 ≤ x₁ + x₂"
        src := "", ok := false
        detail := s!"x₁ = {x1}, x₂ = {x2}（和 {fmt6 (v.x1 + v.x2)}）"
        fix := if v.x1 + v.x2 < 0.0 then
            "転位量の和を 0 以上にする（和が負だと a_w < a₀ になり、中間値の定理による α_w の構成が使えない）"
          else "転位量の和を小さくする（α_w の探索上限 β が 57° に届かなかった）" }]
    | some bd => #[
      { label := "作用圧力角の存在", statement := "∃ α_w ∈ [0, β], inv α_w = inv α + 2Σx tanα/Σz"
        src := s!"theorem verified_workingPressureAngle :
    ∃ αw, IsWorkingPressureAngle g₁' g₂' αw ∧ αw ∈ Set.Icc 0 β := by
  refine exists_workingPressureAngle g₁' g₂' hβ0 hβ_lt (by norm_num [g₁', g₂']) ?_
  have hz : ((g₁'.teeth : ℕ) : ℝ) + ((g₂'.teeth : ℕ) : ℝ) = {toString (v.z1 + v.z2)} := by
    norm_num [g₁', g₂', g₁, g₂]
  have hx : g₁'.profileShift + g₂'.profileShift = ({fmt6 (v.x1 + v.x2)} : ℝ) := by
    norm_num [g₁', g₂']
  have hα : g₁'.pressureAngle = α := rfl
  rw [hα, hz, hx]
  linarith [hinvα_hi, htan_hi, hinvβ_lo]"
        ok := true
        detail := s!"α_w = {fmt6 (p.workingPressureAngle * 180.0 / pi)}°（探索上限 β = {fmt6 bd}°）"
        fix := "" },
      { label := "作用中心距離", statement := "a₀ ≤ a_w"
        src := s!"theorem verified_workingCenterDistance (αw : ℝ)
    (hw : IsWorkingPressureAngle g₁' g₂' αw) :
    standardCenterDistance g₁' g₂' ≤ workingCenterDistance g₁' g₂' αw :=
  standardCenterDistance_le_workingCenterDistance g₁' g₂' hw (by norm_num [g₁', g₂'])"
        ok := true
        detail := s!"a₀ = {cd} → a_w = {fmt6 p.workingCenterDistance} mm", fix := "" },
      { label := "頂隙（角度転位）", statement := "頂隙 = 0.25 m"
        src := s!"theorem verified_radialGap_shifted {kBinders} :
    radialGap (g₁'.withAddendumShortening _ k₁) (g₂'.withAddendumShortening _ k₂)
        (workingCenterDistance (g₁'.withAddendumShortening _ k₁)
          (g₂'.withAddendumShortening _ k₂) αw) = 0.25 * ({m} : ℝ) := by
  have hpair := shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hw k₁ k₂
  rw [radialGap_shifted _ _ αw hpair rfl rfl]
  norm_num [g₁', g₁]"
        ok := true
        detail := s!"Δy = {fmt6 p.addendumShorteningFactor}（歯末のたけ減少）", fix := "" },
      { label := "かみ合い（角度転位）", statement := "Meshes g₁ g₂ a_w"
        src := s!"theorem verified_meshes_shifted {kBinders} :
    Meshes (g₁'.withAddendumShortening _ k₁) (g₂'.withAddendumShortening _ k₂)
      (workingCenterDistance (g₁'.withAddendumShortening _ k₁)
        (g₂'.withAddendumShortening _ k₂) αw) :=
  meshes_shifted _ _ αw
    (shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hw k₁ k₂) rfl rfl rfl rfl"
        ok := true
        detail := s!"頂隙 {fmt6 p.radialGap} / {fmt6 p.radialGap'} mm", fix := "" }]
  { prelude := prelude.map withOpens
    goals := (fun (gs : Array Goal) => gs.map (fun g => { g with src := withOpens g.src })) <|
      sameDesign ++ #[teethGoal v.z1 "₁", teethGoal v.z2 "₂"] ++ shiftNote ++ meshGoals ++ cosGoal ++
        closedGoal v.z1 "₁" v.x1 ++ closedGoal v.z2 "₂" v.x2 ++
        #[undercutGoal v.z1 "₁" v.x1 g1, undercutGoal v.z2 "₂" v.x2 g2,
          tipGoal v.z1 g1 "₁" v.x1, tipGoal v.z2 g2 "₂" v.x2, ratioGoal] }

/-- 検証用 Lean ファイルを生成する。 -/
def verifyFile (v : VerifySpec) : String :=
  let pl := plan v
  let body := (pl.prelude.map (· ++ "\n\n")).foldl (· ++ ·) "" ++
    (pl.goals.filterMap (fun g =>
      if g.src.isEmpty then none
      else some s!"-- {g.label}: `{g.statement}`\n{g.src}\n\n")).foldl (· ++ ·) ""
  let notes := (pl.goals.filterMap (fun g =>
      if g.ok && g.fix.isEmpty then none
      else some s!"-- {if g.ok then "・" else "⚠"} {g.label}: {g.detail}{if g.fix.isEmpty then "" else s!" → {g.fix}"}\n")).foldl (· ++ ·) ""
s!"import GearMesh2D

/-!
# gearcad verify が生成した検証ファイル

パラメータ: `m = {fmt6 v.module}`, `z₁ = {v.z1}`, `z₂ = {v.z2}`, `α = {fmt6 v.degrees}°`

`GearMesh2D` の定理で、このパラメータの歯車ペアが本当にかみ合うことを検証する。
このファイルがコンパイルできること自体が証明になっている。

Float 側の計算値（参考、証明ではない）:
```
{pairReport v.pair}
```
-/

namespace GearCadVerified

open GearMesh2D GearProfile

{body}{notes}
end GearCadVerified
"

end GearCad
