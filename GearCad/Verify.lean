import GearCad.Diagnostics

/-!
# Lean 検証ファイルの生成

OpenSCAD がパラメータからメッシュを作るように、`gearcad` はパラメータから
**Lean のファイル** を作る。生成されたファイルは `GearMesh2D` の定理を使って
「このパラメータの歯車ペアが本当にかみ合うか」を検証する。
Lean のコンパイルが通れば、それが証明になっている。

Float 側の計算は判定の下準備（どの定理が適用できるか、数値の下界・上界）に使い、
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
  deriving Repr, Inhabited

namespace VerifySpec

def spec1 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z1, pressureAngleDeg := v.degrees }

def spec2 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z2, pressureAngleDeg := v.degrees }

/-- `π > 3.1415` から得る `α` の下界。 -/
def alphaLo (v : VerifySpec) : Float := floorTo 6 (3.1415 * v.degrees / 180.0)

/-- `π < 3.1416` から得る `α` の上界。 -/
def alphaHi (v : VerifySpec) : Float := ceilTo 6 (3.1416 * v.degrees / 180.0)

def alphaSqHi (v : VerifySpec) : Float := ceilTo 6 (v.alphaHi * v.alphaHi)

def alphaCubeHi (v : VerifySpec) : Float :=
  ceilTo 6 (v.alphaSqHi * v.alphaHi)

/-- `sin α ≥ α - α³/6` から得る下界。 -/
def sinLo (v : VerifySpec) : Float := floorTo 6 (v.alphaLo - v.alphaCubeHi / 6.0)

/-- 閉曲線歯廓の仮定（`cos α ≥ 3/4`）が証明できるか。 -/
def cosProvable (v : VerifySpec) : Bool := 1.0 - v.alphaHi * v.alphaHi / 2.0 ≥ 0.75

/-- 切下げなしが証明できるか（`z sin²α ≥ 2`）。 -/
def noUndercutProvable (v : VerifySpec) : Bool :=
  v.z1.toFloat * v.sinLo * v.sinLo ≥ 2.0 && v.z2.toFloat * v.sinLo * v.sinLo ≥ 2.0

/-- 切下げが起きることが証明できるか（`z sin²α < 2`、`sin α ≤ α ≤ α_hi` から）。 -/
def undercutProvable (v : VerifySpec) : Bool :=
  v.z1.toFloat * v.alphaHi * v.alphaHi < 2.0

def teethOk (v : VerifySpec) : Bool := v.z1 ≥ 17 ∧ v.z2 ≥ 17

end VerifySpec

/-- 検証用 Lean ファイルの本文を生成する。 -/
def verifyFile (v : VerifySpec) : String :=
  let m := fmt6 v.module
  let d := fmt6 v.degrees
  let z1 := toString v.z1
  let z2 := toString v.z2
  let alo := fmt6 v.alphaLo
  let ahi := fmt6 v.alphaHi
  let a2 := fmt6 v.alphaSqHi
  let a3 := fmt6 v.alphaCubeHi
  let slo := fmt6 v.sinLo
  let p : PairSpec := { gear1 := v.spec1, gear2 := v.spec2 }
  let header :=
s!"import GearMesh2D

/-!
# gearcad verify が生成した検証ファイル

パラメータ: `m = {m}`, `z₁ = {z1}`, `z₂ = {z2}`, `α = {d}°`

`GearMesh2D` の定理で、このパラメータの歯車ペアが本当にかみ合うことを検証する。
このファイルがコンパイルできること自体が証明になっている。

Float 側の計算値（参考、証明ではない）:
```
{pairReport p}
```
-/

namespace GearCadVerified

open GearMesh2D GearProfile

/-- 圧力角 `{d}°`。 -/
noncomputable def α : ℝ := Real.pi * {d} / 180

theorem hm : (0 : ℝ) < {m} := by norm_num
theorem hz₁ : 0 < {z1} := by norm_num
theorem hz₂ : 0 < {z2} := by norm_num
theorem hα : 0 < α := by unfold α; linarith [Real.pi_pos]
theorem hα' : α < Real.pi / 2 := by unfold α; linarith [Real.pi_pos]

/-- 歯車 1（`z = {z1}`）。 -/
noncomputable def g₁ : GearProfile := mkStandard {m} {z1} α hm hz₁ hα hα'

/-- 歯車 2（`z = {z2}`）。 -/
noncomputable def g₂ : GearProfile := mkStandard {m} {z2} α hm hz₂ hα hα'

/-! ## 圧力角の数値評価（`3.1415 < π < 3.1416`） -/

theorem hα_lo : ({alo} : ℝ) ≤ α := by unfold α; linarith [Real.pi_gt_d4]
theorem hα_hi : α ≤ ({ahi} : ℝ) := by unfold α; linarith [Real.pi_lt_d4]
"
  let meshPart :=
    if v.teethOk then
s!"
/-! ## かみ合い -/

/-- **標準中心距離でかみ合う。** -/
theorem verified_meshes : Meshes g₁ g₂ (standardCenterDistance g₁ g₂) :=
  nominal_meshes_mkStandard hm hα hα' hz₁ hz₂ (by norm_num) (by norm_num)

/-- **臨界公差は `m/4`。** -/
theorem verified_L_max : L_max g₁ g₂ = {m} / 4 :=
  L_max_mkStandard hm hα hα' hz₁ hz₂

/-- **設計どおりの伝達比でかみ合う。** -/
theorem verified_transmission :
    correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂) :=
  correctTransmission_mkStandard hm hα hα' hz₁ hz₂ (by norm_num) (by norm_num)
"
    else
s!"
-- ⚠ z₁ = {z1}, z₂ = {z2}: `standard_design` は `z ≥ 17` を要求するので、
--   かみ合い・臨界公差・伝達比の定理は適用できない。
"
  let closedTooth1 :=
    if v.z1 ≥ 17 then
s!"
/-- **閉曲線歯廓の仮定が成り立つ（歯車 1）。** -/
theorem verified_closedTooth₁ : ClosedToothHypotheses g₁ :=
  closedToothHypotheses_mkStandard hm hα hα' hz₁ (by norm_num) verified_cos
"
    else s!"
-- ⚠ z₁ = {z1} < 17 なので閉曲線歯廓の仮定は自動導出できない。
"
  let closedTooth2 :=
    if v.z2 ≥ 17 then
s!"
/-- **閉曲線歯廓の仮定が成り立つ（歯車 2）。** -/
theorem verified_closedTooth₂ : ClosedToothHypotheses g₂ :=
  closedToothHypotheses_mkStandard hm hα hα' hz₂ (by norm_num) verified_cos
"
    else s!"
-- ⚠ z₂ = {z2} < 17 なので閉曲線歯廓の仮定は自動導出できない。
"
  let cosPart :=
    if v.cosProvable then
s!"
/-! ## 閉曲線歯廓 -/

theorem verified_cos : (3 : ℝ) / 4 ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  nlinarith [hα_hi, hα.le]
" ++ closedTooth1 ++ closedTooth2
    else
s!"
-- ⚠ α = {d}° では `cos α ≥ 3/4` を `1 - α²/2 ≤ cos α` からは示せない
--   （閉曲線歯廓の仮定は別途評価が要る）。
"
  let undercutPart :=
    if v.noUndercutProvable then
s!"
/-! ## 切下げ -/

theorem verified_sin : ({slo} : ℝ) ≤ Real.sin α := by
  have h := Real.sin_ge_sub_cube (x := α) hα.le
  have h2 : α ^ 2 ≤ ({a2} : ℝ) := by nlinarith [hα.le, hα_hi]
  have h3 : α ^ 3 ≤ ({a3} : ℝ) := by nlinarith [h2, hα.le, hα_hi]
  linarith [hα_lo]

/-- **切下げが起きない。** -/
theorem verified_noUndercut₁ : NoUndercut g₁ :=
  noUndercut_mkStandard hm hα hα' hz₁
    (by push_cast; nlinarith [verified_sin, sq_nonneg (Real.sin α - ({slo} : ℝ))])

theorem verified_noUndercut₂ : NoUndercut g₂ :=
  noUndercut_mkStandard hm hα hα' hz₂
    (by push_cast; nlinarith [verified_sin, sq_nonneg (Real.sin α - ({slo} : ℝ))])
"
    else if v.undercutProvable then
s!"
/-! ## 切下げ -/

theorem verified_sin_le : Real.sin α ≤ ({ahi} : ℝ) :=
  le_trans (Real.sin_le hα.le) hα_hi

/-- **切下げが起きる**（`z sin²α < 2`、`noUndercut_iff_teeth_ge` の否定側）。 -/
theorem verified_undercut : ((({z1} : ℕ) : ℝ)) * Real.sin α ^ 2 < 2 := by
  have h0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.le (by linarith [Real.pi_pos, hα'])
  push_cast
  nlinarith [verified_sin_le, h0]
"
    else
s!"
-- ⚠ `π` の粗い評価では切下げの有無を判定できなかった（限界歯数の近傍）。
"
  header ++ meshPart ++ cosPart ++ undercutPart ++ "\nend GearCadVerified\n"

end GearCad
