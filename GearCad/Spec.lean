/-!
# 設計パラメータと導出量（Float 版）

`GearMesh2D` の定義（`ℝ` 上・証明用）を `Float` に移した計算モデル。
定義は 1 対 1 に対応させ、対応する `ℝ` 版の名前をコメントで示す。

`Real` は Lean では計算できないので、作図には Float の写しが要る。
逆に Float では証明できないので、**パラメータの妥当性は `gearcad verify` が
生成する Lean ファイルを `GearMesh2D` の定理で検証する**（`GearCad/Verify.lean`）。
-/

namespace GearCad

/-- 円周率。 -/
def pi : Float := 3.141592653589793

/-- 2D の点。 -/
structure Pt where
  x : Float
  y : Float
  deriving Repr, Inhabited

namespace Pt

def rotate (θ : Float) (p : Pt) : Pt :=
  ⟨θ.cos * p.x - θ.sin * p.y, θ.sin * p.x + θ.cos * p.y⟩

/-- x 軸に関する鏡映（`GearMesh2D.mirrorPoint`）。 -/
def mirror (p : Pt) : Pt := ⟨p.x, -p.y⟩

def add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y⟩

def sub (p q : Pt) : Pt := ⟨p.x - q.x, p.y - q.y⟩

def smul (c : Float) (p : Pt) : Pt := ⟨c * p.x, c * p.y⟩

def norm (p : Pt) : Float := (p.x * p.x + p.y * p.y).sqrt

/-- 極座標の点（`GearMesh2D.circularArcPoint`）。 -/
def polar (r θ : Float) : Pt := ⟨r * θ.cos, r * θ.sin⟩

end Pt

/-- 歯車の設計パラメータ（`GearMesh2D.GearProfile` の Float 版）。 -/
structure GearSpec where
  /-- モジュール [mm]。 -/
  module : Float := 2.0
  /-- 歯数。 -/
  teeth : Nat := 20
  /-- 圧力角 [度]。 -/
  pressureAngleDeg : Float := 20.0
  /-- 転位係数 `x`。 -/
  profileShift : Float := 0.0
  /-- 歯末のたけ減少係数 `Δy`。 -/
  addendumShortening : Float := 0.0
  /-- 設計上の歯厚減少 `Δs` [mm]（バックラッシュを作るために歯を薄く切る量）。 -/
  toothThinning : Float := 0.0
  deriving Repr, Inhabited

namespace GearSpec

def z (g : GearSpec) : Float := g.teeth.toFloat

/-- 圧力角 [rad]。 -/
def alpha (g : GearSpec) : Float := g.pressureAngleDeg * pi / 180.0

/-- ピッチ半径 `r_p = m z / 2`（`GearProfile.pitchRadius`）。 -/
def pitchRadius (g : GearSpec) : Float := g.module * g.z / 2.0

/-- 基円半径 `r_b = r_p cos α`（`GearProfile.baseRadius`）。 -/
def baseRadius (g : GearSpec) : Float := g.pitchRadius * g.alpha.cos

/-- 歯先円半径 `r_a = r_p + m(1 + x - Δy)`（`GearProfile.addendumRadius`）。 -/
def addendumRadius (g : GearSpec) : Float :=
  g.pitchRadius + g.module * (1.0 + g.profileShift - g.addendumShortening)

/-- 歯底円半径 `r_d = r_p - m(1.25 - x)`（`GearProfile.dedendumRadius`）。 -/
def dedendumRadius (g : GearSpec) : Float :=
  g.pitchRadius - g.module * (1.25 - g.profileShift)

/-- involute パラメータの上限 `t_max = √((r_a/r_b)² - 1)`（`GearProfile.involuteTMax`）。 -/
def involuteTMax (g : GearSpec) : Float :=
  let ratio := g.addendumRadius / g.baseRadius
  (ratio * ratio - 1.0).sqrt

/-- involute 関数 `inv α = tan α - α`（`involuteFunction`）。 -/
def invFn (θ : Float) : Float := θ.tan - θ

/-- involute の極角 `φ(t) = t - arctan t`（`involuteAngleShift`）。 -/
def phi (t : Float) : Float := t - t.atan

/-- 転位による半歯角の増分 `2x tanα/z`（`profileShiftAngle`）。 -/
def profileShiftAngle (g : GearSpec) : Float :=
  2.0 * g.profileShift * g.alpha.tan / g.z

/-- 歯厚減少を半歯角に直したもの `Δs/(2 r_p)`（`toothThinningAngle`）。 -/
def toothThinningAngle (g : GearSpec) : Float := g.toothThinning / (2.0 * g.pitchRadius)

/-- ピッチ円上の半歯角 `π/(2z) + 2x tanα/z - Δs/(2r_p)`（`pitchHalfAngle`）。 -/
def pitchHalfAngle (g : GearSpec) : Float :=
  pi / (2.0 * g.z) + g.profileShiftAngle - g.toothThinningAngle

/-- 基円上の半歯角 `ψ = pitchHalfAngle + inv α`（`toothHalfAngle`）。 -/
def toothHalfAngle (g : GearSpec) : Float := g.pitchHalfAngle + invFn g.alpha

/-- ピッチ円上の歯厚 `s = m(π/2 + 2x tan α) - Δs`（`pitchToothThickness`）。 -/
def pitchToothThickness (g : GearSpec) : Float :=
  g.module * (pi / 2.0 + 2.0 * g.profileShift * g.alpha.tan) - g.toothThinning

/-- 歯先の半歯角 `ψ_a = ψ - φ(t_max)`（`tipHalfAngle`）。正なら歯先が尖らない。 -/
def tipHalfAngle (g : GearSpec) : Float := g.toothHalfAngle - phi g.involuteTMax

/-- 工具の切り込み深さ `m(1 - x)`（`rackCutDepth`）。 -/
def rackCutDepth (g : GearSpec) : Float := g.module * (1.0 - g.profileShift)

/-- 頂隙込みの工具歯先深さ `m(1.25 - x)`（`rackTipDepth`）。 -/
def rackTipDepth (g : GearSpec) : Float := g.module * (1.25 - g.profileShift)

/-- 干渉点までの距離 `r_p sin α`（`interferenceDistance`）。 -/
def interferenceDistance (g : GearSpec) : Float := g.pitchRadius * g.alpha.sin

/-- 工具コーナーが接触点に来る転がり角 `φ_c = h/(r_b sin α)`（`cornerContactRollAngle`）。 -/
def cornerContactRollAngle (g : GearSpec) (h : Float) : Float :=
  h / (g.baseRadius * g.alpha.sin)

/-- トロコイドが最も深くなる転がり角 `φ_min = h tan α / r_p`（`filletMinRollAngle`）。 -/
def filletMinRollAngle (g : GearSpec) (h : Float) : Float :=
  h * g.alpha.tan / g.pitchRadius

/-- フォーム点の involute パラメータ `t_F = tan α - φ_c`（`formParam`）。 -/
def formParam (g : GearSpec) (h : Float) : Float :=
  g.alpha.tan - g.cornerContactRollAngle h

/-- 基礎円ピッチ `p_b = π m cos α`（`basePitch`）。 -/
def basePitch (g : GearSpec) : Float := pi * g.module * g.alpha.cos

/-- 作用線上の寄与 `√(r_a² - r_b²)`（`approachLength`）。 -/
def approachLength (g : GearSpec) : Float :=
  (g.addendumRadius * g.addendumRadius - g.baseRadius * g.baseRadius).sqrt

/-- 切下げ限界歯数 `2(1 - x)/sin²α`（`undercutTeethLimit`）。 -/
def undercutTeethLimit (g : GearSpec) : Float :=
  let s := g.alpha.sin
  2.0 * (1.0 - g.profileShift) / (s * s)

/-- 切下げがないか（`NoUndercut`）。 -/
def noUndercut (g : GearSpec) : Bool := g.undercutTeethLimit ≤ g.z

end GearSpec

/-- 2 歯車ペアの配置。 -/
structure PairSpec where
  gear1 : GearSpec
  gear2 : GearSpec
  /-- 中心距離 [mm]。既定は標準中心距離。 -/
  centerDistance : Option Float := none
  /-- 歯車 1 の回転角 [rad]。 -/
  theta : Float := 0.0
  deriving Repr, Inhabited

namespace PairSpec

/-- 標準中心距離 `a₀ = m(z₁ + z₂)/2`（`standardCenterDistance`）。 -/
def standardCenterDistance (p : PairSpec) : Float :=
  p.gear1.module * (p.gear1.z + p.gear2.z) / 2.0

def a (p : PairSpec) : Float := p.centerDistance.getD p.standardCenterDistance

/-- かみ合うための歯車 2 の位相（歯数が偶数なら半ピッチずらす）。 -/
def phaseOffset (p : PairSpec) : Float :=
  if p.gear2.teeth % 2 == 0 then pi / p.gear2.z else 0.0

/-- 歯車 2 の回転角（逆回転、伝達比は歯数比）。 -/
def theta2 (p : PairSpec) : Float :=
  p.phaseOffset - p.theta * p.gear1.z / p.gear2.z

/-- 頂隙 `a - (r_a1 + r_d2)`（`radialGap`）。 -/
def radialGap (p : PairSpec) : Float :=
  p.a - (p.gear1.addendumRadius + p.gear2.dedendumRadius)

def radialGap' (p : PairSpec) : Float :=
  p.a - (p.gear2.addendumRadius + p.gear1.dedendumRadius)

/-- 臨界公差 `L_max`（`L_max`）。 -/
def lMax (p : PairSpec) : Float := max 0.0 (min p.radialGap p.radialGap')

/-! ### 角度転位（転位量の和が 0 でない場合）

`inv α_w = inv α + 2(x₁+x₂) tan α/(z₁+z₂)` を二分法で解き、作用中心距離
`a_w = a₀ cos α / cos α_w` と歯末のたけ減少 `Δy = (x₁+x₂) - (a_w-a₀)/m` を出す
（`Theorems/AngleShiftMesh.lean` の `IsWorkingPressureAngle` と同じ式）。 -/

/-- 転位量の和 `x₁ + x₂`。 -/
def shiftSum (p : PairSpec) : Float := p.gear1.profileShift + p.gear2.profileShift

/-- `inv α_w` の目標値。 -/
def workingInv (p : PairSpec) : Float :=
  GearSpec.invFn p.gear1.alpha +
    2.0 * p.shiftSum * p.gear1.alpha.tan / (p.gear1.z + p.gear2.z)

private def bisectInv (target : Float) : Nat → Float → Float → Float
  | 0, lo, hi => (lo + hi) / 2.0
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2.0
    if GearSpec.invFn mid < target then bisectInv target n mid hi else bisectInv target n lo mid

/-- 作用圧力角 `α_w`（`inv` の逆解、二分法 60 回）。

`inv α_w` の目標値が負のときは解が存在しない（負の転位が大きすぎてかみ合わない）。
その場合は基準圧力角を返し、歯末のたけ減少も施さない。 -/
def workingPressureAngle (p : PairSpec) : Float :=
  if p.shiftSum == 0.0 || p.workingInv ≤ 0.0 then p.gear1.alpha
  else bisectInv p.workingInv 60 0.0 (1.5)

/-- 作用圧力角が存在するか（目標値が正）。 -/
def hasWorkingPressureAngle (p : PairSpec) : Bool :=
  p.shiftSum == 0.0 || p.workingInv > 0.0

/-- 作用中心距離 `a_w = a₀ cos α / cos α_w`。 -/
def workingCenterDistance (p : PairSpec) : Float :=
  p.standardCenterDistance * p.gear1.alpha.cos / p.workingPressureAngle.cos

/-- 中心距離増加係数 `y = (a_w - a₀)/m`。 -/
def centerDistanceIncrement (p : PairSpec) : Float :=
  (p.workingCenterDistance - p.standardCenterDistance) / p.gear1.module

/-- 歯末のたけ減少係数 `Δy = (x₁+x₂) - y`。 -/
def addendumShorteningFactor (p : PairSpec) : Float :=
  p.shiftSum - p.centerDistanceIncrement

/-- `Δy` を両歯車に施したペア（角度転位の実形状）。中心距離も `a_w` にする。 -/
def shortened (p : PairSpec) : PairSpec :=
  if p.shiftSum == 0.0 || p.workingInv ≤ 0.0 then p
  else
    let dy := p.addendumShorteningFactor
    { p with
      gear1 := { p.gear1 with addendumShortening := dy },
      gear2 := { p.gear2 with addendumShortening := dy },
      centerDistance := some (p.centerDistance.getD p.workingCenterDistance) }

/-- かみあい長さ `L_a = √(r_a1²-r_b1²) + √(r_a2²-r_b2²) - a sin α_w`（`lengthOfAction`）。 -/
def lengthOfAction (p : PairSpec) : Float :=
  p.gear1.approachLength + p.gear2.approachLength -
    p.a * p.workingPressureAngle.sin

/-- かみあい率 `ε = L_a / p_b`（`contactRatio`）。 -/
def contactRatio (p : PairSpec) : Float := p.lengthOfAction / p.gear1.basePitch

end PairSpec

end GearCad
