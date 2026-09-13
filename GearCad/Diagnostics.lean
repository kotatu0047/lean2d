import GearCad.Curve

/-!
# 診断値

`GearMesh2D` で証明した量を数値で出す。判定（切下げ・歯先の尖り・歯元干渉）は
Float の計算なので **証明ではない**。証明が要るときは `gearcad verify` が生成する
Lean ファイルを `GearMesh2D` の定理で検証する。
-/

namespace GearCad

/-- フォーム円半径（`formRadius`）。 -/
def formRadius (g : GearSpec) : Float :=
  let s := g.interferenceDistance - g.rackCutDepth / g.alpha.sin
  (g.baseRadius * g.baseRadius + s * s).sqrt

/-- フォーム点の作用線上の位置（`formPos`）。 -/
def formPos (g : GearSpec) : Float :=
  g.interferenceDistance - g.rackCutDepth / g.alpha.sin

/-- 歯先の歯厚 `2 r_a ψ_a`。 -/
def tipThickness (g : GearSpec) : Float := 2.0 * g.addendumRadius * g.tipHalfAngle

/-- 円ピッチ `p = π m`（`circularPitch`）。 -/
def circularPitch (g : GearSpec) : Float := pi * g.module

/-- ピッチ円上の公称歯厚 `π m / 2`（`nominalToothThickness`）。 -/
def nominalToothThickness (g : GearSpec) : Float := pi * g.module / 2.0

def fmt6 (x : Float) : String := toString ((x * 1000000.0).round / 1000000.0)

def yesNo (b : Bool) : String := if b then "OK" else "NG"

/-- 1 個の歯車の諸元。 -/
def gearReport (g : GearSpec) : String :=
  String.intercalate "\n"
    [ s!"  module m           = {fmt6 g.module}"
    , s!"  teeth z            = {g.teeth}"
    , s!"  pressure angle α   = {fmt6 g.pressureAngleDeg}°"
    , s!"  profile shift x    = {fmt6 g.profileShift}"
    , s!"  pitch radius  r_p  = {fmt6 g.pitchRadius}"
    , s!"  base radius   r_b  = {fmt6 g.baseRadius}"
    , s!"  tip radius    r_a  = {fmt6 g.addendumRadius}"
    , s!"  root radius   r_d  = {fmt6 g.dedendumRadius}"
    , s!"  form radius        = {fmt6 (formRadius g)}"
    , s!"  base pitch    p_b  = {fmt6 g.basePitch}"
    , s!"  tooth thickness    = {fmt6 g.pitchToothThickness} (at pitch circle)"
    , s!"  t_max              = {fmt6 g.involuteTMax}"
    , s!"  tip half angle ψ_a = {fmt6 g.tipHalfAngle} rad"
    , s!"  tip thickness      = {fmt6 (tipThickness g)}  [{yesNo (g.tipHalfAngle > 0.0)}: 歯先が尖らない]"
    , s!"  undercut limit z   = {fmt6 g.undercutTeethLimit}  [{yesNo g.noUndercut}: 切下げなし]" ]

/-- ペアの診断。 -/
def pairReport (p : PairSpec) : String :=
  -- 作用線上で相手の歯先が届く位置がフォーム点より外側なら、歯元に当たらない
  let s := p.a * p.workingPressureAngle.sin
  let noFillet1 := formPos p.gear1 ≤ max 0.0 (s - p.gear2.approachLength)
  let noFillet2 := formPos p.gear2 ≤ max 0.0 (s - p.gear1.approachLength)
  String.intercalate "\n"
    [ "[gear 1]", gearReport p.gear1
    , "[gear 2]", gearReport p.gear2
    , "[pair]"
    , s!"  center distance a  = {fmt6 p.a} (standard {fmt6 p.standardCenterDistance})"
    , s!"  radial gap (1→2)   = {fmt6 p.radialGap}  [{yesNo (p.radialGap ≥ 0.0)}]"
    , s!"  radial gap (2→1)   = {fmt6 p.radialGap'}  [{yesNo (p.radialGap' ≥ 0.0)}]"
    , s!"  L_max              = {fmt6 p.lMax}"
    , s!"  length of action   = {fmt6 p.lengthOfAction}"
    , s!"  contact ratio ε    = {fmt6 p.contactRatio}  [{yesNo (p.contactRatio ≥ 1.0)}: 接触が途切れない]"
    , s!"  fillet interference: gear1 {yesNo noFillet1}, gear2 {yesNo noFillet2}"
    , s!"  transmission ratio = {fmt6 (p.gear2.z / p.gear1.z)} : 1"
    , s!"  working α_w        = {fmt6 (p.workingPressureAngle * 180.0 / pi)}° \
(a_w = {fmt6 p.workingCenterDistance}, Δy = {fmt6 p.addendumShorteningFactor})" ]

end GearCad
