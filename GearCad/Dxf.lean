import GearCad.Curve
import GearCad.Svg

/-!
# DXF 出力

CAD に取り込めるよう、R12（AC1009）形式の `POLYLINE` / `VERTEX` / `SEQEND` を
出力する。単位は mm。
-/

namespace GearCad

private def dxfCode (code : Nat) (value : String) : String :=
  s!"{code}\n{value}\n"

/-- 閉じた折れ線を 1 本出力する。 -/
def dxfPolyline (layer : String) (pts : Array Pt) (closed : Bool := true) : String :=
  let header :=
    dxfCode 0 "POLYLINE" ++ dxfCode 8 layer ++ dxfCode 66 "1" ++
      dxfCode 70 (if closed then "1" else "0")
  let verts := pts.foldl (init := "") fun acc p =>
    acc ++ dxfCode 0 "VERTEX" ++ dxfCode 8 layer ++
      dxfCode 10 (fmt p.x) ++ dxfCode 20 (fmt p.y) ++ dxfCode 30 "0.0"
  header ++ verts ++ dxfCode 0 "SEQEND" ++ dxfCode 8 layer

/-- 円を 1 つ出力する。 -/
def dxfCircle (layer : String) (cx cy r : Float) : String :=
  dxfCode 0 "CIRCLE" ++ dxfCode 8 layer ++
    dxfCode 10 (fmt cx) ++ dxfCode 20 (fmt cy) ++ dxfCode 30 "0.0" ++ dxfCode 40 (fmt r)

/-- DXF 文書にまとめる。 -/
def dxfDoc (entities : String) : String :=
  dxfCode 0 "SECTION" ++ dxfCode 2 "HEADER" ++
    dxfCode 9 "$ACADVER" ++ dxfCode 1 "AC1009" ++
    dxfCode 9 "$INSUNITS" ++ dxfCode 70 "4" ++
    dxfCode 0 "ENDSEC" ++
  dxfCode 0 "SECTION" ++ dxfCode 2 "ENTITIES" ++ entities ++ dxfCode 0 "ENDSEC" ++
  dxfCode 0 "EOF"

/-- 1 個の歯車の DXF（外郭＋補助円）。 -/
def dxfGear (g : GearSpec) (style : RootStyle) (guides : Bool := true) : String :=
  let pts := gearOutline g style 24 12 8 8
  let gd :=
    if guides then
      dxfCircle "REF" 0.0 0.0 g.pitchRadius ++ dxfCircle "REF" 0.0 0.0 g.baseRadius
    else ""
  dxfDoc (dxfPolyline "GEAR" pts ++ gd)

/-- かみ合う 2 歯車の DXF。 -/
def dxfPair (p : PairSpec) (style : RootStyle) (guides : Bool := true) : String :=
  let pts1 := pairOutline1 p style 24 12 8 8
  let pts2 := pairOutline2 p style 24 12 8 8
  let gd :=
    if guides then
      dxfCircle "REF" 0.0 0.0 p.gear1.pitchRadius ++
        dxfCircle "REF" p.a 0.0 p.gear2.pitchRadius
    else ""
  dxfDoc (dxfPolyline "GEAR1" pts1 ++ dxfPolyline "GEAR2" pts2 ++ gd)

end GearCad
