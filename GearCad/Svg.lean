import GearCad.Curve

/-!
# SVG 出力

歯形・かみ合い図を SVG で書き出す。座標は数学の向き（y 上向き）のまま扱い、
`scale(1,-1)` で SVG の座標系に合わせる。
-/

namespace GearCad

/-- 小数 4 桁に丸めて文字列化する。 -/
def fmt (x : Float) : String := toString ((x * 10000.0).round / 10000.0)

/-- 点列の境界箱。 -/
structure Box where
  xmin : Float
  ymin : Float
  xmax : Float
  ymax : Float
  deriving Repr, Inhabited

def Box.empty : Box := ⟨1.0e18, 1.0e18, -1.0e18, -1.0e18⟩

def Box.add (b : Box) (p : Pt) : Box :=
  ⟨min b.xmin p.x, min b.ymin p.y, max b.xmax p.x, max b.ymax p.y⟩

def Box.union (b c : Box) : Box :=
  ⟨min b.xmin c.xmin, min b.ymin c.ymin, max b.xmax c.xmax, max b.ymax c.ymax⟩

def bbox (pts : Array Pt) : Box := pts.foldl Box.add Box.empty

/-- 閉じた折れ線の `path` データ（`d` 属性）。 -/
def pathData (pts : Array Pt) : String :=
  let r := pts.foldl (init := ("", true)) fun (acc, first) p =>
    (acc ++ (if first then "M" else "L") ++ fmt p.x ++ " " ++ fmt p.y ++ " ", false)
  r.1 ++ "Z"

/-- 折れ線。 -/
def svgPolyline (pts : Array Pt) (stroke : String) (w : Float) (closed : Bool := false) :
    String :=
  let d := String.intercalate " " (pts.toList.map fun p => s!"{fmt p.x},{fmt p.y}")
  let tag := if closed then "polygon" else "polyline"
  s!"<{tag} points=\"{d}\" fill=\"none\" stroke=\"{stroke}\" stroke-width=\"{fmt w}\" />"

def svgCircle (cx cy r : Float) (stroke : String) (w : Float) (dash : String := "") : String :=
  let da := if dash == "" then "" else s!" stroke-dasharray=\"{dash}\""
  s!"<circle cx=\"{fmt cx}\" cy=\"{fmt cy}\" r=\"{fmt r}\" fill=\"none\" \
stroke=\"{stroke}\" stroke-width=\"{fmt w}\"{da} />"

def svgLine (p q : Pt) (stroke : String) (w : Float) (dash : String := "") : String :=
  let da := if dash == "" then "" else s!" stroke-dasharray=\"{dash}\""
  s!"<line x1=\"{fmt p.x}\" y1=\"{fmt p.y}\" x2=\"{fmt q.x}\" y2=\"{fmt q.y}\" \
stroke=\"{stroke}\" stroke-width=\"{fmt w}\"{da} />"

def svgDot (p : Pt) (r : Float) (fill : String) : String :=
  s!"<circle cx=\"{fmt p.x}\" cy=\"{fmt p.y}\" r=\"{fmt r}\" fill=\"{fill}\" />"

/-- SVG 文書にまとめる。 -/
def svgDoc (b : Box) (body : String) : String :=
  let w := b.xmax - b.xmin
  let h := b.ymax - b.ymin
  let pad := 0.06 * max w h
  let vx := b.xmin - pad
  let vy := -(b.ymax + pad)
  let vw := w + 2.0 * pad
  let vh := h + 2.0 * pad
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"{fmt vx} {fmt vy} {fmt vw} {fmt vh}\" \
width=\"900\" height=\"{fmt (900.0 * vh / vw)}\">\n\
<rect x=\"{fmt vx}\" y=\"{fmt vy}\" width=\"{fmt vw}\" height=\"{fmt vh}\" fill=\"white\" />\n\
<g transform=\"scale(1,-1)\">\n{body}\n</g>\n</svg>\n"

/-- 補助円（基円・ピッチ円・歯先円・歯底円）。 -/
def svgGuides (g : GearSpec) (cx : Float) (lw : Float) : String :=
  String.intercalate "\n"
    [ svgCircle cx 0.0 g.pitchRadius "#3b82f6" lw "1.2,0.8"
    , svgCircle cx 0.0 g.baseRadius "#a855f7" lw "0.6,0.6"
    , svgCircle cx 0.0 g.addendumRadius "#94a3b8" (lw * 0.7) "0.3,0.6"
    , svgCircle cx 0.0 g.dedendumRadius "#94a3b8" (lw * 0.7) "0.3,0.6" ]

/-- 1 個の歯車の SVG。 -/
def svgGear (g : GearSpec) (style : RootStyle) (guides : Bool := true) : String :=
  let pts := gearOutline g style 24 12 8 8
  let lw := g.module * 0.06
  let body :=
    (if guides then svgGuides g 0.0 lw ++ "\n" else "") ++
      svgPolyline pts "#111827" lw true
  svgDoc (bbox pts) body

/-- かみ合う 2 歯車の SVG。 -/
def svgPair (p : PairSpec) (style : RootStyle) (guides : Bool := true) : String :=
  let pts1 := pairOutline1 p style 24 12 8 8
  let pts2 := pairOutline2 p style 24 12 8 8
  let lw := p.gear1.module * 0.06
  let (la0, la1) := lineOfActionSegment p
  let (c0, c1) := contactSegment p
  let body := String.intercalate "\n"
    [ if guides then svgGuides p.gear1 0.0 lw else ""
    , if guides then svgGuides p.gear2 p.a lw else ""
    , svgPolyline pts1 "#111827" lw true
    , svgPolyline pts2 "#111827" lw true
    , svgLine la0 la1 "#ef4444" (lw * 0.8) "1.0,0.8"
    , svgLine c0 c1 "#ef4444" (lw * 1.6)
    , svgDot (pitchPoint p) (lw * 3.0) "#2563eb"
    , svgDot ⟨0.0, 0.0⟩ (lw * 2.0) "#111827"
    , svgDot ⟨p.a, 0.0⟩ (lw * 2.0) "#111827" ]
  svgDoc ((bbox pts1).union (bbox pts2)) body

end GearCad
