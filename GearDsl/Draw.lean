/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearDsl.Basic
import ProofWidgets.Component.HtmlDisplay

/-!
# `#draw` — infoview に歯形を描く

`#draw pinion` で 1 個の歯車を、`#draw pinion ring` でかみ合いを、
ProofWidgets の HTML として infoview に表示する。歯形は `GearCad` の
サンプリング（`GearMesh2D` の定義の Float 版）をそのまま SVG にしたもの。
-/

open Lean Elab Command ProofWidgets GearCad

namespace GearDsl

private def attrs (l : List (String × String)) : Array (String × Json) :=
  (l.map fun (k, v) => (k, Json.str v)).toArray

private def svgPath (pts : Array Pt) (stroke : String) (w : Float) : Html :=
  .element "path" (attrs [("d", pathData pts), ("fill", "none"), ("stroke", stroke),
    ("strokeWidth", fmt w), ("strokeLinejoin", "round")]) #[]

private def svgCircle (cx cy r : Float) (stroke : String) (w : Float) (dash : String) : Html :=
  .element "circle" (attrs [("cx", fmt cx), ("cy", fmt cy), ("r", fmt r), ("fill", "none"),
    ("stroke", stroke), ("strokeWidth", fmt w), ("strokeDasharray", dash)]) #[]

private def svgLine (p q : Pt) (stroke : String) (w : Float) (dash : String) : Html :=
  .element "line" (attrs [("x1", fmt p.x), ("y1", fmt p.y), ("x2", fmt q.x), ("y2", fmt q.y),
    ("stroke", stroke), ("strokeWidth", fmt w), ("strokeDasharray", dash)]) #[]

private def svgDot (p : Pt) (r : Float) (fill : String) : Html :=
  .element "circle" (attrs [("cx", fmt p.x), ("cy", fmt p.y), ("r", fmt r), ("fill", fill)]) #[]

private def frame (xmin ymin w h : Float) (children : Array Html) : Html :=
  let width := 540.0
  .element "svg" (attrs
    [("viewBox", s!"{fmt xmin} {fmt (-(ymin + h))} {fmt w} {fmt h}"),
     ("width", fmt width), ("height", fmt (width * h / w))])
    #[.element "g" (attrs [("transform", "scale(1,-1)")]) children]

/-- 1 個の歯車の図。 -/
def gearHtml (g : GearSpec) (style : RootStyle) : Html :=
  let pts := gearOutline g style 22 12 8 6
  let lw := g.addendumRadius / 260.0
  let r := g.addendumRadius * 1.06
  frame (-r) (-r) (2.0 * r) (2.0 * r) #[
    svgCircle 0 0 g.pitchRadius "#c2410c" lw s!"{fmt (lw * 9)} {fmt (lw * 6)}",
    svgCircle 0 0 g.baseRadius "#c2410c" (lw * 0.8) s!"{fmt (lw * 3)} {fmt (lw * 4)}",
    svgPath pts "currentColor" (lw * 1.6),
    svgDot ⟨0, 0⟩ (lw * 3) "currentColor"]

/-- かみ合う 2 歯車の図（作用線・接触区間・ピッチ点つき）。 -/
def pairHtml (p : PairSpec) (style : RootStyle) : Html :=
  let o1 := pairOutline1 p style 22 12 8 6
  let o2 := pairOutline2 p style 22 12 8 6
  let (la0, la1) := lineOfActionSegment p
  let (c0, c1) := contactSegment p
  let rmax := max p.gear1.addendumRadius p.gear2.addendumRadius
  let xmin := -p.gear1.addendumRadius * 1.06
  let xmax := p.a + p.gear2.addendumRadius * 1.06
  let lw := rmax / 260.0
  frame xmin (-rmax * 1.06) (xmax - xmin) (2.12 * rmax) #[
    svgCircle 0 0 p.gear1.pitchRadius "#c2410c" lw s!"{fmt (lw * 9)} {fmt (lw * 6)}",
    svgCircle p.a 0 p.gear2.pitchRadius "#c2410c" lw s!"{fmt (lw * 9)} {fmt (lw * 6)}",
    svgCircle 0 0 p.gear1.baseRadius "#c2410c" (lw * 0.8) s!"{fmt (lw * 3)} {fmt (lw * 4)}",
    svgCircle p.a 0 p.gear2.baseRadius "#c2410c" (lw * 0.8) s!"{fmt (lw * 3)} {fmt (lw * 4)}",
    svgPath o1 "currentColor" (lw * 1.6),
    svgPath o2 "currentColor" (lw * 1.6),
    svgLine la0 la1 "#0e7490" (lw * 1.1) s!"{fmt (lw * 7)} {fmt (lw * 5)}",
    svgLine c0 c1 "#0e7490" (lw * 3.2) "",
    svgDot (pitchPoint p) (lw * 4) "#c2410c",
    svgDot ⟨0, 0⟩ (lw * 3) "currentColor",
    svgDot ⟨p.a, 0⟩ (lw * 3) "currentColor"]

/-- 歯形を infoview に描く。`#draw g` で 1 個、`#draw g₁ g₂` でかみ合い。 -/
syntax (name := drawCmd) "#draw " ident (ppSpace ident)? : command

@[command_elab drawCmd]
def elabDrawCmd : CommandElab := fun stx => do
  let a : TSyntax `ident := ⟨stx[1]⟩
  let s1 ← getGear a
  let html ←
    if stx[2].isNone then
      pure (gearHtml s1 .trochoid)
    else
      let b : TSyntax `ident := ⟨stx[2][0]⟩
      let s2 ← getGear b
      pure (pairHtml (PairSpec.shortened { gear1 := s1, gear2 := s2 }) .trochoid)
  logInfo (← liftCoreM (Lean.MessageData.ofHtml html "gear drawing"))

end GearDsl
