/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearDsl.Basic
import GearMesh2D
import ProofWidgets.Component.HtmlDisplay

/-!
# `#mesh` — かみ合いの検証

`#mesh pinion ring` は、宣言された 2 つの歯車について

1. Float の計算モデルで各証明義務の成否と「足りないもの」を出し、
2. 成立するものは `GearMesh2D` の定理でその場で証明し（エラボレートして確認）、

結果を infoview に並べる。`✔` は **Lean で証明済み**、`·` は数値のみの判定、
`✘` は不成立（何をすれば満たせるかを併記）。
-/

open Lean Elab Command GearCad ProofWidgets

namespace GearDsl

/-- 1 コマンド分のソースをその場でエラボレートし、エラーがあれば文字列で返す。

エラーメッセージはログに残さない（`#mesh` 自身の出力にまとめるため）。 -/
def elabSource (src : String) : CommandElabM (Option String) := do
  match Parser.runParserCategory (← getEnv) `command src "<gear>" with
  | .error e => return some e
  | .ok stx =>
    let msgsBefore := (← get).messages
    modify fun st => { st with messages := {} }
    let caught ← try
        elabCommand stx
        pure (none : Option String)
      catch e =>
        pure (some (← e.toMessageData.toString))
    let newMsgs := (← get).messages
    modify fun st => { st with messages := msgsBefore }
    match caught with
    | some e => return some e
    | none =>
      match newMsgs.toList.filter (fun m => m.severity == .error) with
      | [] => return none
      | m :: _ => return some (← m.data.toString)

/-- 前提を順に通してから、義務をひとつずつ確かめる。環境は元に戻す。 -/
def runPlan (pl : VerifyPlan) : CommandElabM (Array GoalResult) :=
  withoutModifyingEnv do
    let mut preludeErr : Option String := none
    for src in pl.prelude do
      if preludeErr.isNone then
        preludeErr ← elabSource src
    let mut out : Array GoalResult := #[]
    for g in pl.goals do
      if g.src.isEmpty then
        out := out.push { goal := g, leanOk := none, err := none }
      else
        match preludeErr with
        | some e =>
          out := out.push
            { goal := g, leanOk := some false, err := some s!"前提の準備に失敗: {e}" }
        | none =>
          let err ← elabSource g.src
          out := out.push { goal := g, leanOk := some err.isNone, err := err }
    return out

/-- 角度転位なら作用圧力角と標準中心距離を添える。 -/
private def centerNote (v : VerifySpec) (p : PairSpec) : String :=
  if v.x1 + v.x2 == 0.0 then ""
  else s!"（標準 {fmt6 p.standardCenterDistance}, α_w = \
{fmt6 (p.workingPressureAngle * 180.0 / GearCad.pi)}°, Δy = {fmt6 p.addendumShorteningFactor}）"

/-- 端末に出したときの桁数。全角（CJK・全角記号）は 2 桁として数える。

`String.length` は符号点の数なので、`Δs の可能域` のような全角混じりの
ラベルだと表の桁がずれる。 -/
private def displayWidth (s : String) : Nat :=
  s.foldl (init := 0) fun w c =>
    let n := c.toNat
    if (0x1100 ≤ n && n ≤ 0x115F) || (0x2E80 ≤ n && n ≤ 0xA4CF)
      || (0xAC00 ≤ n && n ≤ 0xD7A3) || (0xF900 ≤ n && n ≤ 0xFAFF)
      || (0xFE30 ≤ n && n ≤ 0xFE6F) || (0xFF00 ≤ n && n ≤ 0xFF60)
      || (0xFFE0 ≤ n && n ≤ 0xFFE6) then w + 2 else w + 1

private def pad (s : String) (n : Nat) : String :=
  let w := displayWidth s
  if w ≥ n then s ++ " " else s ++ "".pushn ' ' (n - w)

private def padL (s : String) (n : Nat) : String :=
  if s.length ≥ n then s else "".pushn ' ' (n - s.length) ++ s

/-- 長さ [mm] を小数 4 桁で書く。 -/
private def fmtMm (x : Float) : String :=
  let neg := x < 0.0
  let n := (Float.abs x * 10000.0).round.toUInt64.toNat
  let frac := toString (n % 10000)
  let body := s!"{n / 10000}.{"".pushn '0' (4 - frac.length)}{frac}"
  if neg then "-" ++ body else body

/-- `j` の上下界を同時に満たす `Δs` が無いときの診断。

これは個々の項目の未達とは質が違う。どの `Δs` を選んでも成立しないので、
歯厚をいじっても直らず、予算（歯形公差・ピッチ誤差）か `j` の帯のどちらかを
動かすしかない。予算を `gap/2` 減らせば閉じる（`Δs` の可能域の幅は予算の 2 倍で効く）。 -/
private def infeasibleNote (v : VerifySpec) : String :=
  if !v.hasProcess || v.process.backlashMax == 0.0 || v.thinningFeasible then "" else
  let gap := v.thinningRequired - v.thinningAllowed
  let want := v.toothThicknessBudget - gap / 2.0
  let band := v.process.backlashMax - v.process.backlashMin
  s!"  ⚠ Δs をどう選んでも上下の j を両立できない（{fmtMm gap} mm 不足）\n" ++
    s!"     円周方向の予算 {fmtMm v.toothThicknessBudget} mm を {fmtMm want} mm 以下に" ++
    s!"（歯形公差か f_p を下げる）か、j の帯 {fmtMm band} mm を広げる\n"

/-- 設計から決まる「工程への要求」の欄。

`Δs` を決めると円周方向の予算が決まり、`L_profile` と `Δa_min` が
互いにトレードオフになる。指定がなければ要求だけを出す。 -/
private def toleranceText (v : VerifySpec) : String :=
  let lines := v.toleranceLines.foldl (init := "") fun acc t =>
    let m := if !v.hasProcess then "·" else if t.ok then "✔" else "✘"
    let got := if !v.hasProcess then "" else s!"  （指定 {fmtMm t.value}）"
    acc ++ s!"  {pad t.label 12}{t.rel} {padL (fmtMm t.limit) 9} mm  {m}{got}\n"
  let bl :=
    if v.process.backlashTable != 1703 then ""
    else s!"  旧 JIS B 1703（廃止）の表 → j = {fmtMm v.process.backlashMin} 〜 \
{fmtMm v.process.backlashMax} mm（規範ではなく目安）\n"
  let jis :=
    if v.process.jisGrade == 0 then ""
    else s!"  JIS {v.process.jisGrade} 級 → L_profile {fmtMm v.process.lProfile1} / \
{fmtMm v.process.lProfile2}, f_p {fmtMm v.process.fp1} / {fmtMm v.process.fp2}, \
e {fmtMm v.process.eccentricity1} / \
{fmtMm v.process.eccentricity2} mm\n"
  s!"工程への要求（Δs₁ = {fmtMm v.thinning1}, Δs₂ = {fmtMm v.thinning2} から）\n"
    ++ jis ++ bl ++ lines ++ infeasibleNote v

private def mark (r : GoalResult) : String := r.mark

/-- 検査結果を人が読む形にまとめる。 -/
def report (v : VerifySpec) (extra : Array GoalResult) (rs : Array GoalResult) : String :=
  let all := extra ++ rs
  let p := v.pair
  let head :=
s!"m = {fmt6 v.module}, z₁ = {v.z1}, z₂ = {v.z2}, α = {fmt6 v.degrees}°, \
x₁ = {fmt6 v.x1}, x₂ = {fmt6 v.x2}
中心距離 a = {fmt6 p.a} mm{centerNote v p}, かみあい率 ε = {fmt6 p.contactRatio}
" ++ toleranceText v
  let body := all.foldl (init := "") fun acc r =>
    let line := s!"{mark r} {pad r.goal.label 24}{pad r.goal.statement 22}{r.goal.detail}\n"
    let fix := if r.goal.fix.isEmpty then "" else s!"    → {r.goal.fix}\n"
    let err := match r.err with
      | some e => if r.goal.ok then s!"    ⚠ Lean 側で失敗: {e}\n" else ""
      | none => ""
    acc ++ line ++ fix ++ err
  let proved := all.filter (fun r => r.goal.ok && r.leanOk == some true) |>.size
  let numeric := all.filter (fun r => r.goal.ok && r.leanOk.isNone) |>.size
  let stuck := all.filter (fun r => r.goal.ok && r.leanOk == some false) |>.size
  let failed := all.filter (fun r => !r.goal.ok) |>.size
  -- `·`（Lean の裏取りがない項目）は「証明済み」に数えない。境界に近くて
  -- 数値評価が届かなかったときに出るので、一番危ない場面で一番弱い判定になる。
  let verdict :=
    if failed != 0 then s!"未達 {failed} 件"
    else if stuck != 0 then s!"要確認 {stuck} 件（Lean で確かめられず）"
    else if numeric != 0 then s!"未検証 {numeric} 件（Float の判定のみ）"
    else "かみ合う（全項目 Lean で証明済み）"
  head ++ "\n" ++ body ++
    s!"\n{verdict} — Lean で証明 {proved} 件 / Lean 未検証 {numeric} 件 / 未達 {failed} 件" ++
    (if stuck == 0 then "" else s!" / 要確認 {stuck} 件") ++ "\n" ++
    "✔ = GearMesh2D の定理で証明済み, · = Float の判定のみ（Lean 未検証）, \
✘ = 満たしていない, ⚠ = Lean で確かめられず"

/-! ## 色付きの表示（infoview） -/

private def sty (l : List (String × String)) : Json :=
  Json.mkObj (l.map fun (k, v) => (k, Json.str v))

private def colorOf (r : GoalResult) : String :=
  if !r.goal.ok then "var(--vscode-editorError-foreground, #c62828)"
  else match r.leanOk with
    | some true => "var(--vscode-charts-green, #2e7d32)"
    | some false => "var(--vscode-editorWarning-foreground, #b45309)"
    | none => "var(--vscode-descriptionForeground, #6b7280)"

private def cell (content : String) (style : List (String × String)) : Html :=
  .element "td" #[("style", sty (("padding", "1px 10px 1px 0") :: style))] #[.text content]

private def goalRows (r : GoalResult) : Array Html :=
  let c := colorOf r
  let main := Html.element "tr" #[] #[
    cell (mark r) [("color", c), ("fontWeight", "600"), ("padding", "1px 8px 1px 0")],
    cell r.goal.label [("whiteSpace", "nowrap")],
    cell r.goal.statement [("whiteSpace", "nowrap"), ("opacity", "0.85")],
    cell r.goal.detail [("opacity", "0.75")]]
  let fixRow :=
    if r.goal.fix.isEmpty then #[] else #[
      Html.element "tr" #[] #[
        cell "" [],
        .element "td" #[("colSpan", Json.num 3),
            ("style", sty [("padding", "0 0 3px 0"),
              ("color", "var(--vscode-textLink-foreground, #1565c0)")])]
          #[.text s!"→ {r.goal.fix}"]]]
  let errRow :=
    match r.err with
    | some e =>
      if r.goal.ok && r.leanOk == some false then #[
        Html.element "tr" #[] #[
          cell "" [],
          .element "td" #[("colSpan", Json.num 3),
              ("style", sty [("padding", "0 0 3px 0"), ("opacity", "0.8"),
                ("color", "var(--vscode-editorWarning-foreground, #b45309)")])]
            #[.text s!"⚠ Lean 側で失敗: {e}"]]]
      else #[]
    | none => #[]
  #[main] ++ fixRow ++ errRow

/-- 公差の欄（infoview 用）。 -/
private def toleranceHtml (v : VerifySpec) : Html :=
  let rows := v.toleranceLines.map fun t =>
    let c :=
      if !v.hasProcess then "var(--vscode-descriptionForeground, #6b7280)"
      else if t.ok then "var(--vscode-charts-green, #2e7d32)"
      else "var(--vscode-editorError-foreground, #c62828)"
    Html.element "tr" #[] #[
      cell t.label [("whiteSpace", "nowrap"), ("padding", "1px 6px 1px 12px")],
      cell t.rel [("opacity", "0.85")],
      .element "td" #[("style", sty [("padding", "1px 6px 1px 0"), ("textAlign", "right"),
          ("fontVariantNumeric", "tabular-nums")])] #[.text (fmtMm t.limit)],
      cell "mm" [("opacity", "0.7")],
      cell (if !v.hasProcess then "·" else if t.ok then "✔" else "✘")
        [("color", c), ("fontWeight", "600")],
      cell (if !v.hasProcess then t.note else s!"指定 {fmtMm t.value}（{t.note}）")
        [("opacity", "0.7")]]
  .element "div" #[] #[
    .element "div" #[("style", sty [("opacity", "0.8"), ("paddingTop", "4px")])]
      #[.text s!"工程への要求（Δs₁ = {fmtMm v.thinning1}, Δs₂ = {fmtMm v.thinning2} から）\
{if v.process.jisGrade == 0 then "" else s!" — JIS {v.process.jisGrade} 級"}"],
    .element "table" #[("style", sty [("borderCollapse", "collapse")])]
      #[.element "tbody" #[] rows],
    if v.hasProcess && v.process.backlashMax != 0.0 && !v.thinningFeasible then
      .element "div" #[("style", sty [("padding", "2px 12px"),
        ("color", "var(--vscode-editorError-foreground, #c62828)")])]
        #[.text (s!"⚠ Δs をどう選んでも上下の j を両立できない（予算 " ++
          s!"{fmtMm v.toothThicknessBudget} mm を " ++
          s!"{fmtMm (v.toothThicknessBudget - (v.thinningRequired - v.thinningAllowed) / 2.0)}" ++
          " mm 以下に）")]
    else .text ""]

/-- 検査結果を色付きの HTML にする（infoview 用）。 -/
def reportHtml (v : VerifySpec) (extra : Array GoalResult) (rs : Array GoalResult) : Html :=
  let all := extra ++ rs
  let p := v.pair
  let proved := all.filter (fun r => r.goal.ok && r.leanOk == some true) |>.size
  let numeric := all.filter (fun r => r.goal.ok && r.leanOk.isNone) |>.size
  let stuck := all.filter (fun r => r.goal.ok && r.leanOk == some false) |>.size
  let failed := all.filter (fun r => !r.goal.ok) |>.size
  let okAll := failed == 0 && stuck == 0 && numeric == 0
  let verdict :=
    if failed != 0 then s!"未達 {failed} 件"
    else if stuck != 0 then s!"要確認 {stuck} 件（Lean で確かめられず）"
    else if numeric != 0 then s!"未検証 {numeric} 件（Float の判定のみ）"
    else "かみ合う（全項目 Lean で証明済み）"
  let headStyle := sty [("opacity", "0.8"), ("paddingBottom", "2px")]
  let rows := all.foldl (init := #[]) fun acc r => acc ++ goalRows r
  .element "div" #[("style", sty
      [("fontFamily", "var(--vscode-editor-font-family, monospace)"),
       ("fontSize", "0.95em"), ("lineHeight", "1.45")])] #[
    .element "div" #[("style", headStyle)] #[.text
      s!"m = {fmt6 v.module}, z₁ = {v.z1}, z₂ = {v.z2}, α = {fmt6 v.degrees}°, \
x₁ = {fmt6 v.x1}, x₂ = {fmt6 v.x2}"],
    .element "div" #[("style", headStyle)] #[.text
      s!"中心距離 a = {fmt6 p.a} mm{centerNote v p}, \
かみあい率 ε = {fmt6 p.contactRatio}"],
    toleranceHtml v,
    .element "table" #[("style", sty [("borderCollapse", "collapse"), ("margin", "6px 0")])]
      #[.element "tbody" #[] rows],
    .element "div" #[("style", sty
        [("fontWeight", "600"),
         ("color", if okAll then "var(--vscode-charts-green, #2e7d32)"
                   else "var(--vscode-editorError-foreground, #c62828)")])]
      #[.text verdict],
    .element "div" #[("style", sty [("opacity", "0.75")])] #[.text
      s!"Lean で証明 {proved} 件 / Lean 未検証 {numeric} 件 / 未達 {failed} 件\
{if stuck == 0 then "" else s!" / 要確認 {stuck} 件"}"]]

/-- 2 つの歯車がかみ合うかを検証する。 -/
syntax (name := meshCmd) "#mesh " ident ppSpace ident : command

@[command_elab meshCmd]
def elabMeshCmd : CommandElab := fun stx => do
  let a : TSyntax `ident := ⟨stx[1]⟩
  let b : TSyntax `ident := ⟨stx[2]⟩
  let s1 ← getGear a
  let s2 ← getGear b
  let sameM := s1.module == s2.module
  let sameA := s1.pressureAngleDeg == s2.pressureAngleDeg
  let extra : Array GoalResult := if sameM && sameA then #[] else #[
    { goal := { label := "同一モジュール", statement := "m₁ = m₂", src := "", ok := sameM
                detail := s!"m₁ = {fmt6 s1.module}, m₂ = {fmt6 s2.module}"
                fix := if sameM then "" else "両方のモジュールを揃える" }
      leanOk := none, err := none },
    { goal := { label := "同一圧力角", statement := "α₁ = α₂", src := "", ok := sameA
                detail := s!"α₁ = {fmt6 s1.pressureAngleDeg}°, α₂ = {fmt6 s2.pressureAngleDeg}°"
                fix := if sameA then "" else "両方の圧力角を揃える" }
      leanOk := none, err := none }]
  let v : VerifySpec := VerifySpec.ofSpecs s1 s2 (← getProcess)
  let rs ← if sameM && sameA then runPlan (plan v) else pure #[]
  logInfo (← liftCoreM (Lean.MessageData.ofHtml (reportHtml v extra rs) (report v extra rs)))

end GearDsl
