import GearCad
import Lean

/-!
# gearcad — 簡易 2D 歯車 CAD

パラメータから歯形を作図（SVG / DXF）し、諸元を診断し、
`GearMesh2D` の定理で検証する Lean ファイルを生成する。
-/

open GearCad

/-- `--key value` の並びを読む。 -/
def parseOpts : List String → List (String × String)
  | [] => []
  | k :: v :: rest =>
    if k.startsWith "--" then ((k.drop 2).toString, v) :: parseOpts rest else parseOpts (v :: rest)
  | [_] => []

def getStr (opts : List (String × String)) (key : String) (dflt : String) : String :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => kv.2
  | none => dflt

def getFloat (opts : List (String × String)) (key : String) (dflt : Float) : Float :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => (parseFloat? kv.2).getD dflt
  | none => dflt

def getNat (opts : List (String × String)) (key : String) (dflt : Nat) : Nat :=
  match opts.find? (fun kv => kv.1 == key) with
  | some kv => kv.2.toNat!.max 1
  | none => dflt

def usage : String :=
"gearcad — 簡易 2D 歯車 CAD（GearMesh2D の Float 版モデル）

  gearcad profile --m 2 --z 20 --alpha 20 [--x 0] [--root trochoid|radial]
                  [--format svg|dxf] [--out FILE]
  gearcad pair    --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--theta 0]
                  [--a CENTER] [--root trochoid|radial] [--format svg|dxf] [--out FILE]
  gearcad check   --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--a CENTER]
                  [--ds 0.05] [--Lr 0.1] [--Lp 0.02] [--da -0.05] [--Fp 0.01] [--grade 7]
                  [--format json]   -- UI 向けの JSON（諸元・証明義務・修正案・公差）
  gearcad verify  --m 2 --z1 20 --z2 40 --alpha 20 [--x1 0] [--x2 0] [--out FILE.lean]
                  [--ds 0.05]              -- 設計上の歯厚減少 Δs [mm]
                  [--Lr 0.1] [--Lp 0.02]   -- 半径方向 / 歯形の公差 [mm]
                  [--da -0.05] [--Fp 0.01] -- 中心距離の最悪側 / 累積ピッチ誤差 [mm]
                  [--grade 7]              -- JIS B 1702-1 の精度等級（L_profile と F_p を引く）
                  [--daMax 0.05]           -- 中心距離の最良側 Δa_max（ガタの上限に効く）
                  [--jmin 0.11] [--jmax 0.41] -- 要求するバックラッシュの範囲 [mm]
                  [--backlash 1703]        -- 旧 JIS B 1703 の表から j_min / j_max を引く
  gearcad serve   [--root trochoid|radial]
                  -- 独自 UI 用の常駐サーバ（標準入出力で 1 行 1 JSON）

  profile/pair : 歯形を SVG または DXF で出力（--out なしなら標準出力）
  check        : 諸元・かみあい率・切下げ・歯先の尖りなどを数値で診断
  verify       : そのパラメータが本当にかみ合うかを GearMesh2D の定理で
                 検証する Lean ファイルを生成する（コンパイルが通れば証明）
  serve        : DSL のソースを受け取り、診断・図・Lean の検証結果を JSON で返す
                 {\"id\":1,\"cmd\":\"check\",\"source\":\"gear a (m=2,z=20,α=20)\"}"

def mkSpec (opts : List (String × String)) (zKey xKey : String) (zDflt : Nat)
    (dsKey : String := "ds") : GearSpec :=
  { module := getFloat opts "m" 2.0
    teeth := getNat opts zKey zDflt
    pressureAngleDeg := getFloat opts "alpha" 20.0
    profileShift := getFloat opts xKey 0.0
    toothThinning := getFloat opts dsKey (getFloat opts "ds" 0.0) }

/-- 工程の誤差をコマンドラインから読む（省略すればすべて 0）。 -/
def procOf (opts : List (String × String)) : ProcessSpec :=
  { lRadial := getFloat opts "Lr" 0.0
    lProfile1 := getFloat opts "Lp1" (getFloat opts "Lp" 0.0)
    lProfile2 := getFloat opts "Lp2" (getFloat opts "Lp" 0.0)
    deltaAMin := getFloat opts "da" 0.0
    fp1 := getFloat opts "fp1" (getFloat opts "fp" (getFloat opts "Fp" 0.0))
    fp2 := getFloat opts "fp2" (getFloat opts "fp" (getFloat opts "Fp" 0.0))
    deltaAMax := getFloat opts "daMax" 0.0
    backlashMin := getFloat opts "jmin" 0.0
    backlashMax := getFloat opts "jmax" 0.0
    jisGrade := getNat opts "grade" 0
    backlashTable := getNat opts "backlash" 0 }

def rootStyle (opts : List (String × String)) : RootStyle :=
  if getStr opts "root" "trochoid" == "radial" then .radial else .trochoid

def emit (opts : List (String × String)) (content : String) : IO Unit := do
  match opts.find? (fun kv => kv.1 == "out") with
  | some kv => IO.FS.writeFile kv.2 content; IO.println s!"wrote {kv.2}"
  | none => IO.println content

/-! ## 常駐サーバ（独自 UI 用）

`gearcad serve` は標準入出力で 1 行 1 JSON をやり取りする。UI（エディタ側）は
このプロセスを起動しっぱなしにして、テキストが変わるたびに `check` を投げる。

要求: `{"id": 1, "cmd": "check", "source": "gear a (…)\nmesh a b"}`
応答: `{"id": 1, "ok": true, "gears": […], "views": […], "diagnostics": […]}`

`cmd` は `check` / `ping` / `shutdown`。`views` の `mesh` には Lean で実際に
確かめた結果（`✔` / `·` / `✘` / `⚠`）が入る。`GearMesh2D` の読み込みは起動時の
1 回だけなので、2 回目以降の `check` は常駐したまま返る。 -/

open Lean Elab Command in
/-- 1 コマンド分のソースをその場でエラボレートし、エラーがあれば文字列で返す。

`GearDsl.elabSource` と同じ処理。こちらは `GearMesh2D` を実行時に読み込むため、
`GearDsl` には依存させない（`gearcad` の起動を軽く保つ）。 -/
private def elabSource (src : String) : CommandElabM (Option String) := do
  match Parser.runParserCategory (← getEnv) `command src "<gearcad>" with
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

open Lean Elab Command in
/-- 前提を順に通してから、義務をひとつずつ確かめる。 -/
private def runPlanM (pl : VerifyPlan) : CommandElabM (Array GoalResult) :=
  withoutModifyingEnv do
    let mut preludeErr : Option String := none
    for src in pl.prelude do
      if preludeErr.isNone then
        preludeErr ← elabSource src
    let mut out : Array GoalResult := #[]
    for g in pl.goals do
      if g.src.isEmpty then
        out := out.push { goal := g }
      else
        match preludeErr with
        | some e =>
          out := out.push { goal := g, leanOk := some false, err := some s!"前提の準備に失敗: {e}" }
        | none =>
          let err ← elabSource g.src
          out := out.push { goal := g, leanOk := some err.isNone, err := err }
    return out

open Lean Elab Command in
/-- 読み込み済みの環境で検証プランを走らせる。 -/
def runPlanIO (env : Environment) (pl : VerifyPlan) : IO (Array GoalResult) := do
  let ctx : Command.Context :=
    { fileName := "<gearcad>", fileMap := FileMap.ofString "", snap? := none, cancelTk? := none }
  let st := Command.mkState env {} {}
  match ← EIO.toIO' (((runPlanM pl) ctx).run' st) with
  | .error e => throw <| IO.userError s!"Lean での検証に失敗: {← e.toMessageData.toString}"
  | .ok rs => return rs

/-- 同じパラメータを何度も検証しないための覚え書き（エディタは打鍵ごとに投げてくる）。 -/
abbrev PlanCache := IO.Ref (Array (VerifySpec × Array GoalResult))

/-- キャッシュを見てから検証する。 -/
def cachedPlan (cache : PlanCache) (env : Lean.Environment) (v : VerifySpec) :
    IO (Array GoalResult) := do
  match (← cache.get).find? (fun kv => kv.1 == v) with
  | some (_, rs) => return rs
  | none =>
    let rs ← runPlanIO env (plan v)
    cache.modify fun a => (if a.size ≥ 64 then a.eraseIdx! 0 else a).push (v, rs)
    return rs

open Lean in
/-- DSL のソース 1 本を検証して JSON にする。 -/
def checkSource (cache : PlanCache) (env : Environment) (style : RootStyle) (src : String) :
    IO Json := do
  let doc := Dsl.parse src
  let mut views : Array Json := #[]
  for w in doc.views do
    match w with
    | .mesh ln a b v p =>
      let rs ← cachedPlan cache env v
      views := views.push (Dsl.meshViewJson style ln a b v p rs)
    | w => views := views.push (Dsl.viewJson style w)
  let gears := doc.gears.map fun (n, g) => json% { name: $(n), metrics: $(gearJson g) }
  return json%
    { ok: $(doc.diags.isEmpty), diagnostics: $(toJson doc.diags),
      gears: $(Json.arr gears), views: $(Json.arr views) }

open Lean in
/-- 要求 1 件を処理する。戻り値の `Bool` は「続けるか」。 -/
def handleRequest (cache : PlanCache) (env : Environment) (style : RootStyle) (j : Json) :
    IO (Json × Bool) := do
  let id := (j.getObjVal? "id").toOption.getD Json.null
  let cmd := (j.getObjValAs? String "cmd").toOption.getD "check"
  match cmd with
  | "ping" => return (json% { id: $(id), ok: true, pong: true }, true)
  | "shutdown" => return (json% { id: $(id), ok: true, shutdown: true }, false)
  | "check" =>
    let src := (j.getObjValAs? String "source").toOption.getD ""
    let body ← checkSource cache env style src
    return (body.mergeObj (json% { id: $(id) }), true)
  | c => return (json% { id: $(id), ok: false, error: $(s!"知らない cmd `{c}`") }, true)

open Lean in
partial def serveLoop (cache : PlanCache) (env : Environment) (style : RootStyle)
    (inp out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return ()
  let t := line.trimAscii.toString
  if t.isEmpty then serveLoop cache env style inp out
  else
    let (resp, go) ←
      match Json.parse t with
      | .error e => pure (json% { ok: false, error: $(s!"JSON を読めません: {e}") }, true)
      | .ok j =>
        try handleRequest cache env style j
        catch e => pure (json% { ok: false, error: $(toString e) }, true)
    out.putStrLn resp.compress
    out.flush
    if go then serveLoop cache env style inp out

open Lean in
/-- `GearMesh2D` を 1 回だけ読み込んで常駐する。 -/
unsafe def serve (style : RootStyle) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← try
      importModules #[{ module := `GearMesh2D }] {} (trustLevel := 1024) (loadExts := true)
    catch e =>
      let out ← IO.getStdout
      out.putStrLn (json%
        { ok: false, ready: false,
          error: $(s!"GearMesh2D の olean を読めません（`lake env gearcad serve` \
または LEAN_PATH を設定して起動してください）: {toString e}") }).compress
      out.flush
      throw e
  let out ← IO.getStdout
  out.putStrLn (json% { ok: true, ready: true, protocol: 1 }).compress
  out.flush
  let cache ← IO.mkRef #[]
  serveLoop cache env style (← IO.getStdin) out
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println usage; return 1
  | cmd :: rest =>
    let opts := parseOpts rest
    let fmtKind := getStr opts "format" "svg"
    match cmd with
    | "profile" =>
      let g := mkSpec opts "z" "x" 20
      let style := rootStyle opts
      emit opts (if fmtKind == "dxf" then dxfGear g style else svgGear g style)
      return 0
    | "pair" =>
      let g1 := mkSpec opts "z1" "x1" 20
      let g2 := mkSpec opts "z2" "x2" 40
      let a := opts.find? (fun kv => kv.1 == "a") |>.bind (fun kv => parseFloat? kv.2)
      let p0 : PairSpec :=
        { gear1 := g1, gear2 := g2, centerDistance := a, theta := getFloat opts "theta" 0.0 }
      let p := p0.shortened
      let style := rootStyle opts
      emit opts (if fmtKind == "dxf" then dxfPair p style else svgPair p style)
      return 0
    | "check" =>
      let g1 := mkSpec opts "z1" "x1" 20 "ds1"
      let g2 := mkSpec opts "z2" "x2" 40 "ds2"
      let a := opts.find? (fun kv => kv.1 == "a") |>.bind (fun kv => parseFloat? kv.2)
      let p : PairSpec := PairSpec.shortened { gear1 := g1, gear2 := g2, centerDistance := a }
      if (opts.find? (fun kv => kv.1 == "json")).isSome || fmtKind == "json" then
        emit opts (reportJson (VerifySpec.ofSpecs g1 g2 (procOf opts))).pretty
      else
        IO.println (pairReport p)
      return 0
    | "serve" => serve (rootStyle opts)
    | "verify" =>
      let v : VerifySpec :=
        { module := getFloat opts "m" 2.0
          z1 := getNat opts "z1" 20
          z2 := getNat opts "z2" 40
          degrees := getFloat opts "alpha" 20.0
          x1 := getFloat opts "x1" 0.0
          x2 := getFloat opts "x2" 0.0
          thinning1 := getFloat opts "ds1" (getFloat opts "ds" 0.0)
          thinning2 := getFloat opts "ds2" (getFloat opts "ds" 0.0)
          process := procOf opts }
      let v := v.withJis.withBacklashTable
      emit opts (verifyFile v)
      return 0
    | _ => IO.println usage; return 1
