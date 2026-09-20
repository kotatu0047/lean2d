/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearCad

/-!
# DSL テキストパーサの回帰検査

`GearCad.Dsl.parse` は `gearcad serve`（独自エディタ）が使う入口なので、
受け付ける形と診断の出方をビルド時に固定しておく。
-/

namespace GearCad.Dsl

private def src1 : String :=
  "-- コメント\ngear pinion (m = 2, z = 20, α = 20)\ngear ring   (m = 2, z = 40, α = 20)\n\n" ++
  "mesh pinion ring\ndraw pinion ring\ndraw pinion\ninfo pinion\n"

private def doc1 : Doc := parse src1

#guard doc1.diags.isEmpty
#guard doc1.gears.size == 2
#guard doc1.gears[0]!.1 == "pinion"
#guard doc1.gears[0]!.2.teeth == 20
#guard doc1.gears[1]!.2.teeth == 40
#guard doc1.views.size == 4

/-- `#mesh` 綴り・転位・別名（`alpha`）も受け付ける。 -/
private def doc2 : Doc :=
  parse "gear a (m = 1.5, z = 14, α = 14.5, x = -0.25)\ngear b (m=1.5,z=30,alpha=14.5)\n#mesh a b"

#guard doc2.diags.isEmpty
#guard doc2.gears.size == 2
#guard doc2.views.size == 1
#guard (doc2.gears[0]!.2.profileShift + 0.25).abs < 1.0e-9
#guard (doc2.gears[0]!.2.module - 1.5).abs < 1.0e-9
#guard doc2.gears[1]!.2.pressureAngleDeg == 14.5

/-! ## 工程の誤差 -/

private def doc3 : Doc :=
  parse ("gear a (m = 2, z = 20, α = 20, Δs = 0.05)\ngear b (m = 2, z = 40, α = 20, ds = 0.05)\n" ++
    "process (L_radial = 0.1, L_profile = 0.01, Δa = -0.005, F_p = 0.002)\nmesh a b")

#guard doc3.diags.isEmpty
#guard (doc3.gears[0]!.2.toothThinning - 0.05).abs < 1.0e-9
#guard (doc3.gears[1]!.2.toothThinning - 0.05).abs < 1.0e-9
#guard (doc3.process.lRadial - 0.1).abs < 1.0e-9
#guard (doc3.process.lProfile1 - 0.01).abs < 1.0e-9
#guard (doc3.process.lProfile2 - 0.01).abs < 1.0e-9
#guard (doc3.process.deltaAMin + 0.005).abs < 1.0e-9
#guard (doc3.process.fp2 - 0.002).abs < 1.0e-9

-- `process` は `mesh` に渡る（歯厚減少 0.1 mm が予算になる）
private def v3 : VerifySpec :=
  match doc3.views[0]! with
  | .mesh _ _ _ v _ => v
  | _ => {}

#guard v3.hasProcess
#guard v3.radialToleranceOk
#guard v3.backlashOk
#guard v3.centerDistanceOk
-- 公差の欄は L_radial / L_profile / Δa_min / j（下界）の 4 本（j_max 未指定）
#guard v3.toleranceLines.size == 4
#guard v3.toleranceLines.all (·.ok)

-- 歯厚減少がなければ円周方向の予算は 0 なので、公差を入れた瞬間に落ちる
private def v0 : VerifySpec :=
  match (parse ("gear a (m = 2, z = 20, α = 20)\ngear b (m = 2, z = 40, α = 20)\n" ++
    "process (L_profile = 0.01)\nmesh a b")).views[0]! with
  | .mesh _ _ _ v _ => v
  | _ => {}

#guard !v0.backlashOk

-- JIS の精度等級から引ける
private def docJis : Doc :=
  parse ("gear a (m = 2, z = 20, α = 20, Δs = 0.09)\ngear b (m = 2, z = 40, α = 20, Δs = 0.09)\n" ++
    "process (grade = 7, L_radial = 0.1, Δa = -0.005)\nmesh a b")

#guard docJis.diags.isEmpty
#guard docJis.process.jisGrade == 7

private def vJis : VerifySpec :=
  match docJis.views[0]! with
  | .mesh _ _ _ v _ => v
  | _ => {}

-- `ofSpecs` が JIS の式で公差を埋めている。既定は歯厚を測って合わせる工程なので
-- 歯形は形状分 `ffα = 12.2 μm` だけ、ピッチは単一ピッチ誤差 `f_p`
#guard (vJis.process.lProfile1 - 0.0122).abs < 1.0e-8
#guard (vJis.process.fp1 - 0.0116).abs < 1.0e-4
#guard vJis.jisOk
#guard vJis.backlashOk

-- 範囲外の等級は診断になる
#guard (parse "process (grade = 12)").diags.size == 1

-- 工程の項目名が違えば診断になる
#guard (parse "process (L = 0.1)").diags.size == 1
#guard (parse "process (L_profile = -0.1)").diags.size == 1

/-! ## 診断 -/

private def bad : Doc :=
  parse "gear p (m = 2, z = 20\nmesh p q\nblah\ngear p (m = 2, z = 20, α = 20)\ngear r (m = 3, z = 20, α = 20)\ngear s (m = 2, z = 20, α = 20)\nmesh r s"

-- 括弧の閉じ忘れ・未宣言の参照・知らない文・モジュール不一致がそれぞれ出る
#guard bad.diags.size == 4
#guard bad.diags[0]!.line == 0
#guard bad.diags[1]!.line == 1
#guard bad.diags[2]!.line == 2
#guard bad.diags[3]!.line == 6
#guard bad.diags.all (fun d => d.severity == "error")

-- 歯数がないときは診断になる
#guard (parse "gear a (m = 2, α = 20)").diags.size == 1
-- 圧力角が範囲外なら診断になる
#guard (parse "gear a (m = 2, z = 20, α = 95)").diags.size == 1
-- 同じ名前を二度宣言したら診断になる
#guard (parse "gear a (m = 2, z = 20, α = 20)\ngear a (m = 2, z = 20, α = 20)").diags.size == 1

end GearCad.Dsl
