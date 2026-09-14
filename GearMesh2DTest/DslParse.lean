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
