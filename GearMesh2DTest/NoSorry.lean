/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/

import GearMesh2D
import GearDsl
import GearMesh2DTest.VerifiedStandard
import GearMesh2DTest.VerifiedAngleShift
import GearMesh2DTest.VerifiedProcess
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# `sorry` 不在の検査

このリポジトリが宣言したすべての定理について、証明が `sorryAx` に依存しない
ことをビルド時に検査する。依存する宣言があればビルドが失敗する。

## 名前空間ではなくモジュールで絞る理由

以前は「`GearMesh2D` 名前空間の宣言」だけを見ていた。しかし `gearcad` が
生成する検証ファイル（`Verified*.lean`）は `GearCadVerified*` 名前空間にあり、
**検査の外に落ちていた**。生成物こそ「この設計は検証済み」と主張している当の
ものなので、そこが外れているのは穴だった。

`sorry` は警告であってエラーではないので、生成物に混入してもビルドは通って
しまう（警告 1 行が出るだけ）。実際に試すと素通りした。

そこで名前空間ではなく**宣言がどのファイルに由来するか**で絞る。こうすると
生成器が名前空間を変えても、新しいモジュールが増えても、自動的に検査対象に
入る。Mathlib 由来の宣言は根で弾かれる。
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- このリポジトリのライブラリの根
  let roots : Array Name := #[`GearMesh2D, `GearMesh2DTest, `GearCad, `GearDsl]
  let names := env.header.moduleNames
  let isOurs (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx =>
      match names[idx.toNat]? with
      | some m => roots.any (fun r => r.isPrefixOf m)
      | none => false
    | none => false
  let mut bad : Array Name := #[]
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if !n.isInternal && isOurs n then
      checked := checked + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      if axs.contains ``sorryAx then
        bad := bad.push n
  unless bad.isEmpty do
    throwError "sorry に依存する宣言があります: {bad}"
  if checked < 1000 then
    throwError "検査した宣言が {checked} 件しかありません。\
インポートが外れて検査が素通りしている可能性があります"
  logInfo s!"sorry に依存する宣言はありません（{checked} 件を検査）。"
