/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/

import GearMesh2D
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# `sorry` 不在の検査

`GearMesh2D` 名前空間のすべての宣言について、証明が `sorryAx` に依存しないことを
ビルド時に検査する。依存する宣言があればビルドが失敗する。

README が掲げる「すべての定理が `sorry` なし」という性質を、目視ではなく
CI で保証するための仕掛け。
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`GearMesh2D).isPrefixOf n && !n.isInternal then
      let axs ← liftCoreM <| Lean.collectAxioms n
      if axs.contains ``sorryAx then
        bad := bad.push n
  unless bad.isEmpty do
    throwError "sorry に依存する宣言があります: {bad}"
  logInfo "GearMesh2D: sorry に依存する宣言はありません。"
