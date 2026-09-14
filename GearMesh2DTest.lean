/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/

import GearMesh2DTest.NoSorry
import GearMesh2DTest.GearCadNumerics
import GearMesh2DTest.DslParse
import GearMesh2DTest.VerifiedStandard
import GearMesh2DTest.VerifiedAngleShift
import GearMesh2DTest.VerifiedProcess

/-!
# GearMesh2D のビルド時検査

`sorry` 不在の検査と、Float 計算モデル・DSL パーサの回帰検査をまとめる。
`lake build` の既定ターゲットに含まれる。
-/
