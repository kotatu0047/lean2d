/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearDsl

/-!
# 歯車 DSL のデモ

このファイルを VS Code で開くと、`#mesh` の行にカーソルを置いたとき infoview に
かみ合いの検証結果が、`#draw` の行で歯形が表示される。パラメータを書き換えれば
その場で検証し直される（OpenSCAD のプレビューに相当する部分を Lean が担う）。
-/

gear pinion (m = 2, z = 20, α = 20)
gear ring   (m = 2, z = 40, α = 20)

#gearinfo pinion

-- かみ合いの検証: ✔ は GearMesh2D の定理で証明済み
#mesh pinion ring

-- 歯形（infoview に SVG が出る）
#draw pinion ring

/-! ## 切下げが起きる例

`z = 14` は 20° の切下げ限界 17.10 を下回るので、`#mesh` は未達として報告し、
「`z₁ ≥ 18` にするか、転位 `x₁ ≥ 0.181`」まで出す。 -/

gear small (m = 2, z = 14, α = 20)

#mesh small ring
