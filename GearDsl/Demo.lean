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

/-! ## 転位で切下げを避ける

前節の助言どおり `x₁ = +0.3` にし、対になる歯車を `x₂ = -0.3`（和 0）にすると、
切下げ限界 `2(1 - x)/sin²α` が `z = 14` を下回るので切下げない。
転位量の和が 0 なら中心距離・臨界公差・伝達比は標準のままなので、
`Theorems/ProfileShiftMesh.lean` の定理がそのまま使える。 -/

gear small_shift (m = 2, z = 14, α = 20, x = 0.3)
gear ring_shift  (m = 2, z = 40, α = 20, x = -0.3)

#mesh small_shift ring_shift

-- 歯数も足りている転位ペアなら、かみ合い・臨界公差・伝達比まで証明できる
gear pinion_shift (m = 2, z = 20, α = 20, x = 0.3)

#mesh pinion_shift ring_shift

/-! ## 角度転位（転位量の和が 0 でない）

`x₁ + x₂ > 0` だと中心距離が広がる。作用圧力角 `α_w` は involute 関数の逆解
なので閉じた式では書けないが、`inv` の単調性と中間値の定理で存在を示せる
（`Geometry/InvoluteFunction.lean` の `exists_workingPressureAngle`）。
`#mesh` は探索上限 `β` を自分で選んで、その存在まで Lean で確かめる。 -/

gear sun    (m = 2, z = 20, α = 20, x = 0.3)
gear planet (m = 2, z = 40, α = 20, x = 0.3)

#mesh sun planet

/-! ## 歯先が尖ってしまう例

圧力角を上げると歯先が細くなる。`z = 17`, `α = 40°` では歯先が尖ってしまい、
`#mesh` は `✘` にするだけでなく **「尖る」ことを Lean で証明** する
（`φ(t_max) ≥ (t_max+1)/2 − π/4` という `arctan` の接線評価による）。 -/

gear sharp (m = 2, z = 17, α = 40)
gear mate  (m = 2, z = 40, α = 40)

#mesh sharp mate

/-! ## 工程の誤差を入れる

ここまでの `#mesh` は「誤差なしで作れたら噛み合う」と言っているだけで、
**暗黙に公差 0 を主張している**。実際に作るときに効くのは

* `L_radial` — 歯先円・歯底円の半径のずれ（`L_max = m/4` に収まればよい）
* `L_profile` — 歯形曲線のずれ（`π(L₁+L₂)` だけ歯厚を食う）
* `Δa` — 中心距離のずれ（負なら噛み込む向き）
* `F_p` — 累積ピッチ誤差（JIS の精度等級から与える仮定）

の 4 つで、これらを吸収するために設計側で歯厚を `Δs` だけ薄く切る。
`process` はこの工程側の値をまとめて宣言する（ファイルにひとつ、後勝ち）。

`Δs` を入れないと円周方向の予算は 0 なので、`L_profile` を少しでも入れた
瞬間に `✘` になる。これは表示のバグではなく、噛み込むという主張である。 -/

gear drive (m = 2, z = 20, α = 20, Δs = 0.05)
gear idler (m = 2, z = 40, α = 20, Δs = 0.05)

process (L_radial = 0.1, L_profile = 0.01, Δa = -0.005, F_p = 0.002)

-- 「工程への要求」の欄に L_radial / L_profile / Δa_min の限界が出る
#mesh drive idler

/-! ## JIS の精度等級から引く

`L_profile` は歯面の法線方向の公差で、JIS B 1702-1:2016（ISO 1328-1:2013 MOD）の
歯形誤差がそのまま使える。規格 5.4.4 が許容値の方向を「基礎円の接線方向」と
定めていて、これは `Tolerance/Transversality.lean` が使う「involute の法線は
基円の接線」という事実そのものなので、換算係数は 1。

`process (grade = 7)` と書けば歯形公差 `L_profile` と累積ピッチ誤差 `F_p` を
規格の式から引く。歯厚減少 `Δs`・中心距離 `Δa`・半径方向の公差 `L_radial` は
規格の範囲外（5.2 が「歯厚はこの規格の規定範囲外」と明記）なので手で与える。

7 級・`m = 2` では `L_profile ≈ 0.022` mm, `F_p ≈ 0.034` mm。これを飲み込むには
歯厚減少が片側 `0.09` mm 要る（`0.05` では `✘` になる）。 -/

gear jis_a (m = 2, z = 20, α = 20, Δs = 0.09)
gear jis_b (m = 2, z = 40, α = 20, Δs = 0.09)

process (grade = 7, L_radial = 0.1, Δa = -0.005)

#mesh jis_a jis_b

/-! ## バックラッシュの範囲も規格から引く

バックラッシュの規格 JIS B 1703 は **1999 年に廃止** され、現行の代替はない
（ISO も規格ではなく技術報告 ISO/TR 10064-2 の推奨事項に格下げした）。精度が
**単体歯車の性質**（1 枚測れば決まる）なのに対し、バックラッシュは**対と組立の
性質**（中心距離・ハウジング公差・軸受のガタ・潤滑・熱・用途）で、歯車 1 枚の
表では表現しきれなくなったため。

`process (backlash = 1703)` は廃止された表から `j_min` / `j_max` を引く。
**規範ではなく目安**で、`m = 2`, `z = 20/40` なら `j = 0.110 〜 0.410` mm。
噛み込まないこと（下界）とガタが出すぎないこと（上界）の両方を課す。

既定の保守側の読み（累積ピッチ誤差 `F_p` を歯厚予算に使う）だと、6 級でも
歯厚減少が片側 `0.12` mm 要る。`0.07` では下界が `✘` になる。 -/

gear bl_a (m = 2, z = 20, α = 20, Δs = 0.12)
gear bl_b (m = 2, z = 40, α = 20, Δs = 0.12)

process (grade = 6, L_radial = 0.1, Δa = -0.005, Δa_max = 0.02, backlash = 1703)

#mesh bl_a bl_b
