# GearMesh2D

involute 歯車の噛み合いを Lean 4 で形式化するライブラリ。

出発点は「工作機械の加工公差が許容値 `L` 以内なら 2D 歯車ペアが正しく噛み合う」
ことの証明で、そこから外歯車ペア・転位歯車・ラックとピニオン・内歯車・遊星歯車・
はすば歯車（3D 押し出し）まで、また歯形の由来（ラック創成）から切下げ・歯元干渉・
バックラッシュまでを扱う。

## ステータス

**プロトタイプ（Phase 0〜3）と拡張 5 項目に加え、当初の残課題・ラック創成・
歯車種別の拡張・3D 化の第一歩まで完了。** `lake build` が通り、すべての定理が
`sorry` / 独自公理なし（`propext` / `Classical.choice` / `Quot.sound` のみに依存）。

| 区分 | 内容 |
|---|---|
| Phase 0 | 距離・パラメータ曲線 |
| Phase 1 | involute、`GearProfile`、`nominal_noRadialInterference` |
| Phase 2 | `within_tolerance`、`tolerance_implies_mesh` |
| Phase 3 | 接触・伝達比 |
| 閉曲線歯廓 | 1 歯分閉曲線・全歯外郭・閉性・C⁰ 連続 |
| 拡張 1 | **干渉判定の強化** — 半径の不等式から点集合の分離へ |
| 拡張 2 | **公差モデルの拡張** — Hausdorff 距離 |
| 拡張 3 | **剛体運動の統合** — 角速度比を微分から導出 |
| 拡張 4 | **歯切り量** — 転位歯車（転位量の和が 0） |
| 拡張 5 | **任意歯数の一般定理** — 具体例からパラメータ化へ |
| 残課題の解消 | 接触区間の端点＝歯先円と作用線の交点、実測歯厚の公差定理、歯先が尖らない条件 |
| ラック創成 | **創成定理（削られる歯面は involute）**、切下げ限界 `z ≥ 2(1−x)/sin²α`、**切下げが実際に歯面を削ることの証明**、トロコイド歯元曲線、トロコイド干渉 |
| 歯元トロコイド | **歯元を実際のトロコイドにした閉曲線歯廓**（フォーム点で involute と接続） |
| ラックとピニオン | ラック相手の頂隙・かみあい長さ・かみあい率 |
| 内歯車 | 中心距離が半径の差、頂隙 `0.25 m`、領域レベルの非干渉 |
| 遊星歯車 | 同心条件 `z_r = z_s + 2 z_p`、隣接条件、等配条件、Willis の式 |
| 3D 化（第一歩） | 押し出し立体、平歯車の 3D 非干渉＝2D 非干渉、**はすば歯車の非干渉と重なりかみあい率** |
| 3D 歯面 | **歯面を 2 変数の曲面として定義し、接ベクトル・法線を微分から導出。3D の共役作用** |

設計仕様・ロードマップの詳細は [gear_mesh_2d_prototype.md](gear_mesh_2d_prototype.md) を参照。

## プロジェクト構成

```
GearMesh2D/
├── Basic/          -- ℝ² 距離、パラメータ曲線、弧長
├── Geometry/       -- involute、歯車プロファイル、円弧、閉曲線歯廓、歯廓の半径範囲、
│                      歯先の尖り、ラック創成・切下げ、歯元トロコイド、
│                      involute 関数、三角関数の多項式評価、SE(2)
├── Tolerance/      -- within_tolerance（半径方向/歯形の 2 チャンネル）、Hausdorff 公差、
│                      実測歯厚、横断性（1/cos α）、ピッチ円交点の偏差、
│                      現物の歯形（設計と製造物の分離）、バックラッシュ、
│                      バックラッシュ保証、中心距離の厳密形、クリアランス
├── Meshing/        -- 中心距離、非干渉、領域分離、接触、接触区間、歯元干渉、
│                      ラック・内歯車・遊星歯車、伝達比、運動学
├── Extrusion/      -- 3D 押し出し、平歯車の立体、はすば歯車、重なりかみあい率、
│                      押し出し曲面の Hausdorff 公差、3D 歯面（法線・共役作用）
└── Theorems/       -- ノミナル/公差/伝達/閉曲線/一般化/転位/角度転位/領域の各定理、
                       数値評価から定理へつなぐ橋（NumericBridge）

GearMesh2DTest/     -- sorry 不在の検査、Float モデルと DSL パーサの回帰検査、
                       gearcad verify の出力そのもの（生成経路の回帰検査）
```

## 歯車 DSL（`GearDsl`）— Lean のファイルの上で設計する

OpenSCAD の「パラメータを書く → 形とプレビューが出る」流れを、Lean のファイル
そのもので行う。VS Code の Lean 拡張をそのまま使うので、編集するたびに infoview が
更新され、**証明状態と図が同じ画面に並ぶ**。

```lean
import GearDsl

gear pinion (m = 2, z = 20, α = 20)
gear ring   (m = 2, z = 40, α = 20)

#mesh pinion ring   -- かみ合いの検証（infoview に結果）
#draw pinion ring   -- 歯形の図（infoview に SVG）
#gearinfo pinion    -- 諸元
```

`#mesh` は、証明義務をひとつずつ **その場で `GearMesh2D` の定理にかけて** 結果を出す:

```
m = 2.000000, z₁ = 20, z₂ = 40, α = 20.000000°, x₁ = 0.000000, x₂ = 0.000000
中心距離 a₀ = 60.000000 mm, かみあい率 ε = 1.635186
工程への要求（Δs₁ = 0.0000, Δs₂ = 0.0000 から）
  L_radial  ≤    0.5000 mm  ·
  L_profile ≤    0.0000 mm  ·
  Δa_min    ≥    0.0000 mm  ·
  j（下界）     ≥    0.0000 mm  ·

✔ 同一モジュール                 m₁ = m₂                m = 2.000000 mm
✔ 切下げ限界の歯数（歯車 ₁）          17 ≤ z₁                z₁ = 20
✔ かみ合い                    NoRadialInterference g₁ g₂ a₀        頂隙 0.500000 / 0.500000 mm
✔ 臨界公差                    L_max = m/4            L_max = 0.500000 mm
✔ 伝達比                     correctTransmission …   2.000000 : 1
✔ 閉曲線歯廓（歯車 ₁）             ClosedToothHypotheses g₁
✔ 切下げなし（歯車 ₁）             2(1 - x₁) ≤ z₁ sin²α    z₁ = 20 ≥ 限界 17.097264
✔ 歯先が尖らない（歯車 ₁）           0 < ψ_a₁               歯先歯厚 1.389760 mm（φ(t_max) ≤ 0.063258 < 0.093320 ≤ ψ）
✔ かみあい率                   1 ≤ ε                  ε = 1.635186（p_b ≤ 5.905291 ≤ L_a）

かみ合う（全項目 Lean で証明済み） — Lean で証明 15 件 / Lean 未検証 0 件 / 未達 0 件
```

標準歯（`x = 0`, `z ≥ 17`）のペアも、転位量の和が 0 のペアも、表示される義務は
**すべて Lean で証明済み**になる。数値の上下界（`π`, `sin α`, `cos α`, `tan α`,
`t_max`, `√(r_a²−r_b²)`）は Float 側が外側に丸めて提案し、
`Theorems/NumericBridge.lean` の橋渡し補題がそれを実数の結論に変換する。
丸めが甘ければ Lean 側が失敗する（`⚠`）だけで、嘘の `✔` は出ない。

| 記号 | 意味 |
|---|---|
| `✔` | `GearMesh2D` の定理でその場で証明済み（エラボレートして確認） |
| `·` | **Float の判定のみ**（Lean で確かめていない）。総合判定は通らない |
| `✘` | 満たしていない。**何をすれば満たせるか**を併記 |
| `⚠` | 数値上は満たすが Lean では確かめられなかった |

満たしていないときは、足りないものを具体的に出す:

```
✘ 切下げ限界の歯数（歯車 ₁）          17 ≤ z₁                z₁ = 14
    → z₁ を 17 以上にする（標準設計の前提）
✘ 切下げなし（歯車 ₁）             2(1 - x₁) ≤ z₁ sin²α    z₁ = 14 < 限界 17.097264（切下げが起きることを証明）
    → z₁ ≥ 18 にするか、転位 x₁ ≥ 0.181156
```

助言どおり転位を入れれば、その場で `✔` に変わる:

```lean
gear small_shift (m = 2, z = 14, α = 20, x = 0.3)
gear ring_shift  (m = 2, z = 40, α = 20, x = -0.3)

#mesh small_shift ring_shift
--  ✔ 切下げなし（歯車 ₁）           2(1 - x₁) ≤ z₁ sin²α   z₁ = 14 ≥ 限界 11.968085
```

転位量の和が 0 のペア（高さ転位）なら、かみ合い・臨界公差 `L_max = m/4`・伝達比・
閉曲線歯廓・歯先の尖り・かみあい率まで、**全項目が Lean で証明される**。

和が正のペア（角度転位）では、`inv α_w = inv α + 2(x₁+x₂)tanα/(z₁+z₂)` の解 `α_w`
が閉じた式では書けないので、`gearcad` が探索上限 `β`（整数度）を自分で選び、
`inv` の単調性と中間値の定理（`exists_workingPressureAngle`）で **`α_w` の存在ごと
Lean に証明させる**。そのうえで作用中心距離 `a₀ ≤ a_w`、頂隙 `0.25 m`、
作用中心距離でのかみ合いを証明する。

```
✔ 作用圧力角の存在    ∃ α_w ∈ [0, β], inv α_w = inv α + 2Σx tanα/Σz
                                          α_w = 22.721087°（探索上限 β = 26°）
✔ 作用中心距離       a₀ ≤ a_w             a₀ = 60.000000 → a_w = 61.125110 mm
✔ 頂隙（角度転位）     頂隙 = 0.25 m        Δy = 0.037445（歯末のたけ減少）
✔ かみ合い（角度転位）   NoRadialInterference g₁ g₂ a_w     頂隙 0.500000 / 0.500000 mm
```

`α_w` を挟む 2 つの角度 `γ ≤ α_w ≤ β` を 0.05° 刻みで自動的に選ぶので、
`cos α_w` → 作用中心距離 `a_w` → 歯末のたけ減少 `Δy` → 歯先円半径まで数値で
挟める。そこまで来れば `Δy` を施した実形状 `G₁` / `G₂` を Lean の項として作れるので、
閉曲線歯廓・切下げ・歯先の尖り・かみあい率も標準歯とまったく同じ形で証明できる
（`x₁ = x₂ = 0.3` の 20×40 で **16 件すべて `✔`**）。

転位量の和が負のときは `a_w < a₀` となり中間値の定理による構成が使えないので、
その旨を助言する。

### 工程の誤差（`process`）

`gear` が書くのは**設計**（`m`, `z`, `α`, `x`, 歯厚減少 `Δs`）で、作り方の誤差は
別の文で書く。同じ設計でも CNC で削るか FDM で刷るかで値が変わるので、
`GearSpec` にも `GearProfile` にも入れず `ProcessSpec` として分けてある。

```lean
gear drive (m = 2, z = 20, α = 20, Δs = 0.05)
gear idler (m = 2, z = 40, α = 20, Δs = 0.05)

process (L_radial = 0.1, L_profile = 0.01, Δa = -0.005, Δa_max = 0.02,
         f_p = 0.002, j_max = 0.3)

#mesh drive idler
```

```
工程への要求（Δs₁ = 0.0500, Δs₂ = 0.0500 から）
  L_radial  ≤    0.5000 mm  ✔  （指定 0.1000）
  L_profile ≤    0.0429 mm  ✔  （指定 0.0200）
  Δa_min    ≥   -0.0734 mm  ✔  （指定 -0.0050）
  j（下界）     ≥    0.0000 mm  ✔  （指定 0.0487）
  j（上界）     ≤    0.3000 mm  ✔  （指定 0.1620）

✔ 半径方向の公差      L_radial ≤ L_max                       L_radial = 0.100 ≤ 0.500 mm（= m/4）
✔ 横断性           L_profile / cos α ≤ L_cross            法線方向 0.010 mm → 周方向 0.010642 mm
✔ 周方向のずれが半径以下  L_cross ≤ r_p                          弧長の係数が 2π/3 に締まる
✔ バックラッシュの下界   j_min ≤ (a/a₀)(Δs − 予算) + 2a(inv α_w − inv α)   j ≥ 0.048746
✔ バックラッシュの上界   (a/a₀)(Δs + 予算) + 2a(inv α_w − inv α) ≤ j_max   j ≤ 0.161983
```

`process` に書けるのは `L_radial` / `L_profile`（`L_profile1`・`L_profile2` で左右別）/
`Δa`（= `Δa_min`）/ `Δa_max` / `f_p` / `e`（または `F_r`）/ `j_min` / `j_max` / `grade` /
`backlash` / `thickness_controlled`。

公差には性質の違う 2 本のチャンネルがあり、**桁がひとつ以上違う**:

| チャンネル | 効き方 | 上限 | `m = 2` での値 |
|---|---|---|---|
| `L_radial` | 歯先・歯底の半径 → 歯頂干渉 | `L_max = m/4` | 0.5 mm |
| `L_profile` | 歯形曲線 → 歯厚 → バックラッシュ | `(Δs + 2Δa tanα − f_p − j_min)·cos α/2` | 0.04 mm |

### 歯先円がピッチ円より外側にあることを構造体に入れる

`involuteTMax = √((r_a/r_b)² − 1)` は `r_a < r_b` のときジャンク値 `0` を返す
（Mathlib の `Real.sqrt` が負の引数に `0` を返すため）。そのため以前は使う側が
`pitchRadius g ≤ addendumRadius g` を仮説として持ち回っていて、7 ファイル・
**24 個**の仮説になっていた。

```lean
addendum_valid : 0 ≤ module * (1 + profileShift - addendumShortening) + addendumOffset
```

を構造体のフィールドにすると、これが `pitchRadius ≤ addendumRadius` と同値なので
（`pitchRadius_le_addendumRadius`）仮説は全部消える。`pitchRadius` や
`addendumRadius` を使わず**生の不等式**で書いてあるのは、構成時に `norm_num` だけで
潰せるようにするため——定義を展開しないと進まない形にすると、歯車を 1 つ作るたびに
補題が要る。

代償として、`profileShift` や `addendumShortening` を変える 3 つのコンストラクタ
（`withProfileShift` / `withAddendumShortening` / `withShapeOffsets`）が証明を
1 つ受け取るようになる。

### `Meshes` は一番強い主張を指す

「かみ合う」と言えるには 2 つ要る。**歯先が相手の歯底に当たらないこと**（静的、
半径の関係だけで決まる）と、**回転しても接触が途切れないこと**（動的、
かみあい率 `ε ≥ 1`）。片方だけでは足りない——半径が干渉しなくても `ε < 1` なら
歯が離れる瞬間があり、そこで駆動が途切れる。

以前は弱いほう（半径の条件だけ）を `Meshes` と呼んでいた。名前が主張より弱いと、
`Meshes` が成り立っているのにかみ合わない設計が作れてしまう。いまは

```lean
def NoRadialInterference (g₁ g₂ : GearProfile) (a : ℝ) : Prop :=
  0 ≤ radialGap g₁ g₂ a ∧ 0 ≤ radialGap g₂ g₁ a

def Meshes (g₁ g₂ : GearProfile) (a αw : ℝ) : Prop :=
  NoRadialInterference g₁ g₂ a ∧ 1 ≤ contactRatio g₁ g₂ a αw
```

と分けてある（`Meshing/NoRadialInterference.lean` と `Meshing/Meshes.lean`）。

### かみ合わせられる対

```lean
def MeshablePair (g₁ g₂ : GearProfile) : Prop :=
  g₁.module = g₂.module ∧ g₁.pressureAngle = g₂.pressureAngle
```

中心距離も歯形の誤差も関係しない、2 枚の諸元だけで決まる条件。基礎円ピッチ
`p_b = π m cos α` の一致と同値で（`MeshablePair.basePitch_eq`）、**かみあい率が
意味を持つための前提**でもある——`contactRatio` は `lengthOfAction / basePitch g₁`
と `g₁` のピッチで割るので、2 枚のピッチが違えばその量自体が定義できない。

`conjugateInvolutePair` はこれと同じ条件である。以前は「圧力角が一致」かつ
「基円/ピッチ比が一致」の連言だったが、`baseRadius / pitchRadius = cos α` なので
後者は前者から従う冗長な条件だった。代わりに抜けていたモジュールの一致を入れてある。

### 廃止された旧 JIS B 1703 の表

`process (backlash = 1703)` と書くと、旧 JIS B 1703（1999 年廃止）の表から
`j_min` / `j_max` を引く。歯車ごとに（モジュール, 基準円直径）で引いて和を取り、
中間のモジュールは上に丸める（安全側）。

```
旧 JIS B 1703（廃止）の表 → j = 0.1100 〜 0.4100 mm（規範ではなく目安）
```

**この規格は廃止されていて、現行の代替は存在しない**（ISO も規格ではなく技術報告
ISO/TR 10064-2 の推奨事項に格下げした）。したがってこれは規範ではなく目安である。
公開されている抜粋はモジュール 3 以下・直径 400 mm 以下で、範囲外は `✘` になる。

**最小値は等級によらない。**旧 2 級・4 級・5 級の 3 表を並べると最小値は完全に
同一で、等級で変わるのは最大値だけ。意味が違うため——最小バックラッシュは
**潤滑と熱の要求**（油膜の隙間と熱膨張の逃げ、だから寸法に比例して増える）、
最大バックラッシュは**精度の帰結**（悪い等級ほど狭く保てない）。旧 2 級の表に
「高速回転して発熱量が大きい場合に用いる」括弧付きの最小値があるのも同じ読み。

この表と JIS B 1702-1 の精度の式を突き合わせると、モデルの検算になる
（`GearMesh2DTest/GearCadNumerics.lean`）。列挙はモジュール 6 区分 × 歯数
`20, 30, 40, 60, 80, 100` × 比 1:1 と 1:2 のうち両規格の適用範囲に入る **69 通り**で、
`b1703Cases` がその列挙そのもの。数字はすべてビルド時に検査される。

### 許容値の読み方を選ぶ

規格の表から歯厚予算を組むとき、歯形公差に全歯形偏差 `ffα + fHα` を取るか形状偏差
`ffα` だけを取るかで予算が変わる。これは規格の読み方の趣味ではなく**工程の性質**で、
`process (thickness_controlled = …)` で切り替える。

| `thickness_controlled` | 歯形 | 工程 | 8 級・`m = 2` の予算 |
|---|---|---|---|
| `1`（既定） | `ffα` | 歯厚を測って合わせる（ホブ切り、研削） | 0.107 mm |
| `0` | `Fα = √(ffα² + fHα²)` | 歯厚を測って直さない（3D プリント） | 0.127 mm |

`fHα` は歯形の平均線の**傾き**である。歯厚をまたぎ歯厚やオーバーピンで測って
工具の切り込みを合わせるなら、その系統分は設計上の歯厚減少 `Δs` に吸収される
（傾きが効くのは歯先寄り・歯元寄りで、そこはバックラッシュに効かない）。出てきた
ものをそのまま使う工程では吸収されないので、勾配分を残す。

**ピッチ誤差に選択肢はない。**単一ピッチ誤差 `f_p` が常に正しい（理由は次節）。

規格そのものは選んでくれない（JIS B 1702-1 は歯厚を規定範囲外と明記し、
バックラッシュの JIS B 1703 は廃止されている）。決めるのは幾何である。

**バックラッシュは特定の歯対の局所量**——かみ合っている歯の反対側の隙間は、
相手の隣り合う 2 歯が作る歯溝幅で決まる。これは単一ピッチ誤差 `f_p` の管轄で、
累積ピッチ誤差 `F_p` は**伝達誤差**（出力角が理想からどれだけずれるか）を支配する
別の量である。`F_p` を歯厚予算に入れるのは、運動精度の量を隙間の予算に入れていた
ことになる。同じく `fHα` は歯形の平均線の**傾き**で、歯厚をピッチ円で測って合わせる
工程ならピッチ円での寄与は消える（傾きが効くのは歯先寄り・歯元寄り）。

69 通りの走査はこれを裏づける。

| 読み方 | `F_p` が `j_min` を食い潰す | 8 級で可能域が空 | 予算中央値 |
|---|---|---|---|
| `ffα + fHα`, `F_p`（旧既定） | 27 / 69 | **65 / 69** | — |
| `ffα` のみ, `F_p` | 27 / 69 | 54 / 69 | — |
| `ffα + fHα`, `f_p` | 0 / 69 | 15 / 69 | — |
| `ffα` のみ, `f_p`（現既定） | 0 / 69 | **7 / 69** | 0.103 mm |

等級で見るとさらにはっきりする。

| 等級 | 旧既定で空 | 現既定で空 |
|---|---|---|
| 6 | 5 / 69 | 0 / 69 |
| 7 | 25 / 69 | 1 / 69 |
| 8 | **65 / 69** | 7 / 69 |

（いずれも偏心を入れない比較。旧既定の件数は式(10) を二乗和平方根に直した後の値で、
以前は `ffα + fHα` の過大評価により 8 級 69 / 69 と出ていた。）

**旧既定の読みは表と自己矛盾していた。**B 1703 の最大バックラッシュ表は**旧 4 級 =
N8 相当**の表、つまり 8 級はこの表が書かれた当の等級である。そこで
「どんな設計にも解が無い」と言う読みは成り立たない。

**現在の既定は整合する。**4〜6 級で 0 件、7 級で 1 件、8 級で 7 件と滑らかに
劣化し、落ちる 7 件はすべて `m ≤ 1` の最小の歯車。JIS の式は定数項を持つので予算に
`0.09` mm 程度の床があり、寸法に比例して縮む帯がそれを下回る。粗い等級の小さい
歯車で狭いバックラッシュが保てないのは、物理的に正しい挙動である。

### 解が存在しないことを先に言う

`j` に上下の限界があると歯厚減少 `Δs` は両側から挟まれる。挟まれた区間が空なら、
`Δs` をどう選んでも設計は成立しない。「`Δs` の可能域」の欄がこれを見ている。

```
  j（下界）   ≥    0.1100 mm  ✔  （指定 0.1631）
  j（上界）   ≤    0.4100 mm  ✘  （指定 0.6478）
  Δs の可能域 ≤    0.1623 mm  ✘  （指定 0.3469）
  ⚠ Δs をどう選んでも上下の j を両立できない（0.1846 mm 不足）
     円周方向の予算 0.2322 mm を 0.1399 mm 以下に（歯形公差か f_p を下げる）か、j の帯 0.3000 mm を広げる
```

区間の幅は予算のちょうど 2 倍で効くので、不足 `d` を埋めるには予算を `d/2` 減らす
しかなく、`Δs` を振っても動かない。個々の項目の `✘` とは質が違う——そちらは
設計を直せば消えるが、これは消えない。

既定を決めたのもこの検算である。かつての保守側の読みでは、旧 JIS B 1703 の
帯（`0.110 〜 0.410` mm）に対して **8 級ですら解が存在しない**。工業的にありふれた
等級で何も作れないのは、読みのほうが厳しすぎると考えるのが自然である。

### 標準歯ならかみあい率は 1 以上

設計者が経験則で知っていることを定理にした（`one_le_contactRatio_of_standard`）。

鍵は `√(r_a² − r_b²)` を直接評価しないこと。`a₀ sin α = (r_p₁ + r_p₂) sin α` は
歯車ごとに分かれ、基礎円ピッチも半分ずつに分けられるので、各歯車について

```
r_p sin α + p_b / 2 ≤ √(r_a² − r_b²)
```

を示せば足して `p_b ≤ L_a` がそのまま出る。左辺を二乗すると `sin² + cos² = 1` で
`r_p² sin²α` が両辺から消え、残るのは**歯数についての一次不等式**になる。

```
π² cos²α / 2 − 2 ≤ z (2 − π sin α cos α)
```

`α = 20°` なら `2.361 ≤ 0.981 z`、つまり `z ≥ 3` で足りる。切下げ限界 `z ≥ 17` を
通る設計は必ず満たす。`gear20` / `gear40` のかみあい率はこれまで約 100 行の数値
評価を積み上げて出していたが、一般定理から 3 行で出るようになった。

これで `Meshes`（強いほう）が具体例で言える（`meshes_gear20_gear40`）。

### `#mesh` が「かみ合う」を証明する

標準ペア（`z ≥ 17`）では、半径方向の非干渉・かみあい率 `ε ≥ 1`・トロコイド干渉
なしの 3 つがすべて Lean で証明され、最後に強いほうの `Meshes` が出る。

```
✔ かみあい率              1 ≤ ε                 ε = 1.635186（p_b ≤ 5.904273 ≤ L_a）
✔ トロコイド干渉なし      接触はフォーム円の外側 フォーム点 0.992826 / 7.833246 mm、…
✔ かみ合う                Meshes g₁ g₂ a₀ α     半径方向の非干渉と ε ≥ 1 の両方
```

トロコイド干渉の判定は `formPos`（フォーム点の作用線上の位置）と相手の
`approachLength` の和を `a sin α` と比べるだけで、両方向に課す。角度転位では
`a_w sin α_w` を下界（`a_w` の下界 × `sin γ`）で押さえる。

強いほうの `Meshes` は 3 経路すべてで出す。角度転位では作用中心距離と作用圧力角の
版（`Meshes G₁ G₂ a_w α_w`）になる。

### `ε` は上界である

`approachLength g = √(r_a² − r_b²)` は歯先までの長さで、**歯元のトロコイドまで
含んでいる**。実際に接触に使えるのはフォーム円より外側だけなので、本当の
かみあい長さは

```lean
noncomputable def usableLengthOfAction (g₁ g₂ : GearProfile) (a αw : ℝ) : ℝ :=
  min (approachLength g₁) (a * Real.sin αw - formPos g₂)
    - max (formPos g₁) (a * Real.sin αw - approachLength g₂)
```

で、これは**仮定なしに名目値以下**である（`usableLengthOfAction_le`）。つまり
`#mesh` が出す `ε` は上界であって、トロコイド干渉を排除しない限り `ε ≥ 1` は
接触が途切れないことの十分条件にならない。両方向で干渉がなければ名目値に
一致する（`usableLengthOfAction_eq_of_noFilletInterference`）。

### 偏心は中心距離のチャンネルに属する

偏心は歯厚の誤差ではない。偏心した歯車は歯形の中心が回転軸からずれているので、
**かみ合う瞬間の実効中心距離が 1 回転のあいだに `±(e₁ + e₂)` 振れる**。縮む側では
バックラッシュを食い、広がる側では増やす。

だから `Δa_min` と `Δa_max` の**両方**を広げる。上界に入れ忘れると
`j ≤ j_max` を実際より甘い前提で通してしまうので、これは保守性ではなく健全性の
問題である。`grade` を指定すると規格から自動で入る（次節）。

代償は小さくない。旧 JIS B 1703 の帯に対して可能域が空になる件数は、

| 等級 | 偏心なし | 偏心あり |
|---|---|---|
| 6 | 0 / 69 | 0 / 69 |
| 7 | 1 / 69 | 5 / 69 |
| 8 | 7 / 69 | 28 / 69 |
| 9 | 31 / 69 | 65 / 69 |

となり、この帯に対する実用上の上限は 8 級から 7 級あたりに下がる。中心距離を
組立ごとに測って合わせるなら `process (e = 0)` で外せるが、**書かずに済ませると
暗黙に `e = 0` を主張することになる**ので、外すなら明示的に。測定した歯溝の振れが
あれば `process (F_r = …)` と書ける（`e = F_r / 2` に換算される）。

### 偏心は本体の `F_p` から押さえる

**偏心量 `e` は、歯溝の振れ `F_r` ではなく累積ピッチ誤差 `F_p` から出している。**

`F_r = 0.9 F_p` は JIS B 1702-1:2016 の**附属書E（参考）式(E.1)** にあり、係数は
正しい。しかし E.6 が「歯溝の振れの測定は必須ではなく、そのため本体には含めて
いない」と述べている。つまり「JIS 8 級」と表示された歯車は `F_r ≤ F_rT` を
**保証していない**。等級の表示が約束していない性質を等級から導くのは筋が悪い。

代わりに本体 6.3 の `F_p` から幾何で押さえる。偏心した歯車は各歯の角度位置が
基準軸まわりに `e sin θ` 振れ、1 回転で山から谷まで `2e` 動くので、この成分は
そのまま累積ピッチ誤差に現れる。したがって

```
2e ≤ F_p   すなわち   e ≤ F_p / 2
```

`F_r` 経由の `e ≤ 0.45 F_p` より 11% 保守側だが（旧 JIS B 1703 の帯に対して
8 級で 2 件）、**既定の結論を支える数字がすべて本体の必須項目から来る**。

係数を差し替えたくなったときのために、**係数を振ったときの件数を
`GearMesh2DTest/GearCadNumerics.lean` に固定してある**（`infeasibleAt`。
`k = F_r/F_p` 相当で、現在の既定は `k = 1.0`）。

| `F_r / F_p` | 6 級 | 7 級 | 8 級 | 9 級 |
|---|---|---|---|---|
| 0（振れ無視） | 0 | 1 | 7 | 31 |
| 0.7 | 0 | 4 | 21 | 56 |
| 0.8 | 0 | 5 | 22 | 59 |
| 0.9（附属書E の `F_r`） | 0 | 5 | 26 | 63 |
| **1.0（現行 = `F_p/2`）** | 0 | 5 | **28** | 65 |
| 1.2 | 0 | 6 | 32 | 68 |

**6 級は係数に鈍感**で、どの値でも 0 件——細かい等級では結論が変わらない。
**8 級は敏感**で `0.7 〜 1.0` の範囲で 21〜28 件と動く。`m = 2`, `z = 20/40` では
窓幅が `0.5` μm しか残っていないので、係数を少し動かすだけで可否が反転する。

### バックラッシュは両側で見る

噛み込まないこと（`j ≥ j_min`）だけでなく、**ガタが出すぎないこと**（`j ≤ j_max`）も
要る（逆転時の打音、位置決め誤差、歯面の衝撃）。廃止された旧 JIS B 1703 の
バックラッシュ表が最小値と最大値の両方を規定していたのと同じ形で、下界と上界は
誤差予算 `B₁ + B₂` の符号だけが違う（`backlash_mem_of_budget`）。

中心距離の誤差も両側で取る。`Δa_min`（穴が狭い＝噛み込む向き）と `Δa_max`
（広い＝ガタが出る向き）は別のパラメータで、`j_max` を指定したときだけ上界の
証明義務が増える。

### 生成される定理の仮定は「現物の歯形」

`verify` が出す円周方向の定理は、歯厚ではなく**製造されたフランク**を仮定に取る。

```lean
theorem verified_backlash_ge (a s₁ s₂ : ℝ)
    (d₁ : PitchCrossingData T₁ 0.010000)
    (d₂ : PitchCrossingData T₂ 0.010000)
    (hp₁ : |s₁ - d₁.thickness| ≤ (0.002000 : ℝ))
    (hp₂ : |s₂ - d₂.thickness| ≤ (0.002000 : ℝ))
    (ha : standardCenterDistance T₁ T₂ + ((-0.005000) : ℝ) ≤ a) :
    (0.000000 : ℝ) ≤ backlashAt T₁ T₂ a s₁ s₂
```

`PitchCrossingData T₁ 0.010000` は「設計 `T₁` の歯面から 0.010 mm 以内にある
連続曲線が、ピッチ円と交わっている」という事実の束で、`process` に書いた
`L_profile` がそのまま現れる。以前はここが `|s₁ - pitchToothThickness T₁| ≤ …`
という**歯厚についての仮定**で、歯形公差との接続は名前の一致だけだった。

`f_p` だけは仮定のまま残っている（`hp₁`）。ピッチ誤差はフランク 1 枚の
モデルには現れない量なので、実測歯厚と交点から計算した歯厚とのずれとして
受け取る。

`Δs` を入れないと円周方向の予算は 0 なので、`L_profile` を少しでも入れた瞬間に
`✘` になる。これは表示の都合ではなく、**バックラッシュが負になる（噛み込む）** と
いう主張である。逆に `process` を書かないことは「誤差ゼロで作れる」と暗黙に
主張していることになるので、`Δs` も `process` も省いた `#mesh` の `✔` は
「理想形状なら噛み合う」までしか言っていない。

### JIS の精度等級から引く

`L_profile` を歯面の**法線方向**の公差に揃えたので、JIS B 1702-1:2016
（ISO 1328-1:2013 の MOD）の歯形誤差がそのまま使える。規格 5.4.4 が許容値の
方向を「軸直角平面上における基礎円の接線方向」と定めていて、これは
`Tolerance/Transversality.lean` が使う「involute の法線は基円の接線」という
事実そのものなので、**換算係数は 1**。

```
process (grade = 7, L_radial = 0.1, Δa = -0.005)
```

```
工程への要求（Δs₁ = 0.0900, Δs₂ = 0.0900 から）
  JIS 7 級 → L_profile 0.0122 / 0.0122, f_p 0.0117 / 0.0118 mm
  L_radial  ≤    0.5000 mm  ✔  （指定 0.1000）
  L_profile ≤    0.0491 mm  ✔  （指定 0.0438）
  Δa_min    ≥   -0.0217 mm  ✔  （指定 -0.0050）
```

規格から引けるのは歯形公差 `L_profile` と単一ピッチ誤差 `f_p` だけ。歯厚 `s` は
規格 5.2 が「この規格の規定範囲外」と明記している。バックラッシュの規格
（JIS B 1703）は **1999 年に廃止** され、ISO も規格ではなく技術報告
（ISO/TR 10064-2）の推奨事項に格下げした。理由ははっきりしていて、精度は
**単体歯車の性質**（1 枚測れば決まる）だから式にできたのに対し、バックラッシュは
**対と組立の性質**（中心距離・ハウジング公差・軸受のガタ・潤滑・熱・用途）で、
歯車 1 枚の表では表現しきれなくなったから。

したがって `Δs` に規範的な出典は今後も存在しない。これは規格値ではなく**設計判断**で、
だから `VerifySpec` では `thinning` を `process` の外に置いてある。中心距離の
誤差 `Δa` は組立側、半径方向の公差 `L_radial` は素材加工側で、どちらも歯車の
精度規格には出てこない——**歯車の精度規格は半径方向を管理していない**。
`L_max = m/4` に対して実際の旋削公差が桁違いに小さいことと整合する。

| パラメータ | 出どころ |
|---|---|
| `L_profile` | JIS B 1702-1 歯形誤差（`ffα + fHα` で上から押さえる） |
| `f_p` | JIS B 1702-1 単一ピッチ誤差 |
| `F_r` | JIS B 1702-1 歯溝の振れ（`0.9 F_p`。中心距離のチャンネルに入る） |
| `Δs` | **規範的な出典は存在しない**（JIS B 1703 は 1999 年廃止、ISO は技術報告に格下げ）。廃止された表は `process (backlash = 1703)` で目安として引ける |
| `Δa` | 組立側（ハウジングの穴間公差） |
| `L_radial` | 素材加工側（規格外） |

全歯形誤差 `Fα` の式は入手した規格ページで画像化されていて読めなかったので、
`Fα ≤ ffα + fHα`（幾何的に常に成り立つ）で上から押さえている。さらに `Fα` は
測定歯形を挟む**帯の幅**なので、片側の半径 `L` には帯の幅をそのまま当てている。
二重に安全側。

`Δa_min` の行は同じ不等式を中心距離について解いたもので、`L_profile` と
トレードオフになる（歯形を正確にすれば中心距離のずれを許せる、逆も同じ）。
根拠は `Tolerance/BacklashGuarantee.lean` の
`backlash_nonneg_of_profile_and_pitch_error_tight`。`f_p` は導出ではなく
**明示した仮定**である。

中心距離の項 `2Δa tanα` は **一次近似**で、厳密形は
`Tolerance/WorkingBacklash.lean` で作用ピッチ円の幾何から導いてある。

```
j = (a / a₀) · (π m − s₁ − s₂) + 2 a (inv α_w − inv α),   cos α_w = a₀ cos α / a
```

中心距離 `a` では作用ピッチ半径が `r_wᵢ = a zᵢ/(z₁+z₂)` になり、そこでの歯厚は
基円上の半歯角 `ψ` を使って `2 r_w (ψ − inv α_w)`。作用ピッチ円上の円ピッチから
両歯の歯厚を引けば上の式になる（`workingBacklash_eq`）。

**パイプラインはこの厳密形を使う。**`α_w` は閉じた式では書けないので、
`cos α_w = a₀ cos α / a` の値を数値で挟み、その値を挟む角度 `γ_w ≤ α_w ≤ β_w` を
生成側が選んで `inv` の単調性で `inv α_w` を挟む（`involuteFunction_le_of_cos_le`）。
角度の上下界を作る仕組み（`angleBlock`）は角度転位用のものをそのまま使っている。

一次近似 `2Δa tanα` は比較用に残してある。数値で見ると
`2Δa tanα ≤ 2a(inv α_w − inv α)` で、一次近似は厳密値を**下から**押さえる
（`m = 2`, `α = 20°`, `Δa = ±0.05` で相対 0.4%）。したがって下界では安全側だが
**上界では楽観的**で、そのままでは上界が保守的にならない。厳密形に移った理由。

厳密形は代わりに**中心距離の両側の界**を要求する。`2 a (inv α_w − inv α)` は
`a` と `α_w` の積なので、`Δa < 0` でこの項は負になり、下界を出すのに `a` の
上界が要る。生成される定理の仮定に `a ≤ a₀ + Δa_max` が増えるのはこのため。

`L_profile` は**歯面の法線方向**の公差（JIS の歯形誤差、三次元測定機で測れる量）で、
噛み合いに効くピッチ円上の**周方向**のずれとは `1 / cos α` 倍だけ違う。この係数は
`Tolerance/Transversality.lean` で証明してある（近似ではない）。鍵は「同じ基円の
involute は互いに平行曲線で、基準角を `β` ずらした involute 上の点は元の involute の
どの点からも `r_b |β|` 以上離れている」という等式的な事実で、`r_b = r_p cos α` から
`r_p |Δ| ≤ L / cos α` が出る。

歯厚への換算係数が `π` ではなく `2π/3` なのは、弦が半径以下という仮定を足した
締めた評価を使っているため（`arc_le_of_dist_le_of_le_radius`）。`π/2` は半円でしか
達成されない最悪値で、`L ≤ r_p` を置くだけで中心角が `π/3` に制限され、
予算は 1.5 倍に広がる。歯車では `L_max = m/4` に対し `r_p = m z / 2` なので
この仮定は自明に成り立つが、主張として明示するため `#mesh` にも欄を出している。

`GearDsl/Demo.lean` が動く例で、`lake build` にも含まれている。

> 検証は `#mesh` の実行ごとに Lean の環境へ一時的に定理を作って確かめ、終わったら
> 巻き戻す（ファイルに余計な定理は残らない）。`import` 込みで約 2 秒、エディタで
> Lean サーバが常駐している状態なら 1 秒未満で返る。

infoview では ProofWidgets の HTML として**色付きの表**で出る（`✔` は緑、`✘` は赤、
修正案はリンク色）。色は VS Code のテーマ変数（`var(--vscode-charts-green, …)` など）
から取るので、明暗どちらのテーマでも読める。バッチ実行（`lake build` など）では
同じ内容がプレーンテキストで出る。

### UI との契約（JSON）

表示の元になっているデータは UI 非依存の JSON として取り出せる。独自 UI を作るときは
これを読めばよく、`#mesh` の表示もこの形を色付けしているだけ。

```bash
lake exe gearcad check --m 2 --z1 14 --z2 40 --alpha 20 --format json
```

```json
{ "params":  { "module": 2, "z1": 14, "z2": 40, "pressureAngleDeg": 20, "x1": 0, "x2": 0,
               "thinning1": 0, "thinning2": 0 },
  "metrics": { "contactRatio": 1.588133, "lMax": 0.5, "gear1": { "undercutTeethLimit": 17.097264, … } },
  "tolerance": [ { "label": "L_radial", "rel": "≤", "limit": 0.5, "value": 0, "ok": true,
                   "note": "m/4" }, … ],
  "goals":   [ { "label": "切下げなし（歯車 ₁）", "statement": "2 ≤ z₁ sin²α", "ok": false,
                 "detail": "z₁ = 14 < 限界 17.097264（切下げが起きることを証明）",
                 "fix": "z₁ ≥ 18 にするか、転位 x₁ ≥ 0.181156",
                 "leanCheckable": true, "src": "theorem verified_undercut₁ : … " } ],
  "summary": { "total": 9, "ok": 7, "failed": 2, "leanCheckable": 4 } }
```

## 簡易 2D CAD（`gearcad`）

証明側（`GearMesh2D`、`ℝ`）に対応する **Float の計算モデル** を `GearCad/` に置き、
作図・診断・検証ファイル生成を行う CLI を用意している。`Real` は計算できないので
作図には Float の写しが要り、Float では証明できないので妥当性は Lean 側の定理で
確かめる、という分担になっている。

```bash
lake build                      # gearcad も既定ターゲットに含まれる

# 歯形を SVG で出力（歯元は実際のトロコイド、--root radial で近似版）
lake exe gearcad profile --m 2 --z 20 --alpha 20 --out gear20.svg

# かみ合い図（作用線・接触区間・ピッチ点つき）
lake exe gearcad pair --m 2 --z1 20 --z2 40 --alpha 20 --out pair.svg

# CAD 取り込み用の DXF（R12、単位 mm）
lake exe gearcad profile --m 2 --z 20 --alpha 20 --format dxf --out gear20.dxf

# 諸元の診断（かみあい率・切下げ限界・歯先の尖り・頂隙・フォーム円…）
lake exe gearcad check --m 2 --z1 20 --z2 40 --alpha 20

# そのパラメータが本当にかみ合うかを検証する Lean ファイルを生成
lake exe gearcad verify --m 2 --z1 20 --z2 40 --alpha 20 --out Verified.lean
lake env lean Verified.lean     # コンパイルが通れば、それが証明

# 工程の誤差まで入れて検証する（バックラッシュの上下界も証明対象になる）
lake exe gearcad verify --m 2 --z1 20 --z2 40 --alpha 20 \
  --ds 0.05 --Lr 0.1 --Lp 0.01 --da -0.005 --Fp 0.002 --out VerifiedProcess.lean

# 公差を JIS の精度等級から引き、バックラッシュの上限も課す
lake exe gearcad verify --m 2 --z1 20 --z2 40 --alpha 20 \
  --ds 0.09 --grade 7 --Lr 0.1 --da -0.005 --daMax 0.02 --jmax 0.41 --out VerifiedJis.lean
```

工程のオプション:

| オプション | 意味 |
|---|---|
| `--ds` / `--ds1` / `--ds2` | 設計上の歯厚減少 `Δs` [mm] |
| `--Lr` | 半径方向の公差 `L_radial` [mm] |
| `--Lp` / `--Lp1` / `--Lp2` | 歯形公差 `L_profile`（歯面の法線方向）[mm] |
| `--fp` / `--fp1` / `--fp2` | 単一ピッチ誤差 `f_p` [mm] |
| `--da` / `--daMax` | 中心距離の誤差 `Δa_min` / `Δa_max` [mm] |
| `--jmin` / `--jmax` | 要求するバックラッシュの範囲 [mm]（既定は `j ≥ 0`） |
| `--grade` | JIS B 1702-1 の精度等級（`L_profile` と `f_p` を式から引く） |
| `--backlash 1703` | 旧 JIS B 1703（廃止）の表から `j_min` / `j_max` を引く |

`verify` が生成するファイルは、パラメータから `mkStandard` で `GearProfile` の
インスタンスを作り、`nominal_noRadialInterference_mkStandard`（かみ合い）、`L_max_mkStandard`
（臨界公差 `m/4`）、`correctTransmission_mkStandard`（伝達比）、
`closedToothHypotheses_mkStandard`（閉曲線歯廓）、`noUndercut_mkStandard`
（切下げなし）を適用する。`π` の数値評価から
`cos α ≥ 3/4` や `sin α` の下界も自動で組み立てる（`π` は 6 桁
`3.141592 < π < 3.141593` まで詰めてある）。適用できない条件
（`z < 17`、切下げが起きる、圧力角が大きすぎる）は、その旨のコメントか、
**逆向きの定理**（`z sin²α < 2`＝切下げが起きる）を出す。

| ファイル | 内容 |
|---|---|
| `GearCad/Spec.lean` | 設計パラメータと導出量（`GearProfile` の Float 版） |
| `GearCad/Curve.lean` | 歯形のサンプリング（involute・歯頂アーク・歯元トロコイド・全歯外郭） |
| `GearCad/Svg.lean` / `Dxf.lean` | SVG / DXF 出力 |
| `GearCad/Diagnostics.lean` | 諸元・判定の数値レポート |
| `GearCad/Verify.lean` | 検証プラン（証明義務・修正案）・工程仕様 `ProcessSpec`・Lean ファイルの生成 |
| `GearCad/Jis.lean` | JIS B 1702-1:2016（ISO 1328-1:2013 MOD）の許容値を精度等級から計算 |
| `GearCad/Backlash1703.lean` | 旧 JIS B 1703（1999 年廃止）のバックラッシュ表（目安） |
| `GearCad/Json.lean` | UI 向けの JSON 契約 |
| `GearCad/Dsl.lean` | DSL のテキストパーサ（VS Code の外で使う版） |
| `Main.lean` | CLI と常駐サーバ（`gearcad serve`） |
| `GearDsl/` | 歯車 DSL（`gear` 宣言、`#mesh`、`#draw`、`#gearinfo`） |
| `web/gearcad-server.mjs` / `web/gearpad.html` | `gearcad serve` を使う独自エディタのプロトタイプ |

### 常駐サーバ（`gearcad serve`）— 独自 UI 向け

VS Code を離れて独自のソフトウェアにするための土台。`GearMesh2D` の olean を
**起動時に 1 回だけ** 読み込んで常駐し、標準入出力で 1 行 1 JSON をやり取りする。

```bash
lake env gearcad serve
```

```jsonc
// ← エディタが打鍵のたびに投げる（DSL のソースをまるごと）
{"id": 1, "cmd": "check",
 "source": "gear pinion (m = 2, z = 20, α = 20)\ngear ring (m = 2, z = 40, α = 20)\nmesh pinion ring"}

// → 返る
{"id": 1, "ok": true,
 "diagnostics": [],                       // 行・列つきの構文/参照エラー
 "gears": [{"name": "pinion", "metrics": {…}}, …],
 "views": [{"kind": "mesh", "line": 2, "gears": ["pinion", "ring"],
            "svg": "<svg …>",             // そのまま貼れる図
            "report": {"goals": [{"mark": "✔", "goal": {…}, "leanOk": true, "error": null}, …],
                       "summary": {"proved": 15, "numeric": 0, "failed": 0, "meshes": true}}}]}
```

* `cmd` は `check` / `ping` / `shutdown`。
* `mark` は `✔`（Lean で証明済み）/ `·`（Float の判定のみ）/ `✘`（不成立）/ `⚠`（確かめられず）で、
  `#mesh` の infoview 表示と同じ。色や並べ方は UI 側の自由。
* DSL の文法は `GearDsl` と同じ（`gear` / `mesh` / `draw` / `info`、`#mesh` 等の綴りも可）。
  違いは 1 文 1 行であることだけ。
* 同じパラメータの検証結果はキャッシュするので、打鍵のたびに投げても再計算しない。

手元での実測は、起動（Mathlib 込みの olean 読み込み）が約 1.5 秒、1 回の `check` が
標準歯ペアで約 2 秒・角度転位ペアで約 4.5 秒、同じパラメータの再検証は 0 秒。

### 独自エディタのプロトタイプ（`gearpad`）

`gearcad serve` を使って、理想形（左にコードを書く / 右に証明状態と図が出る）を
そのまま作ったもの。依存パッケージはなく、Node の標準ライブラリだけで動く。

```bash
node web/gearcad-server.mjs        # 既定で http://localhost:8787/
```

| ファイル | 役割 |
|---|---|
| `web/gearcad-server.mjs` | `lake env gearcad serve` を常駐させ、`POST /check` で仲介する |
| `web/gearpad.html` | 左に DSL のエディタ、右に証明状態（色つき）と SVG |

打鍵が止まって 0.4 秒後に検証し、`✔` / `·` / `✘` / `⚠` と「あと何が足りないか」を
右側に並べる。構文エラーは行番号つきで下に出て、クリックするとその行に飛ぶ。
義務の名前をクリックすると、その義務を実際に確かめた **Lean のソース** が開く。
図は `gearcad` が返した SVG をそのまま貼っているので、**ブラウザ側に歯車の式は 1 行もない**。
以前は通信なしで動く `web/gearboard.html` が同じ式を JS で再実装していたが、Lean とも
`GearCad` とも照合されない第 3 の実装になっていたので削除した。数値を出す実装は
`GearMesh2D`（証明）と `GearCad`（Float の写し、回帰検査つき）の 2 つだけにする。

## ビルド

```bash
lake build
```

`lake build` は本体に加えて `GearMesh2DTest` も検査する。これは**このリポジトリが
宣言したすべての定理**（2495 件）について `sorryAx` への依存がないことを確認する
もので、`sorry` が混入するとビルドが失敗する。

絞り込みは名前空間ではなく**宣言がどのファイルに由来するか**で行う。以前は
`GearMesh2D` 名前空間だけを見ていたが、`gearcad` が生成する検証ファイル
（`Verified*.lean`、`GearCadVerified*` 名前空間）が検査の外に落ちていた。
`sorry` は警告であってエラーではないので、生成物に混入してもビルドは警告 1 行で
通ってしまう。生成物こそ「この設計は検証済み」と主張している当のものなので、
ここが外れているのは穴だった。モジュールで絞れば、生成器が名前空間を変えても
新しいファイルが増えても自動的に検査対象に入る。

WSL 上で開発する場合は、VS Code / Cursor で **WSL モード**（`WSL: Reopen Folder in WSL`）で開くこと。

## まとめの定理

個々の結果を束ねた定理を [`Theorems/Summary.lean`](GearMesh2D/Theorems/Summary.lean)
に置いている。

| 定理 | 内容 |
|------|------|
| `mkStandard_summary` | 任意パラメータ `(m, z₁, z₂, α)` の標準歯車ペアについて、噛み合い・臨界公差 `m/4`・伝達比・閉曲線歯廓・切下げなしを一括で保証 |
| `gear20_gear40_summary` | 具体例 20×40 について、噛み合い・公差・伝達比・かみあい率・切下げ・歯先の尖り・歯元干渉・領域分離（2D/3D）をまとめて保証 |

## 主要な定理

### 噛み合いと公差

| 定理 | ファイル | 内容 |
|------|---------|------|
| `NoRadialInterference` | `Meshing/NoRadialInterference.lean` | 噛み合いの定義。歯頂円と相手の歯底円の隙間が**両方向とも**非負。中心距離を固定しないので `a₀` でも `a_w` でも使える |
| `nominal_noRadialInterference` | `Theorems/NominalMesh.lean` | ノミナル歯車ペアは標準中心距離で噛み合う |
| `tolerance_implies_mesh` | `Theorems/ToleranceMesh.lean` | 公差 `L ≤ L_max` なら実形状も噛み合う |
| `tolerance_implies_mesh_standard` | `Theorems/StandardGearMesh.lean` | 同、標準歯ペア向けに前提を整理した版 |
| `L_max_standard` | `Meshing/Interference.lean` | 臨界公差は `L_max = m/4`（歯数・圧力角に非依存） |
| `curveToothThicknessBudget_eq` | `Tolerance/Deviation.lean` | 歯形公差が歯厚に与える上界 `π L`（幾何から導出） |

### 伝達比と運動学

| 定理 | ファイル | 内容 |
|------|---------|------|
| `tolerance_preserves_transmission` | `Theorems/TransmissionMesh.lean` | 公差内でもピッチ点接触と伝達比を保持 |
| `norm_orbitVelocity` | `Meshing/Kinematics.lean` | 周速度の大きさ `= \|ω\| r`（SE(2) 回転の微分） |
| `angularVelocityRatio_of_rollingContact` | 同上 | **すべりなし条件から** `\|ω₁\|/\|ω₂\| = z₂/z₁` を導出 |
| `rollingContact_opposite_sign` | 同上 | 外歯車ペアは互いに逆回転 |
| `kinematicTransmission_standard` | 同上 | 運動学的内容を含む伝達条件 |

### involute 歯形の理論的な核

| 定理 | ファイル | 内容 |
|------|---------|------|
| `involuteNormalFoot_eq` | `Geometry/InvoluteNormal.lean` | 法線上の点 `r_b(cos t, sin t)` が基円上にある |
| `inner_involuteNormalFoot_normalDir` | 同上 | その点は原点から法線への垂線の足 |
| `infDist_origin_normalLine` | 同上 | **involute のどの点でも法線と原点の距離は `r_b`**（法線は常に基円に接する） |
| `workingPitchRadius_ratio_eq_baseRadius_ratio` | `Theorems/AngleShiftMesh.lean` | 伝達比は基円半径の比だけで決まる（中心距離の誤差に鈍感） |

### 作用線と接触点

| 定理 | ファイル | 内容 |
|------|---------|------|
| `infDist_center₁_lineOfAction` / `_center₂_` | `Meshing/LineOfAction.lean` | **作用線は両基円の共通接線** |
| `contactPoint_eq` | 同上 | 接触点は作用線上の位置 `r_b(α_w + θ)` にある |
| `common_normal_eq_lineOfAction` | 同上 | **両歯車の接触点における法線がともに作用線に一致（共通法線）** |
| `contactPos_add_toothPitchAngle` | 同上 | 1 歯分回ると接触点は基礎円ピッチだけ進む（区間モデルの根拠） |
| `contact_iff` | 同上 | 接触条件 ⟺ `r₁θ₁ + r₂θ₂` が一定 |
| `angularRatio_of_contact` | 同上 | **接触の維持から伝達比 `z₂/z₁` が導かれる** |
| `approachLength_eq_baseRadius_mul_involuteTMax` | 同上 | `√(r_a²−r_b²) = r_b t_max`（フランクが覆う長さ） |
| `contactPos_mem_flankRange₁` / `₂` | 同上 | パラメータ域 `t ∈ [0, t_max]` が作用線上の区間に対応 |
| `lengthOfAction_eq_contactInterval_length` | 同上 | **かみあい長さ = 両フランクの接触区間の長さ** |

### 接触区間の端点

| 定理 | ファイル | 内容 |
|------|---------|------|
| `dist_lineOfActionPoint_origin` | `Meshing/ContactInterval.lean` | 作用線上の点と中心の距離は `√(r_b² + s²)`（`F₁` が垂線の足） |
| `dist_lineOfActionPoint_eq_addendumRadius_iff` | 同上 | **作用線が歯先円と交わるのはちょうど `s = √(r_a² − r_b²)`** |
| `flankRange₁_eq_setOf` / `flankRange₂_eq_setOf` | 同上 | フランクが覆う区間 = 作用線のうち歯先円の内側の部分 |
| `flankRange_inter_eq_setOf` | 同上 | **かみあい区間 = 作用線が両歯先円で切り取られる線分** |
| `contactPoint_tip` | 同上 | **区間の上端は歯廓の歯先（`u = 1`）で、そこが歯先円と作用線の交点** |
| `contactPoint_base` | 同上 | 区間の下端は歯廓の基円端（`u = 1/5`）で、基円との接点 |
| `contactPoint_eq_rotate_rightFlank` | 同上 | 接触点は歯廓の右フランク上の点の回転（`rightFlankParam` が対応） |
| `contactInterval_eq_image` | 同上 | **区間モデル `[k p_b, k p_b + L_a]` は幾何の接触区間の平行移動** |

### かみあい率と接触の連続性

| 定理 | ファイル | 内容 |
|------|---------|------|
| `basePitch_eq_baseCircumference_div_teeth` | `Meshing/ContactRatio.lean` | 基礎円ピッチ `p_b = π m cos α = 2π r_b / z` |
| `contactPointParam_add_toothPitchAngle` | 同上 | 1 歯分 `2π/z` 回ると接触点は作用線上を `p_b` 進む |
| `exists_contact_of_one_le_contactRatio` | 同上 | **かみあい率 `ε ≥ 1` なら常に少なくとも 1 対の歯が接触** |
| `exists_contact_at_angle` | 同上 | 同上を回転角の言葉で述べたもの |
| `two_contacts_of_two_le_contactRatio` | 同上 | `ε ≥ 2` なら常に 2 対以上が接触 |
| `one_le_contactRatio_gear20` | `Theorems/ContactRatioMesh.lean` | `gear20` ペアの `ε ≥ 1`（実際は ≈1.56） |
| `one_le_contactRatio_gear20_gear40` | 同上 | 20×40 ペアの `ε ≥ 1`（実際は ≈1.64） |

### 歯廓の幾何

| 定理 | ファイル | 内容 |
|------|---------|------|
| `toothHalfAngle` | `Geometry/ClosedTooth.lean` | 基円上の半歯角 `π/(2z) + 2x tanα/z + inv α`。フランクは `ψ - φ(t)` に置かれ、歯先へ向かって細くなる |
| `pitchHalfAngle` / `profileShiftAngle` | 同上 | ピッチ円上の半歯角と、転位による増分 `2x tanα/z` |
| `closedTooth_is_closed` | 同上 | 1 歯分閉曲線が閉じる（`γ 4 = γ 0`） |
| `closedTooth_join_at_one` / `_two` / `_three` | 同上 | 各区間接続点の C⁰ 連続 |
| `ClosedToothHypotheses.of_standard` | 同上 | `z ≥ 17`, `cos α ≥ 3/4`, `\|x\| ≤ 1` から仮定を自動導出 |
| `closedTooth_norm_le` | `Geometry/OutlineBounds.lean` | 歯廓は歯頂円の内側（`‖γ s‖ ≤ r_a`） |
| `closedTooth_norm_ge` | 同上 | 歯廓は歯底円の外側（`r_d ≤ r_b` のとき） |
| `tipHalfAngle` | `Geometry/ToothTip.lean` | 歯先の半歯角 `ψ_a = ψ − φ(t_max)` |
| `rightFlank_tipPoint` / `leftFlank_tipPoint` | 同上 | 歯廓の歯先点は極角 `±ψ_a` にある |
| `measuredToothThickness_at_tip` | 同上 | 歯先円上の歯厚は `2 r_a ψ_a` |
| `toothTipNotPointed_iff` | 同上 | **尖らない条件は古典的な `inv α_a − inv α < π/(2z) + 2x tanα/z`** |
| `sub_cube_div_three_le_arctan` | 同上 | `arctan t ≥ t − t³/3`（導関数 `t⁴/(1+t²) ≥ 0` から） |
| `toothTipNotPointed_of_cube_lt` | 同上 | 十分条件 `t_max³/3 < ψ` |
| `septic_le_arctan` | 同上 | `arctan t ≥ t − t³/3 + t⁵/5 − t⁷/7`（導関数 `t⁸/(1+t²) ≥ 0` から） |
| `involuteAngleShift_le_septic` | 同上 | `φ(t) ≤ t³/3 − t⁵/5 + t⁷/7`（`t ≲ 1.18` では立方評価より鋭い） |
| `involuteAngleShift_monotoneOn` | 同上 | `φ` は `[0, ∞)` で単調増加（`φ'(t) = t²/(1+t²)`） |
| `toothTipNotPointed_of_septic_lt` | 同上 | 7 次評価による十分条件 |
| `arctan_le_quintic` / `quintic_le_involuteAngleShift` | 同上 | `φ(t) ≥ t³/3 − t⁵/5`（尖ることを示す側） |
| `arctan_le_tangent_at_one` | `Geometry/TrigBounds.lean` | `arctan t ≤ π/4 + (t−1)/2`（`t = 1` での接線、凹性による） |
| `involuteAngleShift_ge_tangent` | `Geometry/ToothTip.lean` | `φ(t) ≥ (t+1)/2 − π/4`。`t ≈ 1` で交代級数よりはるかに鋭い |
| `involuteAngleShift_sub_le` | 同上 | `φ(b) − φ(a) ≤ (b−a)·b²/(1+b²)`（平均値の定理の形） |
| `toothTipNotPointed_of_increment_lt` | 同上 | より鋭い十分条件（歯数が大きい側でも有効） |
| `toothTipNotPointed_gear20` / `_gear40` | `Theorems/ToothTipMesh.lean` | **具体例の歯先は尖らない** |

### 切下げ（アンダーカット）とトロコイド干渉

ラック工具（ホブ）のピッチ線が歯車のピッチ円を転がる創成モデルから導く。
`Geometry/Involute.lean` で天下り的に定義した involute 曲線が、この創成の
帰結として得られる（創成定理）。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `inner_rackFlankDir_rackLineOfActionDir` | `Geometry/RackGeneration.lean` | 工具フランクの法線は作用線（共役作用） |
| `rackContactPoint_mem_rackFlankLine` | 同上 | 転がり角 `φ` の接触点は工具フランク上、作用線上の `s = r_b φ` |
| `rotatePoint_rackContactPoint` | 同上 | **創成定理: ラック創成で削られる歯面は involute**（`t = tan α − φ`） |
| `leftFlankγ_eq_rotate_rackContactPoint` | 同上 | 歯廓の左フランクはラック創成の結果に一致する |
| `dist_rackContactPoint_origin` | 同上 | 接触点の半径は `r_b √(1 + (tan α − φ)²)` |
| `dist_rackLineOfActionPoint_origin` | 同上 | 作用線上の点の半径は `√(r_b² + (s − r_p sin α)²)` |
| `dist_interferencePoint_origin` | 同上 | 干渉点（ピッチ点から `r_p sin α`）は基円上 |
| `noUndercut_iff_teeth_ge` | 同上 | **切下げ限界 `z ≥ 2(1 − x)/sin²α`**（古典的な公式） |
| `undercutTeethLimit_antitone` | 同上 | 正の転位は切下げ限界歯数を下げる |
| `noUndercut_iff_minProfileShift_le` | 同上 | **切下げを避ける最小転位量 `x_min = 1 − z sin²α/2`** |
| `baseRadius_le_formRadius` | 同上 | 有効歯形の下端（フォーム円）は基円の外側 |
| `dist_trochoidPoint_ge` / `_eq_iff` | 同上 | **歯元のトロコイドは半径 `r_p − h` の円の外側にあり 1 点で接する** |
| `pitchRadius_sub_rackTipDepth` | 同上 | 工具歯先が届く最小半径＝歯底円半径（`r_d` の創成的な裏付け） |
| `formRadius_le_dist_of_noFilletInterference` | `Meshing/FilletInterference.lean` | **歯元干渉がなければ接触は常にフォーム円の外側** |
| `noFilletInterference_of_approachLength_le` | 同上 | 相手の歯先が浅ければ歯元干渉は起きない |
| `signedDist_nonneg` | `Meshing/UndercutRemoval.lean` | involute は自分の接線すべての「歯車材料側」にある（`σ = r_b(sin δ − t cos δ + t')`） |
| `flankSignedDist_nonneg_of_noUndercut_of_cutting` | 同上 | **切下げがなければ、工具が切っている間ずっと歯面は削られない** |
| `exists_removed_flankPoint_of_undercut` | 同上 | **切下げが起きるなら、基円のすぐ外側の歯面点が工具の切り込み深さの範囲内で材料側に入る（＝削り取られる）** |
| `rackDepth_flankPointAt` | 同上 | 歯面点の深さ `r_p − r_b(cos(χ+t) + t sin(χ+t))` |
| `undercutTeethLimit_gt_17` / `_lt_18` | `Theorems/UndercutMesh.lean` | **`α = 20°` の切下げ限界は `17 < 2/sin²α < 18`**（≈ 17.097） |
| `exists_removed_flankPoint_gear14` / `flankSignedDist_nonneg_gear20` | 同上 | 具体例（`z = 14` は削られる、`z = 20` は削られない） |
| `noUndercut_gear20` / `_gear40` | 同上 | 具体例には切下げがない |
| `noFilletInterference_gear20` ほか | 同上 | 具体例には歯元干渉がない |
| `not_noUndercut_gear14` / `noUndercut_gear14_shift` | 同上 | `z = 14` は切下げるが、転位 `x = 0.2` で避けられる |

> `standard_design` が要求する `z ≥ 17` は **実用上の** 切下げ限界。上の
> `undercutTeethLimit_gt_17` により、`α = 20°` で厳密に切下げが生じないのは
> `z ≥ 18` からで、`z = 17` では理論上わずかな切下げがある。

### 領域レベルの非干渉

| 定理 | ファイル | 内容 |
|------|---------|------|
| `radialGap_standard` | `Meshing/Region.lean` | 頂隙は `0.25 m` |
| `fullGearOutline_image_subset_tipEnvelope` | 同上 | 全歯外郭は歯頂包絡に含まれる |
| `fullGearOutline_disjoint_rootCore` | 同上 | **一方の外郭が他方の芯と点集合として交わらない** |
| `noTipInterference_of_radialGap` | `Meshing/Interference.lean` | 旧・和形式の条件が各方向の条件から従う |

### 歯元のトロコイド（フィレット）

歯元を「半径方向の線分＋歯底円アーク」で近似していたのを、ラック創成が実際に
作るトロコイドに置き換えた歯廓。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `filletTrochoid_cornerContact` | `Geometry/Fillet.lean` | 工具コーナーが接触点に来る転がり角 `φ_c = h/(r_b sin α)` |
| `filletTrochoid_cornerContact_eq_involute` | 同上 | **歯元トロコイドはフォーム点で involute 歯面と出会う** |
| `filletTrochoid_min` | 同上 | 最深点は `φ_min = h tan α / r_p`、半径は `r_p − h` |
| `dist_filletTrochoid_mono` | 同上 | `φ_min` から先で半径は単調増加 |
| `closedToothFillet_is_closed` | `Geometry/ClosedToothFillet.lean` | **トロコイド付き歯廓も閉曲線** |
| `closedToothFillet_join_at_one` / `_two` / `_three` | 同上 | 各区間接続点の C⁰ 連続 |
| `fillet_form_join` | 同上 | フォーム点でのつなぎ目が一致する |
| `closedToothFillet_norm_le` / `_ge` | 同上 | 半径範囲 `r_p − h ≤ ‖γ s‖ ≤ r_a` |
| `filletHypotheses_gear40` ほか | `Theorems/FilletMesh.lean` | 具体例（`z = 40`、`h = 2.5` mm、`37.5 ≤ ‖γ‖ ≤ 42`） |

> `z = 20` に深さ `1.25 m` の工具コーナーを当てると、`2·1.25/sin²20° ≈ 21.4 > 20`
> なのでフォーム点が基円の内側に来てしまう。歯元まで完全に involute で終わる例には
> `z ≥ 22` が要る — 切下げ理論そのものの現れ。

### ラックとピニオン

ラック創成の幾何は、そのままラックとのかみ合いの幾何でもある。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `rackRadialGap_standard` / `_'_standard` | `Meshing/RackMesh.lean` | ラック相手でも頂隙は `0.25 m`（両方向） |
| `rackMeshes_standard` | 同上 | **標準歯車はラックとかみ合う** |
| `rackLengthOfAction` | 同上 | かみあい長さ `= √(r_a²−r_b²) − formPos` |
| `exists_rack_contact_at_angle` | 同上 | かみあい率 `≥ 1` ならどの回転角でも接触が途切れない |
| `one_le_rackContactRatio_gear20` | `Theorems/RackPinionMesh.lean` | 具体例のかみあい率（実際は `≈ 1.77`） |

### 内歯車（インターナルギヤ）

内歯車では歯が内側を向くので、歯先円が歯底円より小さく、中心距離は半径の
**差** になる。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `internalCenterDistance_eq_sub_pitchRadius` | `Meshing/InternalMesh.lean` | 中心距離 `a = r_p2 − r_p1 = m(z₂−z₁)/2` |
| `internalRadialGap_standard` / `'_standard` | 同上 | **内歯ペアでも頂隙は両方向とも `0.25 m`** |
| `internalMeshes_standard` | 同上 | 標準の内歯ペアは標準中心距離でかみ合う |
| `tipEnvelope_disjoint_internalRootRegion` | 同上 | ピニオンの歯頂包絡は内歯車の芯に届かない |
| `rootCore_disjoint_internalTipRegion` | 同上 | 内歯車の材料はピニオンの芯に届かない |
| `internalMeshes_gear20_gear40` | `Theorems/InternalGearMesh.lean` | 具体例（中心距離 20 mm、頂隙 0.5 mm） |

### 遊星歯車機構

外歯（サン↔プラネット）と内歯（プラネット↔リング）の両方を使う機構。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `concentricCondition_iff` | `Meshing/Planetary.lean` | **同心条件 ⟺ `z_r = z_s + 2 z_p`** |
| `dist_planetCenter_succ` | 同上 | 隣り合うプラネットの中心間距離は `2 a sin(π/N)` |
| `planet_tipEnvelope_disjoint` | 同上 | 隣接条件が成り立てば隣のプラネットと交わらない |
| `willisRelation_of_relative` | 同上 | **Willis の式 `z_s ω_s + z_r ω_r = (z_s + z_r) ω_c`** をキャリヤ基準のかみ合いから導出 |
| `speedRatio_of_ring_fixed` | 同上 | リング固定なら `ω_s/ω_c = 1 + z_r/z_s` |
| `speedRatio_planetary` | `Theorems/PlanetaryMesh.lean` | 具体例（サン 20・プラネット 20×4・リング 60、減速比 4） |

### 3D への押し出しとはすば歯車

平歯車は 2D 歯廓の押し出し、はすば歯車は高さに比例して回しながらの押し出し。
2D で作った公差・非干渉の議論をそのまま 3D に持ち上げられる。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `dist3D_extrude` | `Extrusion/Point3D.lean` | 押し出した 2 点の距離は `√(2D 距離² + 高さの差²)` |
| `dist3D_extrude_same` | 同上 | **同じ高さなら 3D の距離は 2D の距離に一致** |
| `dist3D_extrudeSurface_le` | 同上 | 2D の公差はそのまま押し出し曲面の公差になる |
| `extrudeSet_disjoint_iff` | `Extrusion/Solid.lean` | **立体の非干渉 ⟺ 断面の非干渉** |
| `noCoreOverlap3D_iff` / `_standard` | 同上 | 平歯車の 3D 非干渉は 2D に帰着する |
| `gearOutlineSolid_disjoint_rootCoreSolid` | 同上 | 外郭立体は相手の芯の立体と交わらない |
| `helicalSolid_section` | `Extrusion/Helical.lean` | 高さ `z` の断面は 2D 歯廓を `k z` 回したもの |
| `helicalNoCoreOverlap_standard` | 同上 | **はすばにしても（ねじれ角によらず）領域レベルで非干渉** |
| `overlapRatio` / `overlapRatio_of_helixAngle` | `Extrusion/HelicalContact.lean` | 重なりかみあい率 `ε_β = r_b k b / p_b = b tan β / (π m)` |
| `exists_contact_of_one_le_totalContactRatio` | 同上 | **総かみあい率 `ε_γ = ε_α + ε_β ≥ 1` なら歯幅のどこかで必ず接触** |
| `contactPos_helical` | `Extrusion/ContactLine.lean` | 高さ `z` では接触点が作用線上を `r_b k z` 進む（重なりの根拠） |
| `baseRadius_mul_helixRate` | 同上 | 接触線の傾き（基礎円筒のねじれ角）は `tan β_b = cos α tan β` |
| `contactHeights_eq_Icc` | 同上 | 接触している高さの範囲は区間（接触線は作用平面を 1 回横切る） |
| `contactPos_eq_at_height` | 同上 | **同じねじれ角（逆手）なら、ある高さで接触していれば歯幅全体で同時に接触** |
| `helicalContactPoint_eq_at_height` | 同上 | 接触線上では両歯車の接触点が 3D の点として一致する |
| `contactPoint_eq_contactPoint₂` | `Meshing/ContactInterval.lean` | 接触位置が一致すれば両歯車の接触点は同一の点 |
| `helicalOutlineSolid_disjoint_helicalRootCoreSolid` | `Extrusion/Helical.lean` | はすばの外郭立体も相手の芯と交わらない |
| `hausdorffDist_surface_le` | `Extrusion/Hausdorff3D.lean` | **押し出し曲面の Hausdorff 距離は 2D の公差以下** |
| `within_tolerance_hausdorffDist_surface_le` | 同上 | 公差 `L` の歯車は歯面（3D 曲面）としても `L` 以内 |
| `exists_contact_gear20_helical` | `Theorems/ExtrusionMesh.lean` | 具体例（`ε_α ≈ 1.56`, `ε_β ≈ 1.27`） |

### 3D の歯面（曲面としての定式化）

はすば歯面を `S(t, z) = (R(k z) γ(t), z)` と 2 変数の曲面として定義し、
接ベクトルと法線を微分から求める。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `hasDerivAt_helicalFlankSurface_t_zero` ほか | `Extrusion/HelicalSurface.lean` | `∂S/∂t = (R(k z) γ'(t), 0)`（3 成分） |
| `hasDerivAt_helicalFlankSurface_z_zero` ほか | 同上 | `∂S/∂z = (k · R(k z) γ(t)^⊥, 1)`（3 成分） |
| `inner_helicalFlankNormal_tangentT` / `_tangentZ` | 同上 | **法線 `n = (R(k z) n_inv(t), −k r_b)` は両接ベクトルと直交** |
| `inner_involuteNormalDir_perp_involutePoint` | 同上 | `⟪n_inv(t), γ(t)^⊥⟫ = r_b`（軸方向成分が `−k r_b` になる理由） |
| `norm_helicalFlankNormal` | 同上 | 法線の大きさは `√(1 + (k r_b)²)` |
| `helicalFlankNormal_axial` | 同上 | 軸方向成分は `−cos α tan β = −tan β_b` |
| `helicalFlankNormal_zero_rate` | 同上 | 平歯車では法線＝横断面の involute 法線（作用線の方向） |
| `rotate3D_helicalFlankNormal_eq` | 同上 | **3D の共役作用: 接触線上では固定座標系の法線が同一ベクトル**（作用平面が固定平面） |
| `rotate3D_helicalFlankNormal_lineOfAction` | 同上 | 接触時の法線の横断面成分は作用線の方向そのもの |

### 弧長

| 定理 | ファイル | 内容 |
|------|---------|------|
| `ParamCurve.arcLength` | `Basic/ArcLength.lean` | 弧長を全変動 `eVariationOn` で定義（微分可能性を仮定しない） |
| `edist_le_arcLength` | 同上 | 弦は弧より短い |
| `arcLength_split` | 同上 | 弧長は分割に対して加法的 |
| `norm_involuteVelocity` | `Geometry/InvoluteArcLength.lean` | involute の速さは `r_b \|t\|`（巻き出した糸の長さ） |
| `involute_arcLength` | 同上 | **involute の弧長は `r_b T² / 2`** |

### 公差モデル

| 定理 | ファイル | 内容 |
|------|---------|------|
| `dist_involutePoint_involuteParamAtRadius` | `Geometry/InvoluteRadius.lean` | involute と半径 `r` の円の交点は `t = √((r/r_b)²-1)`（存在） |
| `involuteParam_unique` | 同上 | 交点のパラメータは一意（距離が `t` について狭義単調増加） |
| `involuteParamAtRadius_pitchRadius` | 同上 | **ピッチ円との交点は `t = tan α`**（圧力角の幾何的意味） |
| `involutePoint_eq_circularArcPoint_polar` | `Geometry/InvoluteRadius.lean` | involute の極形式（極角 `φ(t) = t - arctan t`） |
| `dist_rightFlank_pitchParam` / `dist_leftFlank_pitchParam` | `Geometry/PitchCrossing.lean` | 左右フランクがピッチ円と交わるパラメータ |
| `rightFlank_pitchPoint` / `leftFlank_pitchPoint` | 同上 | その点の極角は `±(π/(2z) + 2x tanα/z)` |
| `measuredToothThickness_at_pitch` | 同上 | **ピッチ円上の歯厚は設計値 `m(π/2 + 2x tan α)` に一致**（標準歯なら `π m / 2`） |
| `arc_le_of_dist_le` | `Tolerance/ToothThickness.lean` | 同一円周上の 2 点の距離が `L` 以内なら弧長は `(π/2) L` 以下（Jordan の不等式） |
| `mul_div_le_sin` | 同上 | 区間を狭めた Jordan の不等式 `(sin a / a) u ≤ sin u`（`sin` の凹性） |
| `arc_le_of_dist_le_of_le_radius` | 同上 | **弦が半径以下なら弧長は `(π/3) L` 以下**（`π/2` から 1.5 倍の改善） |
| `measuredToothThickness_deviation_le_of_le_radius` | 同上 | 同、歯厚の偏差は `(2π/3) L` 以下 |
| `measuredToothThickness_deviation_le` | 同上 | **実測歯厚の偏差は `π L` 以下**（`curveToothThicknessBudget` の幾何的裏付け） |
| `exists_circularArcPoint_near` | `Tolerance/MeasuredToothThickness.lean` | 円周上の点は基準角から `π` 以内の極形式で表せる |
| `measuredToothThickness_within_tolerance` | 同上 | **実測歯厚は設計値 `m(π/2 + 2x tan α)` から `π L_profile` 以内** |
| `measuredToothThickness_within_tolerance_actual` | 同上 | 同、基準を実歯車 `g'` の設計歯厚に取った版 |
| `circumferentialBacklash` | `Tolerance/Backlash.lean` | ピッチ円上のバックラッシュ `j = π m − s₁ − s₂` |
| `circumferentialBacklash_nominal` | 同上 | ノミナル歯厚どうしならバックラッシュは 0（だから歯厚減少 `Δs` が要る） |
| `backlashAt` | `Tolerance/BacklashGuarantee.lean` | 中心距離 `a` でのバックラッシュ `j = πm − s₁ − s₂ + 2(a−a₀)tan α` |
| `le_backlashAt` | 同上 | 保証されるバックラッシュの下界 `Δs₁+Δs₂ − (B₁+B₂) + 2Δa tan α` |
| `backlash_nonneg_of_budget` | 同上 | **歯厚減少が誤差予算以上なら `j ≥ 0`（円周方向の主定理）** |
| `backlashAt_le` / `backlash_le_of_budget` | 同上 | 上界。ガタが出すぎないこと（`Δa_max` を使う） |
| `backlash_mem_of_budget` | 同上 | **両側 `j ∈ [j_min, j_max]`**（廃止された旧 JIS B 1703 の表と同じ形） |
| `involutePoint_at_pressureAngle` | `Tolerance/WorkingBacklash.lean` | involute 上で圧力角 `θ` になる点は半径 `r_b/cos θ`・極角 `inv θ` |
| `workingBacklash_eq` | 同上 | **中心距離 `a` でのバックラッシュを作用ピッチ円の幾何から導出**（`2Δa tanα` の厳密形） |
| `le_workingBacklash` / `workingBacklash_le` | 同上 | `inv α_w` を数値で挟めば上下界が出る（線形近似を使わない） |
| `involuteFunction_le_of_cos_le` | 同上 | `cos α_w` の界から `inv α_w` の界へ（`cos` の減少性と `inv` の単調性） |
| `le_workingBacklash_of_actual_flanks` | 同上 | **現物の歯形から厳密なバックラッシュの上下界まで** |
| `backlash_nonneg_of_profile_and_pitch_error` | 同上 | 同、予算を `π(L₁+L₂) + f_p₁ + f_p₂` に分けた版 |
| `backlash_nonneg_of_profile_and_pitch_error_tight` | 同上 | 同、`L ≤ r_p` を使って係数を `2π/3` に締めた版（実務で使う形） |
| `profileToleranceBudget` | 同上 | **円周方向の `L_max`**。`(Δs₁+Δs₂+2Δa tanα−f_p₁−f_p₂)/π` |
| `profileToleranceBudgetTight` | 同上 | 同、締めた版（1.5 倍） |
| `measuredToothThickness_within_tolerance_tight` | `Tolerance/MeasuredToothThickness.lean` | 実測歯厚は設計値から `(2π/3) L_profile` 以内（`L ≤ r_p` のとき） |
| `abs_circumferentialBacklash_le_of_pitchCrossings` | 同上 | **歯形公差 `L₁` / `L₂` のペアのバックラッシュは `π(L₁+L₂)` 以内**（左右で公差が違ってよい） |
| `dist2D_sq_circularArcPoint` | `Tolerance/PitchCrossingDeviation.lean` | 極形式での距離の分解 `dist² = (r₁−r₂)² + 4r₁r₂ sin²(Δθ/2)` |
| `abs_radius_sub_le_dist2D` / `chord_le_dist2D` | 同上 | 半径方向・円周方向のそれぞれのチャンネル |
| `rightFlank_pitchPoint_eq_of_within_tolerance` | 同上 | **公差内の実歯車のピッチ円交点はノミナルと一致する**（＝いまのモデルはピッチ円上の歯形誤差を表現できない） |
| `mul_abs_le_dist2D_rotate_involutePoint` | `Tolerance/Transversality.lean` | **同じ基円の involute は互いに距離 `r_b\|β\|` 以上離れている**（平行曲線） |
| `sub_sin_le_mul_one_sub_cos` / `sin_sub_mul_cos_le` | 同上 | 射影を評価する 1 変数の不等式（凸側・凹側） |
| `pitchCircle_shift_le_of_dist_le` | 同上 | **横断性の係数 `1/cos α` を証明**（線形近似なし） |
| `dist_pitchCrossing_le_of_dist_flank_le` | `Tolerance/PitchCrossingDeviation.lean` | 歯形の偏差 `L` から交点の移動量 `L/cos α` を出す（`hdR` の導出） |
| `ActualRightFlank` / `ActualLeftFlank` | `Tolerance/ActualFlank.lean` | **現物の歯面**（設計の歯面から `L` 以内にある連続曲線）。設計 `GearProfile` とは別の型 |
| `exists_pitchCrossing` | 同上 | 現物の歯面は必ずピッチ円と交わる（中間値の定理） |
| `dist_pitchCrossing_le_of_actual` | 同上 | 現物の交点は公称交点から `L / cos α` 以内 |
| `measuredToothThickness_within_tolerance_of_actual` | 同上 | **現物の歯形の偏差 `L` から実測歯厚の保証 `(2π/3)(L/cos α)` まで** |
| `measuredToothThickness_within_arc_tolerance_of_actual` | 同上 | 同、弧長のまま評価して `2(L/cos α)` に締めた版（弧→弦→弧の往復をしない） |
| `backlash_nonneg_of_actual_flanks` | 同上 | 同、バックラッシュが正であることまで |
| `PitchCrossingData` | 同上 | 現物の 1 歯のピッチ円交点のデータ一式（左右のフランクと交点の情報をまとめた構造） |
| `le_backlashAt_of_actual_flanks` / `backlashAt_le_of_actual_flanks` | 同上 | **現物の歯形の偏差 `L` からバックラッシュの上下界まで**（係数 `2 L / cos α`） |
| `ActualRightFlank.nominal` | 同上 | ノミナル歯形そのものが `L = 0` の現物（構造が空でないことの確認） |
| `transversalityFactor` | 同上 | 法線方向の偏差 → 円周方向のずれの倍率 `1/cos α` |
| `curveWithinTolerance_hausdorff` | `Tolerance/Hausdorff.lean` | パラメータごとの公差 ⇒ Hausdorff 公差 |
| `hausdorffDist_image_le` | 同上 | `Metric.hausdorffDist` による上界 |
| `curveHausdorffWithinTolerance_congr_image` | 同上 | 再パラメータ化に対する不変性 |

### 転位歯車（高さ転位: `x₁ + x₂ = 0`）

| 定理 | ファイル | 内容 |
|------|---------|------|
| `nominal_noRadialInterference_withProfileShift` | `Theorems/ProfileShiftMesh.lean` | 高さ転位ペアも標準中心距離で噛み合う |
| `L_max_withProfileShift` | 同上 | 転位しても `L_max = m/4` |
| `addendumRadius_withProfileShift` | `Geometry/GearProfile.lean` | 転位で歯頂円半径が `m x` 増える |

### 転位歯車（角度転位: `x₁ + x₂ ≠ 0`）

中心距離が `a₀` から作用中心距離 `a_w = a₀ cos α / cos α_w` に広がるため、
歯末のたけ減少係数 `Δy = (x₁ + x₂) - (a_w - a₀)/m` の分だけ歯先を詰める。

| 定理 | ファイル | 内容 |
|------|---------|------|
| `strictMonoOn_involuteFunction` | `Geometry/InvoluteFunction.lean` | `inv α = tan α - α` は `[0, π/2)` で狭義単調増加 |
| `exists_workingPressureAngle` | 同上 | 作用圧力角の存在（中間値の定理） |
| `workingPressureAngle_unique` | 同上 | 一意性（単調性から） |
| `workingCenterDistance_eq_standard` | 同上 | 転位量の和が 0 なら `a_w = a₀` |
| `standardCenterDistance_le_workingCenterDistance` | 同上 | 正の転位和は中心距離を広げる |
| `radialGap_shifted` | `Theorems/AngleShiftMesh.lean` | **頂隙は転位量によらず `0.25 m`** |
| `meshes_shifted` | 同上 | 作用中心距離で噛み合う |
| `noTipInterference_working_iff` | 同上 | 作用中心距離では従来の和の条件が `y ≤ 1/2` と同値。角度転位で `MeshesAt` が要る理由 |
| `noCoreOverlap_shifted` | 同上 | 作用中心距離での領域レベル非干渉 |
| `fullGearOutline_disjoint_rootCore_shifted` | 同上 | 外郭と相手の芯が交わらない |
| `shiftedPair_withAddendumShortening` | 同上 | 標準の歯先詰めで整合したペアを構成 |
| `workingPitchRadius_add` | 同上 | 作用ピッチ円は作用中心距離で外接 |
| `angularVelocityRatio_of_rollingContactWorking` | 同上 | 伝達比は歯数比のまま |
| `exists_workingPressureAngle_x03` | 同上 `Example` | 20×40 に `x = 0.3` ずつ与えた具体例の作用圧力角が `[0, π/6]` に存在 |
| `strictMonoOn_involuteFunction` | `Geometry/InvoluteFunction.lean` | `inv α = tan α - α` は `[0, π/2)` で狭義単調増加 |
| `exists_workingPressureAngle` | 同上 | 作用圧力角の存在（中間値の定理）と一意性 |
| `workingCenterDistance_eq_standard` | 同上 | 転位量の和が 0 なら作用中心距離 = 標準中心距離 |
| `standardCenterDistance_le_workingCenterDistance` | 同上 | 正の転位和は中心距離を広げる |

## 任意パラメータの歯車

`Theorems/StandardGearMesh.lean` の `mkStandard` セクションでは、設計パラメータ
`(m, z, α)` を変数のまま扱う。`z ≥ 17`、`cos α ≥ 3/4` を満たせば以下が成り立つ。

| 定理 | 内容 |
|------|------|
| `nominal_noRadialInterference_mkStandard` | 標準中心距離で噛み合う |
| `L_max_mkStandard` | `L_max = m/4` |
| `correctTransmission_mkStandard` | 伝達比 `z₂ : z₁` |
| `kinematicTransmission_mkStandard` | すべりなしから伝達比を導出 |
| `closedToothHypotheses_mkStandard` | 閉曲線歯廓の仮定 |
| `fullGearOutline_domain_mkStandard` | 全歯外郭のパラメータ域 `[0, z]` |

### 数値評価から定理へつなぐ橋（`Theorems/NumericBridge.lean`）

`gearcad` / `GearDsl` は、与えられたパラメータについて `π`・`sin α`・`cos α`・
`t_max`・`√(r_a²−r_b²)`・`p_b` の上下界を Float で組み立て、**外側に丸めて** Lean に
渡す。橋渡し補題はその上下界だけを仮定に取るので、生成される証明は数値の不等式を
`norm_num` / `nlinarith` で潰すだけになる。

| 補題 | 内容 |
|------|------|
| `involuteTMax_le_of_sq_le` / `le_involuteTMax_of_le_sq` | `r_a² ≤ (T²+1) r_b²` から `t_max ≤ T`（逆向きも） |
| `le_toothHalfAngle_of_bounds` | `π ≥ P`, `sin α ≥ S`, `cos α ≤ C`, `α ≤ A`、転位項の下界から半歯角 `ψ` の下界 |
| `toothTipNotPointed_of_bounds` | `t_max ≤ T`, `B ≤ ψ`, `T³/3 < B` から **歯先が尖らない** |
| `toothTipNotPointed_of_bounds_septic` | 同、`φ` の単調性と 7 次評価で（`t_max ≲ 1.18` ではこちらが鋭い） |
| `toothHalfAngle_le_of_bounds` | 同じ上下界から半歯角 `ψ` の**上界** |
| `not_toothTipNotPointed_of_bounds` / `_tangent` | `B ≤ φ(T) ≤ φ(t_max)` かつ `ψ ≤ B` から **歯先が尖ることを証明**（`✘` にも根拠がつく） |
| `profileShiftAngle_le_of_nonneg` / `_of_nonpos` | 転位項 `2x tanα/z` の上界 |
| `le_tan_of_angle_bounds` / `le_tan_of_bounds` / `tan_le_of_bounds` | `sin`・`cos` の上下界から `tan θ` の上下界 |
| `le_profileShiftAngle_of_nonneg` / `_of_nonpos` | 転位項 `2x tanα/z` の下界（`x` の符号で使う `tan` の界が変わる） |
| `noUndercut_of_bounds` | `2(1 − x) ≤ z S²` から **切下げなし**（転位込み） |
| `le_of_involuteFunction_le` / `le_workingPressureAngle` | `inv` の単調性で作用圧力角を下から挟む |
| `workingCenterDistance_le_of_bounds` / `le_workingCenterDistance_of_bounds` | `cos α_w` の上下界から作用中心距離 `a_w` の上下界 |
| `addendumRadius_withAddendumShortening` | `Δy` を施した歯車の歯先円半径 `r_p + m(1+x) − mΣx + (a_w − a₀)` |
| `one_le_contactRatio_of_bounds'` | 中心距離が閉じた式で書けないとき用のかみあい率判定 |
| `approachLength_le_of_sq_le` / `le_basePitch_of_bounds` / `contactRatio_lt_one_of_bounds` | 逆向き（**かみあい率 < 1 = 接触が途切れる**）の証明 |
| `toothTipNotPointed_of_bounds_chord` / `_invtan` | `arctan` の弦・`1/T` の接線による鋭い判定（`t_max ≈ 1` で効く） |
| `sin_le_sin_of_le_of_le_pi_div_two` | `sin` の単調性で `sin α_w ≤ sin β` |

### どこまで判定できるか（網羅テスト）

`m ∈ {1, 2}`、`z₁ ∈ {10, 13, 17, 20, 25, 40, 80}`、`z₂ ∈ {17, 40, 100}`、
`α ∈ {14.5°, 20°, 25°, 30°, 35°}`、`(x₁, x₂) ∈ {(0,0), (±0.3, ∓0.3), (0.3, 0.3),
(0.6, 0), (−0.4, −0.2), (0.8, 0.8)}` の **2835 通り**を掃いて、各設計で出る
証明義務のうち Lean につながっていないものを数えると **15 件**。

内訳はどちらも「数値では決まらない」境界:

* 9 件は `z = 8`, `α = 30°`。切下げ限界が `2/sin²30° = 8` ちょうどで、
  `z = 8` は**等号**。上下から挟む方法では原理的に決まらない。
* 6 件は歯先歯厚が 0.0003〜0.0014 mm しかないナイフエッジ同然の設計。

どちらも判定できない旨と評価の余裕（`φ(t_max) ≤ …, ψ ≥ …`）を表示する。
**この 15 件では総合判定も通らない**（`Lean 未検証 N 件` になる）。Float の
符号判定だけで「かみ合う」と言わないのは、境界に近いときこそ Float の誤差が
離散的な結論に化けるため——`ψ_a > 0` の判定はまさにその形をしている。
| `le_approachLength_of_le_sq` | `A² ≤ r_a² − r_b²` から `A ≤ √(r_a²−r_b²)` |
| `basePitch_le_of_bounds` | `π ≤ Q`, `cos α ≤ C` から `p_b ≤ Q m C` |
| `one_le_contactRatio_of_bounds` | 上の 3 つを合わせて **かみあい率 `ε ≥ 1`** |

丸めが足りなければ Lean 側の `norm_num` が失敗して `⚠` になるだけで、成り立たない
命題が `✔` になることはない。

### 三角関数の多項式評価（`Geometry/TrigBounds.lean`）

上下界の鋭さはそのまま「どこまでの設計を判定できるか」に効く。Mathlib にあるのは
`1 − x²/2 ≤ cos x`、`x − x³/6 ≤ sin x`、それに `|x| ≤ 1` が要る 4 次・5 次の
誤差評価まで。ここでは **次数を 1 つずつ上げる** 形で、`|x| ≤ 1` の制約なしの
評価を積み上げている。

| 補題 | 内容 |
|------|------|
| `cos_le_quartic` | `cos x ≤ 1 − x²/2 + x⁴/24`（導関数が `sin x − (x − x³/6) ≥ 0`） |
| `sin_le_quintic` | `sin x ≤ x − x³/6 + x⁵/120`（導関数が `cos_le_quartic` の差） |
| `cos_ge_sextic` | `cos x ≥ 1 − x²/2 + x⁴/24 − x⁶/720`（導関数が `sin_le_quintic` の差） |
| `sin_ge_septic` | `sin x ≥ x − x³/6 + x⁵/120 − x⁷/5040` |
| `cos_le_octic` | `cos x ≤ 1 − x²/2 + x⁴/24 − x⁶/720 + x⁸/40320` |
| `arctan_le_tangent_at_one` | `arctan t ≤ π/4 + (t−1)/2`（`[0,∞)` での凹性） |
| `mul_pi_div_four_le_arctan` | `arctan t ≥ (π/4) t`（`0 ≤ t ≤ 1`、凹性の弦） |
| `arctan_ge_inv_tangent` | `arctan U ≥ π/4 + (1−1/U)/2`（`arctan U = π/2 − arctan(1/U)` から。`U ≈ 1` で一桁鋭い） |
| `arctan_eq_pi_div_four_add` | `arctan T = π/4 + arctan((T−1)/(T+1))`（加法定理）。`w = (T−1)/(T+1)` が小さいので `arctan w` を 1 次で切っても誤差 `\|w\|³/3` |

`α = 20°` ならこれで `sin`・`cos`・`tan` が小数 6 桁まで（上下の差が `10⁻⁶` 程度）
詰まる。おかげで「歯先が尖る」側（`✘`）も、`α = 40°`, `z = 17` のような境界例で
証明できる。

## 具体例

テストケース: `m = 2`, `α = π/9`（≈20°）。`Example` 名前空間に `gear20`（`z = 20`）、
`gear40`（`z = 40`）、`gear20_offset`（半径偏差付き）、`gear20_shift` / `gear40_shift`
（転位 `x = ±0.3`）を用意し、噛み合い・公差・伝達比・閉曲線歯廓・領域分離を証明している。

代表例:

| 定理 | 内容 |
|------|------|
| `nominal_noRadialInterference_gear20_gear40` | 20×40 歯、中心距離 60 mm |
| `L_max_gear20` | 臨界公差 `L_max = 0.5` mm |
| `tolerance_implies_mesh_gear20_gear40` | 公差 0.1 mm で噛み合い |
| `correctTransmission_gear20_gear40` | 伝達比 2:1 |
| `angularVelocityRatio_gear20_gear40_kinematic` | すべりなしから 2:1 を導出 |
| `closedTooth_is_closed_gear20` | 1 歯分閉曲線 `γ 4 = γ 0` |
| `closedTooth_norm_ge_gear20` | 歯廓は `17.5 ≤ ‖p‖ ≤ 22` mm に収まる |
| `fullGearOutline_disjoint_rootCore_gear20_gear40` | 外郭と相手の芯が交わらない |
| `radialGap_gear20_gear40` | 頂隙 0.5 mm |
| `nominal_noRadialInterference_gear20_shift` | 高さ転位ペア（`x = ±0.3`）の噛み合い |
| `contactInterval_gear20_gear40` | かみあい区間 = 作用線が両歯先円で切り取る線分 |
| `contactPoint_tip_gear20` | 接触区間の上端は歯廓の歯先、歯先円 `r_a = 22` mm 上 |
| `toothTipNotPointed_gear20` | 歯先が尖らない（歯先円上の歯厚が正） |
| `measuredToothThickness_gear20_within_tolerance` | 実測歯厚は公称値の `π · 0.1` 近傍 |
| `backlash_gear20_gear40_le` | バックラッシュは `2 π · 0.1` mm 以内 |

## 設計上の簡略化

| 仮定 | 内容 |
|------|------|
| 歯切り量 | 標準歯・高さ転位・角度転位に対応。角度転位では作用圧力角を仮定として受け取る（involute 関数の逆解は閉じた式で書けない） |
| 形状誤差 | 法線方向偏差 + 歯頂/歯底オフセット |
| 非干渉 | 各方向の頂隙が非負（`NoRadialInterference`）、歯頂包絡と相手の芯の分離（`noCoreOverlap`）、切下げ限界（`NoUndercut`）と歯元干渉（`NoFilletInterference`） |
| 噛み合い | 中心距離 + 非干渉 |
| 接触 | ピッチ円外接 + 共役ペア（簡略版）。かみあい率の区間モデルは involute の幾何から導出済み（接触点が回転角に比例して動くこと、区間の端が歯先円と作用線の交点であること） |
| 伝達 | すべりなし条件から角速度比を導出。接触点は作用線上の位置として追跡できる（`contactPos`、はすばでは接触線） |
| 歯元形状 | `closedToothCurve` は半径線分＋歯底アークの近似版、`closedToothFilletCurve` は実際のトロコイドを歯元に据えた版（両方を用意。既存の定理は近似版の上に積んである） |

## ソースの読み方

1. 全体像: [gear_mesh_2d_prototype.md](gear_mesh_2d_prototype.md)
2. 定理から入る: `Theorems/NominalMesh.lean` → `ToleranceMesh.lean` → `StandardGearMesh.lean`
3. 定義を追う: `Geometry/GearProfile.lean` → `Geometry/ClosedTooth.lean` → `Tolerance/Deviation.lean` → `Meshing/NoRadialInterference.lean`
4. 幾何の裏付け: `Geometry/OutlineBounds.lean` → `Meshing/Region.lean`

## 依存

- Lean 4 (`leanprover/lean4:v4.34.0-rc2`)
- [Mathlib4](https://github.com/leanprover-community/mathlib4) (`v4.34.0-rc2`)

## ライセンス

Apache License 2.0（[LICENSE](LICENSE)）。
