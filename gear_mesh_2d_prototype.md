# 2D 歯車噛み合い証明プロトタイプ（Lean 4）

## 実装ステータス（2026-09）

**プロトタイプの成功基準は達成済み。当初「今後の拡張」に挙げた 5 項目に加え、
残課題（接触区間の端点・実測歯厚・歯先の尖り）、ラック創成と切下げ、
ラック／内歯車／遊星歯車、3D 押し出しとはすば歯車まで対応した。**
`lake build` が通り、すべての定理が `sorry` / 独自公理なし。

| フェーズ | 状態 | 主な成果物 |
|---------|------|-----------|
| Phase 0 | 完了 | `Basic/Real.lean`, `Basic/Curve2D.lean` |
| Phase 1 | 完了 | `Involute.lean`, `GearProfile.lean`, `nominal_meshes` |
| Phase 2 | 完了 | `Deviation.lean`, `Clearance.lean`, `tolerance_implies_mesh` |
| Phase 3 | 完了（簡略版） | `Contact.lean`, `Transmission.lean`, `tolerance_preserves_transmission` |
| 閉曲線歯廓 | 完了 | `CircularArc.lean`, `ClosedTooth.lean`, `closedTooth_is_closed`, `fullGearOutlineCurve` |
| 拡張 1 干渉判定 | 完了 | `OutlineBounds.lean`, `Region.lean`, `fullGearOutline_disjoint_rootCore` |
| 拡張 2 公差モデル | 完了 | `Hausdorff.lean`, `hausdorffDist_image_le` |
| 拡張 3 剛体運動 | 完了 | `Kinematics.lean`, `angularVelocityRatio_of_rollingContact` |
| 拡張 4 歯切り量 | 完了（転位量の和が 0） | `profileShift`, `ProfileShiftMesh.lean` |
| 拡張 5 一般定理 | 完了 | `StandardGearMesh.lean`, `L_max_standard` |
| 公差の 2 チャンネル分離 | 完了 | `within_tolerance g' g L_radial L_profile`（半径方向と歯形を別の量にした） |
| 横断性 `1/cos α` | 完了 | `Transversality.lean`, `pitchCircle_shift_le_of_dist_le`（involute の平行曲線性から導出） |
| 設計と現物の分離 | 完了 | `ActualFlank.lean`, `ActualRightFlank` / `exists_pitchCrossing`（現物は `GearProfile` ではなく曲線） |
| バックラッシュ | 完了（両側） | `BacklashGuarantee.lean`, `backlash_mem_of_budget` |
| JIS 精度等級 | 完了 | `GearCad/Jis.lean`（B 1702-1 の式から `L_profile` と `F_p` を引く） |
| 中心距離の厳密形 | 完了 | `WorkingBacklash.lean`, `workingBacklash_eq`（`2Δa tanα` を作用ピッチ円の幾何から導出） |

なお残る限界は [今後の拡張](#今後の拡張) を参照。

## 目的

歯車を **設計** し、その設計が本当に噛み合うことを Lean 4 の定理で確かめる。
数値計算で「たぶん大丈夫」と言うのではなく、噛み合いの条件をひとつずつ実数上の
定理に落とし、**設計パラメータから証明義務を生成してその場で Lean にかける**。

保証するのは次の 3 つで、いずれも「工程の誤差がこの範囲なら」という条件つきの主張。

| 何を | 条件 | 主な定理 |
|---|---|---|
| 歯どうしが干渉しない | 半径方向の公差 `L_radial ≤ L_max = m/4` | `tolerance_implies_mesh` |
| 伝達比が設計どおりで接触が途切れない | 同上とかみあい率 `ε ≥ 1` | `tolerance_preserves_transmission` / `one_le_contactRatio_of_bounds` |
| バックラッシュが `[j_min, j_max]` に入る | 歯形公差 `L_profile`・中心距離の誤差 `Δa`・累積ピッチ誤差 `F_p` | `backlash_mem_of_budget` / `le_backlashAt_of_actual_flanks` |

### 当初の想定から変わったこと

**公差は 1 本ではなかった。**「加工公差が `L` 以内なら噛み合う」と書き出したが、
半径方向（歯先・歯底の位置 → 歯頂干渉）と歯形（曲線の形 → 歯厚 → バックラッシュ）は
効き方も桁も違う。`m = 2`、歯厚減少 `0.05` mm/歯車 の例で前者の上限は `0.5` mm、
後者は `0.047` mm ——**10 倍違う**。1 本の `L` にまとめていたのは、
厳しい方の制約を緩い方で隠す形になっていた。

**現物は「壊れた設計」ではなかった。**実形状を `GearProfile`（モジュール・歯数・
圧力角・転位係数を持つ構造）で表していたが、**現物にモジュールや転位係数は存在しない**。
いまは設計（`GearProfile`）と現物（`ActualRightFlank` ＝「設計の歯面から `L` 以内に
ある連続曲線」）を別の型にしてある。加工法に依存しないので、CNC で削っても
FDM で刷っても同じモデルで扱える。

**「工作機械の加工公差」は 3 つに分かれた。**歯形の精度は JIS B 1702-1 の精度等級から
式で引ける（単体歯車の性質）。中心距離の誤差は組立側（ハウジングの穴間公差）。
歯厚減少 `Δs` は規格ではなく**設計判断**である（バックラッシュの規格 JIS B 1703 は
1999 年に廃止され、現行の代替がない）。

**3D は「最終的に」ではなく、もう一部ある。**押し出し立体の非干渉、はすば歯車、
重なりかみあい率、3D 歯面の法線と共役作用まで `Extrusion/` にある。ただし主要な
議論は 2D のままで、3D はその持ち上げという位置づけ。

**「プロトタイプ」ではなくなった。**このファイル名は当初のもの。いまは CLI
（`gearcad`）、Lean 上の DSL（`gear` / `process` / `#mesh`）、独自エディタ用の
常駐サーバ、JIS 等級からの公差引き込みまで含む。

## スコープ

### 含めるもの

- 2D 平面内の歯車 1 対（外歯車・内歯車・ラック・遊星）
- involute 歯形による歯廓の数学的定義（歯元トロコイド込み）
- **設計**（`GearProfile`）・**工程**（`ProcessSpec`）・**現物**（`ActualRightFlank`）の区別
- 公差の 2 チャンネル（半径方向 `L_radial` と歯形 `L_profile`）
- 噛み合い・伝達比・かみあい率・歯先の尖り・切下げ・バックラッシュの各条件と、
  公差からそれらを導く定理
- 設計パラメータから証明義務を生成し、Lean にかけて結果を出す経路

### 含めないもの

- CAD カーネル相当の B-rep
- 材料変形・摩耗・熱膨張（旧 JIS B 1703 の括弧付きの値が扱っていた領域）
- 動的な振動・騒音・効率
- 工作機械の具体的な加工経路（CAM）の検証
- 歯面の潤滑・面圧・寿命

### 円周方向でまだ仮定なもの

| 量 | 状態 |
|---|---|
| 歯形公差 → 歯厚（`2 L / cos α`） | **定理**（現物の曲線から歯厚まで繋がっている） |
| 累積ピッチ誤差 `F_p` | **仮定**（フランク 1 枚のモデルには現れない量） |
| 中心距離 `2 Δa tan α` | **導出済み**（`WorkingBacklash.lean`）。厳密形は `2 a (inv α_w − inv α)` で、これはその一次近似。パイプラインはまだ一次近似を使っている |
| 歯厚減少 `Δs` | **設計判断**（規範的な出典が存在しない） |

## なぜ 2D から始めるか

| 2D で扱えること | 3D への拡張 |
|---|---|
| involute 曲線の幾何 | 軸方向への押し出し |
| ピッチ円・中心距離 | ねじれ角・面すくい |
| 歯頂・歯底干渉 | 歯端面の 3D 接触 |
| 公差を距離関数の上界で表現 | 曲面間距離への一般化 |

2D では曲線と点の距離だけで主要な議論が完結するため、Lean の形式化コストを抑えつつ、「公差 → 噛み合い」の証明パターンを確立できる。

## 数学モデル

### 座標系

- 2D ユークリッド平面 `ℝ²`
- 各歯車は基準姿勢（原点・回転角 0）で定義し、剛体変換 `SE(2)` で配置する
- 回転は時刻パラメータ `θ` を持つ（噛み合いは回転に対する不変性を後段で扱う）

### 歯車の設計パラメータ

```
module m          -- モジュール [mm]
teeth z           -- 歯数
pressure_angle α  -- 圧力角 [rad]
profile_shift x   -- 歯切り量係数（既定値 0）
```

導出量:

- ピッチ半径: `r_p = m * z / 2`
- 基円半径: `r_b = r_p * cos(α)`
- 歯頂円半径: `r_a = r_p + m (1 + x) + δ_a`
- 歯底円半径: `r_d = r_p - m (1.25 - x) + δ_d`

歯高 `r_a - r_d = 2.25 m + δ_a - δ_d` は `x` に依存しない。

### involute 歯廓

基円からの involute 曲線をパラメータ `t` で表す:

```
γ(t) = r_b * (cos(t) + t * sin(t), sin(t) - t * cos(t))
```

1 歯分の歯廓は、involute 区間と歯頂円・歯底円で切り詰めた閉曲線として定義する。歯車全体は `z` 個の歯を回転対称に並べた曲線族とする。

> **実装メモ:** 基円上の半歯角は `ψ = π/(2z) + inv α` とし、フランクの極角を
> `ψ - φ(t)`（`φ(t) = t - arctan t` は involute の極角）に置く。こうすると歯は
> 歯先へ向かって細くなり、ピッチ円（`t = tan α`、`φ = inv α`）での半歯角が
> `π/(2z)`、歯厚が標準値 `π m / 2` になる（`measuredToothThickness_at_pitch`）。
> 歯先が尖らないための条件 `ψ > φ(t_max)` は `ToothTip.lean` で扱う。歯先の
> 半歯角 `ψ_a = ψ - φ(t_max)` を定義し、判定式が古典的な
> `inv α_a - inv α < π/(2z)` と同値であることを示したうえで、十分条件
> `t_max³/3 < ψ`（`arctan t ≥ t - t³/3` による）で `gear20`・`gear40` の
> 歯先が尖らないことを証明した（`toothTipNotPointed_gear20` / `_gear40`）。
>
> 歯元を実際のトロコイドにした版は `ClosedToothFillet.lean`（`closedToothFilletCurve`）。
> フォーム点で involute とつながることを含めて閉性・C⁰ 連続・半径範囲を証明済み。
>
> `ClosedTooth.lean` で 1 歯分の閉曲線（右フランク → 歯頂アーク → 左フランク → 歯底溝アーク）と `z` 歯の回転対称外郭 `fullGearOutlineCurve` を定義。`closedTooth_is_closed` で `γ 0 = γ 4` を証明済み。区間接続点での C⁰ 連続も `ClosedToothHypotheses` の下で証明済み。具体例 `gear20`・`gear40` では仮定パラメータなしで全接続点の C⁰ を示せる。

### 公差モデル

ノミナル歯廓 `Γ_nom` と実歯廓 `Γ_act` に対し:

```
within_tolerance(Γ_act, Γ_nom, L) :=
  ∀ p ∈ domain, dist(Γ_act(p), Γ_nom(p)) ≤ L
```

プロトタイプでは **形状誤差を法線方向の偏差の上界** として近似する簡略モデルを基本とする。

> **実装メモ:** `Tolerance/Hausdorff.lean` で像集合どうしの Hausdorff 距離による
> 公差 `curveHausdorffWithinTolerance` を定義し、パラメータごとの公差がその十分条件で
> あること（`curveWithinTolerance_hausdorff`）と、Mathlib の `Metric.hausdorffDist` に
> よる上界（`hausdorffDist_image_le`）を証明した。Hausdorff 型は再パラメータ化に対して
> 不変（`curveHausdorffWithinTolerance_congr_image`）で、この点がパラメータごとの
> 公差にはない利点になる。

### 噛み合い条件（第一段階）

以下を `Meshes` 述語として定義する。プロトタイプでは段階的に証明する。

1. **中心距離条件**  
   実中心距離 `a` が許容範囲 `[a_min, a_max]` 内にある。

2. **非干渉条件**  
   一方の歯の歯頂が、他方の歯根に食い込まない（外側境界同士が交差しない）。
   現在の `Meshes` はこれを **各方向の頂隙** `a - (r_a + r_d) ≥ 0` として定義する。

3. **接触条件（弱い版）**  
   ピッチ円上で速度が一致する方向に接触点が存在する（共役曲線の条件の簡略版）。

4. **伝達比条件**  
   歯数比 `z₁ : z₂` に従い、角速度比が一定である（剛体回転モデル上）。

プロトタイプの **マイルストーン 1** では (1) と (2) のみを対象とする。

> **実装メモ:** Phase 3 として (3)(4) も簡略モデルで実装済み（`pitchPointContact`, `correctTransmission`）。
>
> 非干渉 (2) は `Meshing/Region.lean` で **領域レベル** に強化した。歯車を点集合として
> 扱い、歯頂円板 `tipEnvelope` と歯底円板 `rootCore` の disjointness を証明する。
> `Geometry/OutlineBounds.lean` で構成した歯廓が実際に歯頂円の内側に収まること
> （`closedTooth_norm_le`）を示しているので、`fullGearOutline_disjoint_rootCore` は
> 「一方の歯車の外郭が他方の材料に食い込まない」という幾何的主張になっている。
> 標準歯ペアではこの隙間がちょうど頂隙 `c = 0.25 m`。歯面どうしの接触判定
> （回転に伴う歯の噛み合わせ）は引き続き未対応。
>
> 伝達 (4) は `Meshing/Kinematics.lean` で SE(2) 回転の微分から導出した。
> 角速度比を歯数比として定義するのではなく、ピッチ点でのすべりなし条件
> `rollingContact` から `|ω₁|/|ω₂| = z₂/z₁` を導く。

## Lean 4 プロジェクト構成（実装）

```
lean2d/
├── lakefile.toml
├── lean-toolchain
├── GearMesh2D.lean
├── GearMesh2D/
│   ├── Basic/
│   │   ├── Real.lean              -- 距離、mkPoint、norm 補題
│   │   ├── Curve2D.lean           -- ParamCurve、curveWithinTolerance
│   │   └── ArcLength.lean         -- 弧長（全変動）
│   ├── Geometry/
│   │   ├── Involute.lean          -- involute 曲線
│   │   ├── InvoluteFunction.lean  -- inv α = tan α - α、作用圧力角・作用中心距離
│   │   ├── InvoluteArcLength.lean -- involute の速さと弧長 r_b T²/2
│   │   ├── InvoluteNormal.lean    -- 法線が基円に接すること
│   │   ├── InvoluteRadius.lean    -- 同心円との交点（存在・一意性・t = tan α）
│   │   ├── PitchCrossing.lean     -- 歯廓パラメータでのピッチ円交点
│   │   ├── ToothTip.lean          -- 歯先の半歯角、歯先が尖らない条件
│   │   ├── RackGeneration.lean    -- ラック創成（創成定理）、切下げ限界、トロコイド
│   │   ├── Fillet.lean            -- 歯元トロコイド弧（フォーム点での接続）
│   │   ├── ClosedToothFillet.lean -- 歯元トロコイド付きの閉曲線歯廓
│   │   ├── GearProfile.lean       -- GearProfile 構造体、転位、involuteTMax の一般評価
│   │   ├── CircularArc.lean       -- 円弧区間
│   │   ├── ClosedTooth.lean       -- 閉曲線 1 歯分・全歯外郭・C⁰ 連続
│   │   ├── OutlineBounds.lean     -- 歯廓の半径範囲（r_d ≤ ‖γ‖ ≤ r_a）
│   │   └── Transform.lean         -- SE(2) 剛体変換
│   ├── Tolerance/
│   │   ├── Deviation.lean         -- within_tolerance、actualCenterDistance
│   │   ├── Hausdorff.lean         -- Hausdorff 距離による公差
│   │   ├── ToothThickness.lean    -- ピッチ円上の実測歯厚の偏差
│   │   ├── MeasuredToothThickness.lean -- 実測歯厚の公差定理（極形式の存在）
│   │   ├── Backlash.lean          -- ピッチ円上のバックラッシュと公差からの上界
│   │   └── Clearance.lean         -- クリアランス保存 ↔ h_couple
│   ├── Extrusion/
│   │   ├── Point3D.lean           -- 3D 点・押し出し・押し出し曲面の公差
│   │   ├── Solid.lean             -- 押し出し立体、3D 非干渉 ⟺ 2D 非干渉
│   │   ├── Helical.lean           -- はすば立体、ねじっても非干渉
│   │   ├── HelicalContact.lean    -- 重なりかみあい率、総かみあい率
│   │   ├── Hausdorff3D.lean       -- 押し出し曲面の Hausdorff 公差
│   │   ├── ContactLine.lean       -- はすばの接触線、基礎円筒のねじれ角
│   │   └── HelicalSurface.lean    -- 3D 歯面（接ベクトル・法線・共役作用）
│   ├── Meshing/
│   │   ├── CenterDistance.lean
│   │   ├── Interference.lean      -- radialGap、L_max、旧 noTipInterference
│   │   ├── Meshes.lean            -- Meshes（各方向の頂隙）、standard_design
│   │   ├── Region.lean            -- rootCore / tipEnvelope、領域レベルの非干渉
│   │   ├── Contact.lean           -- pitchPointContact（Phase 3）
│   │   ├── LineOfAction.lean      -- 作用線・接触点・共通法線
│   │   ├── ContactInterval.lean   -- 接触区間の端＝歯先円と作用線の交点
│   │   ├── FilletInterference.lean -- トロコイド干渉（フォーム円と接触区間）
│   │   ├── UndercutRemoval.lean   -- 切下げが実際に歯面を削ることの証明
│   │   ├── RackMesh.lean          -- ラックとピニオンのかみ合い
│   │   ├── InternalMesh.lean      -- 内歯車とのかみ合い
│   │   ├── Planetary.lean         -- 遊星歯車（同心・隣接・等配条件、Willis）
│   │   ├── ContactRatio.lean      -- かみあい率、接触の連続性
│   │   ├── Transmission.lean      -- angularVelocityRatio（Phase 3）
│   │   └── Kinematics.lean        -- SE(2) 運動学、rollingContact からの伝達比導出
│   └── Theorems/
│       ├── NominalMesh.lean       -- nominal_meshes、gear20/gear40 例
│       ├── ToleranceMesh.lean     -- tolerance_implies_mesh
│       ├── TransmissionMesh.lean  -- tolerance_preserves_transmission
│       ├── ClosedToothMesh.lean   -- closedTooth_is_closed_gear20 など
│       ├── ContactRatioMesh.lean  -- かみあい率の具体例
│       ├── ToothTipMesh.lean      -- 歯先が尖らないことの具体例
│       ├── ContactIntervalMesh.lean -- 接触区間・実測歯厚・バックラッシュの具体例
│       ├── UndercutMesh.lean      -- 切下げ・歯元干渉の具体例、20° の限界歯数
│       ├── FilletMesh.lean        -- 歯元トロコイド付き歯廓の具体例
│       ├── RackPinionMesh.lean    -- ラックとピニオンの具体例
│       ├── InternalGearMesh.lean  -- 内歯車の具体例
│       ├── PlanetaryMesh.lean     -- 遊星歯車の具体例
│       ├── ExtrusionMesh.lean     -- 3D 立体・はすばの具体例
│       ├── Summary.lean           -- 主定理のまとめ（一般形と具体例）
│       ├── StandardGearMesh.lean  -- 任意歯数の一般定理、mkStandard セクション
│       ├── ProfileShiftMesh.lean  -- 高さ転位（転位量の和が 0）
│       ├── AngleShiftMesh.lean    -- 角度転位（転位量の和が 0 でない）
│       └── RegionMesh.lean        -- 領域レベル非干渉の具体例
├── GearMesh2DTest/
│   └── NoSorry.lean               -- sorry 不在のビルド時検査
├── LICENSE
└── README.md
```

## Lean 4 プロジェクト構成（当初案）

```
GearMesh2D/
├── lakefile.lean
├── lean-toolchain
├── GearMesh2D/
│   ├── Basic/
│   │   ├── Real.lean          -- 距離・角度の補助
│   │   └── Curve2D.lean       -- パラメータ曲線、弧長
│   ├── Geometry/
│   │   ├── Involute.lean      -- involute 曲線の定義と基本性質
│   │   ├── GearProfile.lean   -- 単一歯・歯車の定義
│   │   └── Transform.lean     -- SE(2) 剛体変換
│   ├── Tolerance/
│   │   └── Deviation.lean     -- within_tolerance の定義
│   ├── Meshing/
│   │   ├── CenterDistance.lean
│   │   ├── Interference.lean  -- 干渉なしの定義
│   │   └── Meshes.lean        -- Meshes 述語の統合
│   └── Theorems/
│       ├── NominalMesh.lean   -- ノミナル形状は噛み合う
│       └── ToleranceMesh.lean -- 公差 L 以内なら噛み合う
└── README.md
```

## 証明の段階的ロードマップ

### Phase 0: 基盤

- [x] Mathlib 依存のセットアップ
- [x] `ℝ²` 上の距離の定義（`dist2D`, `mkPoint`, `norm_mkPoint`）
- [ ] 内積の明示定義（Mathlib 経由で十分なため未実装）
- [x] SE(2) 剛体変換の定義（`Transform.lean`、`Kinematics.lean` で運動学に使用）
- [x] パラメータ曲線 `γ : ℝ → ℝ²` の基本操作
- [x] 弧長（`Basic/ArcLength.lean`、全変動 `eVariationOn` による定義）

### Phase 1: ノミナル歯車

- [x] involute 曲線の定義
- [x] 閉曲線 1 歯分歯廓（`closedToothCurve`）と全歯外郭（`fullGearOutlineCurve`）
- [x] **定理** `closedTooth_is_closed`（`γ 4 = γ 0`）
- [x] 標準中心距離 `a₀ = m(z₁ + z₂)/2` の導出
- [x] ノミナル歯車ペア `Meshes` の定義
- [x] **定理** `nominal_meshes`

### Phase 2: 公差の導入

- [x] `within_tolerance` の定義
- [x] 公差が半径オフセットに与える上界の補題（`within_tolerance_tooth_thickness_offset_bound` など）
- [x] 中心距離が公差下で不変（`actualCenterDistance_eq_standard`）
- [x] 歯厚誤差の上界補題（`curveToothThicknessBudget = π L` を幾何から導出。
  かつてあった `designToothThickness` / `toothThicknessTotalBudget = (2 + π) L` は
  半径オフセットが歯厚に効くという誤ったモデルだったので削除した）
- [x] **定理** `tolerance_implies_mesh`（`h_couple` によるクリアランス保存が前提）

### Phase 3: 接触・伝達（拡張）

- [x] 共役曲線条件の形式化（簡略版: 圧力角一致 + 基円/ピッチ比）
- [x] 角速度比の定義と具体例
- [x] 剛体運動からの角速度比の導出（`Kinematics.lean`、`angularVelocityRatio_of_rollingContact`）
- [x] **定理** `tolerance_preserves_transmission`

### Phase 4: 拡張（プロトタイプ完了後）

- [x] 干渉判定の強化 — 領域（点集合）の分離へ（`Region.lean`, `OutlineBounds.lean`）
- [x] 公差モデルの拡張 — Hausdorff 距離（`Hausdorff.lean`）
- [x] 剛体運動の統合 — すべりなし条件からの伝達比導出（`Kinematics.lean`）
- [x] 歯切り量 — 転位量の和が 0 の範囲（`profileShift`, `ProfileShiftMesh.lean`）
- [x] 任意歯数の一般定理 — `L_max = m/4` など（`StandardGearMesh.lean`）
- [x] 角度転位（`x₁ + x₂ ≠ 0`）— 作用圧力角を仮定として受け取る形で対応（`AngleShiftMesh.lean`）。involute 関数の逆解は閉じた式にならないので、存在・一意性で代替
- [x] 歯面どうしの接触判定 — 作用線・接触点・共通法線（`LineOfAction.lean`）と接触区間の端点（`ContactInterval.lean`）
- [x] ピッチ円上の実測歯厚 — 交点の特定（`PitchCrossing.lean`）と公差定理（`MeasuredToothThickness.lean`）。`curveToothThicknessBudget = π L` は導出値、`L ≤ r_p` を足した `curveToothThicknessBudgetTight = 2π/3 · L` が実用版
- [x] 歯先が尖らない条件（`ToothTip.lean`）とバックラッシュ（`Backlash.lean`）
- [x] 歯元の切下げ・トロコイド干渉 — ラック創成モデル（`RackGeneration.lean`, `FilletInterference.lean`）

## 主要な定理（プロトタイプのゴール）

```lean
-- ノミナル形状では噛み合う
theorem nominal_meshes (g₁ g₂ : GearProfile) (h : standard_design g₁ g₂)
    (h₁ : g₁.addendumOffset = 0) (h₂ : g₁.dedendumOffset = 0)
    (h₃ : g₂.addendumOffset = 0) (h₄ : g₂.dedendumOffset = 0) :
    Meshes g₁ g₂ (standardCenterDistance g₁ g₂)

-- 公差内なら噛み合う（プロトタイプの主定理）
theorem tolerance_implies_mesh
    (g₁ g₂ g₁' g₂' : GearProfile) (L : ℝ)
    (h_tol1 : within_tolerance g₁' g₁ L)
    (h_tol2 : within_tolerance g₂' g₂ L)
    (hL₀ : 0 ≤ L)
    (h_L : L ≤ L_max g₁ g₂)
    (h_nom : Meshes g₁ g₂ (standardCenterDistance g₁ g₂))
    (h_couple : clearanceSignature g₁' g₂' = clearanceSignature g₁ g₂) :
    Meshes g₁' g₂' (actualCenterDistance g₁' g₂')

-- 公差内でも伝達比が保たれる（Phase 3）
theorem tolerance_preserves_transmission ... :
    correctTransmission g₁' g₂' (actualCenterDistance g₁' g₂')
```

`L_max` は設計パラメータから計算される臨界公差で、歯頂干渉が始まる閾値を上界とする。
標準歯ペアでは `L_max = m/4` になり、歯数・圧力角・転位量に依存しない
（`L_max_standard`）。

### Phase 4 で追加した主定理

```lean
-- すべりなし条件から角速度比を導出する（定義ではなく導出）
theorem angularVelocityRatio_of_rollingContact (g₁ g₂ : GearProfile) (ω₁ ω₂ : ℝ)
    (hm : g₁.module = g₂.module) (h : rollingContact g₁ g₂ ω₁ ω₂) (hω₂ : ω₂ ≠ 0) :
    |ω₁| / |ω₂| = angularVelocityRatio g₁ g₂

-- 一方の歯車の全歯外郭が他方の芯と点集合として交わらない
theorem fullGearOutline_disjoint_rootCore (g₁ g₂ : GearProfile) (c₂ : Point2D)
    (h₁ : ClosedToothHypotheses g₁) (hd₁ : 0 ≤ dedendumRadius g₁) ... :
    Disjoint (fullGearOutlineCurve g₁).image (rootCore g₂ c₂)

-- 構成した歯廓が歯頂円の内側に収まる（上の定理の幾何的な裏付け）
theorem closedTooth_norm_le (g : GearProfile) (h : ClosedToothHypotheses g)
    (hd0 : 0 ≤ dedendumRadius g) {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    ‖(closedToothCurve g).γ s‖ ≤ addendumRadius g

-- パラメータごとの公差から Hausdorff 距離の上界を得る
theorem hausdorffDist_image_le_of_curveWithinTolerance {cAct cNom : ParamCurve} {L : ℝ}
    (hL : 0 ≤ L) (hmin : cAct.tMin = cNom.tMin) (hmax : cAct.tMax = cNom.tMax)
    (h : curveWithinTolerance cAct cNom L) :
    Metric.hausdorffDist cAct.image cNom.image ≤ L

-- 高さ転位ペアも標準中心距離で噛み合う
theorem nominal_meshes_withProfileShift (g₁ g₂ : GearProfile) (x : ℝ)
    (h : standard_design g₁ g₂) ... :
    Meshes (g₁.withProfileShift x) (g₂.withProfileShift (-x)) ...
```

### 証明済みの具体例

| 例 | モジュール | 内容 |
|----|-----------|------|
| `gear20` | `NominalMesh.Example` | `m=2`, `z=20`, `α=π/9`（≈20°） |
| `gear40` | 同上 | `m=2`, `z=40`（20×40 ペア用） |
| `nominal_meshes_gear20` | 同上 | 中心距離 40 mm で噛み合い |
| `nominal_meshes_gear20_gear40` | 同上 | 中心距離 60 mm で噛み合い |
| `L_max_gear20` | 同上 | `L_max = 0.5` mm |
| `tolerance_implies_mesh_gear20` | `ToleranceMesh.Example` | 公差 0.1 mm で噛み合い |
| `tolerance_implies_mesh_gear20_gear40` | 同上 | 20×40 ペア、公差 0.1 mm |
| `correctTransmission_gear20_gear40` | `TransmissionMesh.Example` | 伝達比 2:1 |
| `tolerance_preserves_transmission_gear20_offset` | 同上 | `δ_a=0.04`, `δ_d=-0.04` mm |
| `closedTooth_is_closed_gear20` | `ClosedToothMesh.Example` | 1 歯分閉曲線 `γ 4 = γ 0` |
| `closedToothHypotheses_gear20` | 同上 | 閉曲線仮定（自動導出） |
| `closedTooth_join_at_one_gear20` | 同上 | 右フランク↔歯頂アーク C⁰ |
| `addendum_left_flank_join_gear20` | 同上 | 歯頂アーク↔左フランク C⁰ |
| `left_flank_root_gap_join_gear20` | 同上 | 左フランク↔歯底溝アーク C⁰ |
| `root_gap_right_flank_join_gear20` | 同上 | 歯底溝↔右フランク根元 C⁰ |
| `closedToothHypotheses_gear40` | 同上 | `gear40` 閉曲線仮定 |
| `closedTooth_join_at_one_gear40` | 同上 | `gear40` 右フランク↔歯頂アーク C⁰ |
| `fullGearOutline_domain_gear20` | 同上 | 全歯外郭 `[0, 20]` |
| `fullGearOutline_domain_gear40` | 同上 | 全歯外郭 `[0, 40]` |
| `angularVelocityRatio_gear20_gear40_kinematic` | `Kinematics.Example` | すべりなしから 2:1 を導出 |
| `opposite_rotation_gear20_gear40` | 同上 | 外歯車ペアは逆回転 |
| `closedTooth_norm_ge_gear20` | `RegionMesh.Example` | 歯廓は `17.5 ≤ ‖p‖ ≤ 22` mm |
| `fullGearOutline_disjoint_rootCore_gear20_gear40` | 同上 | 外郭と相手の芯が交わらない |
| `radialGap_gear20_gear40` | 同上 | 頂隙 0.5 mm |
| `nominal_meshes_gear20_shift` | `ProfileShiftMesh.Example` | 高さ転位 `x = ±0.3` の噛み合い |
| `toothHeight_gear20_shift` | 同上 | 転位しても歯高は不変 |

任意パラメータ版（`(m, z, α)` を変数のまま）は `StandardGearMesh.lean` の
`mkStandard` セクションにある。

## 簡略化と仮定

プロトタイプでは証明を通すために、以下を仮定する。

| 仮定 | 理由 |
|---|---|
| 作用圧力角は仮定として受け取る | `inv α_w = inv α + 2(x₁+x₂)tan α/(z₁+z₂)` の解は閉じた式で書けない。存在と一意性は証明済み（`exists_workingPressureAngle`, `workingPressureAngle_unique`） |
| 歯隙は設計上の最小値で固定 | バックラッシュの連続モデルを避ける |
| 形状誤差は法線方向偏差で表す | 全周の偏差関数を扱いやすくする |
| 剛体のみ（弾性変形なし） | 接触力学を後回しにする |
| 非干渉は歯頂円板と歯底円板の分離 | 歯面どうしの接触追跡を後回しにする |
| 歯数は `z ≥ 17`、圧力角は `cos α ≥ 3/4` | 一般定理の前提。切下げ限界と実用圧力角（14.5°〜41°）をカバー |

## 成功基準

プロトタイプが完了したとみなす条件:

1. [x] `GearProfile` 型で 2D 歯車が定義されている
2. [x] `within_tolerance` と `Meshes` が `Prop` として定義されている
3. [x] 具体例（`m=2, z₁=z₂=20, α≈20°`）について `nominal_meshes` が証明されている
4. [x] 同じ具体例について `L_max = 0.5` mm に対し `tolerance_implies_mesh` が証明されている

## 3D への拡張パス（参考）

```
2D involute 曲線
  → 2D GearProfile（歯車全体）
  → 公差・噛み合い定理
  → 3D: involute 曲面 = 2D プロファイル × 軸方向押し出し
  → 3D: Hausdorff 距離による公差
  → 3D: すくい角・ねじれ歯車
```

2D で確立した `within_tolerance → Meshes` の証明構造を、そのまま 3D の曲面距離に置き換える想定で設計する。

**実装状況:** `Extrusion/Point3D.lean` で `dist3D = √(2D 距離² + 高さの差²)` を示し、
同じ高さで比べれば 2D の距離に一致することから、公差の議論がそのまま持ち上がる
（`dist3D_extrudeSurface_le`）。非干渉は `Extrusion/Solid.lean` で
「立体の非干渉 ⟺ 断面の非干渉」として決着し、はすば歯車（`Extrusion/Helical.lean`）
でも歯頂包絡・芯が回転不変なので同じ結論が出る。ねじれによる接触の重なりは
`Extrusion/HelicalContact.lean` の総かみあい率で扱う。

## 今後の拡張

当初挙げた 6 項目はすべて対応済み。

1. [x] **干渉判定の強化** — 領域（点集合）の分離へ（`Region.lean`, `OutlineBounds.lean`）
2. [x] **公差モデルの拡張** — Hausdorff 距離（`Hausdorff.lean`）。ピッチ円上の実測歯厚は下記の残課題
3. [x] **剛体運動の統合** — `SE(2)` 回転の微分から角速度比を導出（`Kinematics.lean`）
4. [x] **歯切り量** — 高さ転位（和 0）と角度転位（和 > 0）の両方に対応（`profileShift`, `ProfileShiftMesh.lean`, `AngleShiftMesh.lean`）。半歯角も転位項 `2x tanα/z` 込み。角度転位では `inv` の単調性で作用圧力角 `α_w` を上下から挟み、`a_w`・`Δy`・歯先円半径まで数値で押さえて、歯末のたけ減少を施した実形状そのものについて証明する
5. [x] **任意歯数の一般定理** — `mkStandard` セクション（`StandardGearMesh.lean`）
6. [x] **閉曲線歯廓の連続性** — `ClosedToothHypotheses.of_standard` により一般の標準歯で導出

### 残課題

| 項目 | 内容 |
|---|---|
| 歯元の切下げ・トロコイド干渉 | 決着（削り取りの証明を含む）。`UndercutRemoval.lean` で、工具フランク線からの符号付き距離 `σ = r_b(sin δ − t cos δ + t')` を導き、`t' ≥ 0`（基円の接点より手前で切っている間）なら `σ ≥ 0`（削られない）、`t' < 0`（基円の接点を越えて切る＝切下げ）なら `σ < 0` となる歯面点が存在する（削られる）ことを証明した。`RackGeneration.lean` でラック創成をモデル化し、**削られる歯面が involute であること（創成定理）** を証明したうえで、切下げ限界 `z ≥ 2(1-x)/sin²α`、歯元トロコイドが歯底円の外側にあること、フォーム円半径を導いた。`FilletInterference.lean` で接触区間と結び付け、干渉がなければ接触が常にフォーム円の外側で起こることを示した。`α = 20°` の限界歯数が `17 < 2/sin²α < 18` であることも証明済み（`z ≥ 17` は実用上の限界） |
| 歯面どうしの接触判定 | `ContactInterval.lean` で決着。作用線上の点と両中心の距離を三平方の定理で閉じた式にし、フランクが覆う区間が「作用線のうち歯先円の内側の部分」そのものであること（`flankRange₁_eq_setOf` / `flankRange_inter_eq_setOf`）、区間の上端が歯廓の歯先 `u = 1`、下端が基円端 `u = 1/5` に対応すること（`contactPoint_tip` / `contactPoint_base`）を証明した。区間モデル `contactInterval` も幾何の区間の平行移動として導出済み（`contactInterval_eq_image`） |
| 実測歯厚 | 決着。`MeasuredToothThickness.lean` で、円周上の点を基準角から `π` 以内の極形式で表せることを示し、ノミナル歯廓のピッチ円交点から距離 `L` 以内にある実交点について `\|実測歯厚 - 設計歯厚\| ≤ π L` を証明した（`measuredToothThickness_within_tolerance`）。弦が半径以下なら係数は `2π/3` に締まり（`_tight`）、歯形の偏差から出発する場合はさらに横断性 `1/cos α` が掛かる（`Tolerance/ActualFlank.lean`） |
| 歯先の尖り | 決着。`ToothTip.lean` で歯先の半歯角 `ψ_a` を定義し、判定式 `inv α_a - inv α < π/(2z) + 2x tanα/z` と十分条件 `t_max³/3 < ψ`、7 次評価による鋭い版、`φ` の増分の平均値評価による版を用意した。**「`z ≥ 17` と実用圧力角すべて」という一般定理は成り立たない**（`z = 17`, `α = 40°` では実際に尖る）ので、代わりに `Theorems/NumericBridge.lean` の橋渡し補題でパラメータごとに判定する形にした。尖る側（`¬ ToothTipNotPointed`）も `not_toothTipNotPointed_of_bounds` / `_tangent` で証明できる |
| 歯元形状（トロコイド） | 決着。`Fillet.lean` で歯元トロコイド弧を定義し、工具コーナーが接触点に来る瞬間（`φ_c = h/(r_b sin α)`）に involute とフォーム点で出会うことを証明。`ClosedToothFillet.lean` でそれを歯元に据えた閉曲線歯廓 `closedToothFilletCurve` を定義し、閉性・C⁰ 連続・半径範囲 `r_p - h ≤ ‖γ s‖ ≤ r_a` を証明した（元の `closedToothCurve` も近似版として残してある） |
| 3D 化 | 第一歩として `Extrusion/` を追加。押し出し立体の非干渉が断面の非干渉と同値であること、はすば歯車でもねじれ角によらず非干渉であること、重なりかみあい率で接触が途切れないことを証明した。押し出し曲面の Hausdorff 公差（`Hausdorff3D.lean`）も 2D から持ち上げた。はすばの接触線も `ContactLine.lean` で扱った（接触位置が高さの 1 次関数、傾きは `tan β_b = cos α tan β`）。歯面を 3D 曲面として直接扱う定式化（`HelicalSurface.lean`）も済み: 接ベクトルを微分で与え、法線 `(R(k z) n_inv(t), -k r_b)` が両接ベクトルと直交すること、接触線上で固定座標系の法線が同一ベクトルになること（3D の共役作用）を証明した |

## 次のアクション（完了済み）

1. [x] Lean 4 + Mathlib のプロジェクト `GearMesh2D` を作成する
2. [x] Phase 0 の `Curve2D.lean` と `Involute.lean` から実装を始める
3. [x] 具体例 `m=2, z=20, α≈20°` をテストケースとして固定し、定理をその例に向けて先に通す
4. [x] Phase 3（接触・伝達）と 20×40 ペア、半径オフセット例を追加する
5. [x] 具体例ごとの数値証明を一般定理に置き換える（拡張 5）
6. [x] 干渉判定・公差モデル・運動学・転位を拡張する（拡張 1〜4）
