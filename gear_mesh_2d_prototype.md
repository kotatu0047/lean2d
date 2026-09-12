# 2D 歯車噛み合い証明プロトタイプ（Lean 4）

## 実装ステータス（2026-08）

**プロトタイプの成功基準は達成済み。** Phase 0〜3 の主要定理と具体例が `lake build` で通る。

| フェーズ | 状態 | 主な成果物 |
|---------|------|-----------|
| Phase 0 | 完了 | `Basic/Real.lean`, `Basic/Curve2D.lean` |
| Phase 1 | 完了 | `Involute.lean`, `GearProfile.lean`, `nominal_meshes` |
| Phase 2 | 完了 | `Deviation.lean`, `Clearance.lean`, `tolerance_implies_mesh` |
| Phase 3 | 完了（簡略版） | `Contact.lean`, `Transmission.lean`, `tolerance_preserves_transmission` |
| 閉曲線歯廓 | 完了 | `CircularArc.lean`, `ClosedTooth.lean`, `closedTooth_is_closed`, `fullGearOutlineCurve` |

未着手・簡略のまま残る項目は [今後の拡張](#今後の拡張) を参照。

## 目的

工作機械の加工公差が許容値 `L` 以内であれば、2 次元の歯車ペアが正しく噛み合うことを、Lean 4 で形式化・証明するための最小プロトタイプを作る。

最終的には 3D モデルと実機公差への拡張を想定するが、まずは **2D 直歯（スパーギア）の involute 歯形** に限定し、証明の骨格を確立する。

## スコープ

### 含めるもの

- 2D 平面内の歯車 1 対（外歯車同士）
- involute 歯形による歯廓の数学的定義
- ノミナル形状（設計値）と実形状（加工後）の区別
- 形状誤差を距離の上界 `L` で表す公差モデル
- 噛み合い条件の定義と、公差から噛み合いを導く定理

### 含めないもの（プロトタイプ段階）

- 3D 曲面・ヘリカル歯・すくい角
- CAD カーネル相当の B-rep
- 材料変形・摩耗・バックラッシュの動的シミュレーション
- 工作機械の具体的な加工経路（CAM）の検証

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
profile_shift x   -- 歯切り量係数（プロトタイプでは 0 固定でも可）
```

導出量:

- ピッチ半径: `r_p = m * z / 2`
- 基円半径: `r_b = r_p * cos(α)`

### involute 歯廓

基円からの involute 曲線をパラメータ `t` で表す:

```
γ(t) = r_b * (cos(t) + t * sin(t), sin(t) - t * cos(t))
```

1 歯分の歯廓は、involute 区間と歯頂円・歯底円で切り詰めた閉曲線として定義する。歯車全体は `z` 個の歯を回転対称に並べた曲線族とする。

> **実装メモ:** `ClosedTooth.lean` で 1 歯分の閉曲線（右フランク → 歯頂アーク → 左フランク → 歯底溝アーク）と `z` 歯の回転対称外郭 `fullGearOutlineCurve` を定義。`closedTooth_is_closed` で `γ 0 = γ 4` を証明済み。区間接続点での C⁰ 連続も `ClosedToothHypotheses` の下で証明済み。具体例 `gear20`・`gear40` では仮定パラメータなしで全接続点の C⁰ を示せる。

### 公差モデル

ノミナル歯廓 `Γ_nom` と実歯廓 `Γ_act` に対し:

```
within_tolerance(Γ_act, Γ_nom, L) :=
  ∀ p ∈ domain, dist(Γ_act(p), Γ_nom(p)) ≤ L
```

プロトタイプでは **形状誤差を法線方向の偏差の上界** として近似する簡略モデルから始め、必要に応じて Hausdorff 距離などに拡張する。

### 噛み合い条件（第一段階）

以下を `Meshes` 述語として定義する。プロトタイプでは段階的に証明する。

1. **中心距離条件**  
   実中心距離 `a` が許容範囲 `[a_min, a_max]` 内にある。

2. **非干渉条件**  
   一方の歯の歯頂が、他方の歯根に食い込まない（外側境界同士が交差しない）。

3. **接触条件（弱い版）**  
   ピッチ円上で速度が一致する方向に接触点が存在する（共役曲線の条件の簡略版）。

4. **伝達比条件**  
   歯数比 `z₁ : z₂` に従い、角速度比が一定である（剛体回転モデル上）。

プロトタイプの **マイルストーン 1** では (1) と (2) のみを対象とする。

> **実装メモ:** Phase 3 として (3)(4) も簡略モデルで実装済み（`pitchPointContact`, `correctTransmission`）。
> 非干渉 (2) は曲線交差ではなく歯頂-歯根距離の十分条件で近似している。

## Lean 4 プロジェクト構成（実装）

```
lean2d/
├── lakefile.toml
├── lean-toolchain
├── GearMesh2D.lean
├── GearMesh2D/
│   ├── Basic/
│   │   ├── Real.lean              -- 距離、mkPoint、norm 補題
│   │   └── Curve2D.lean           -- ParamCurve、curveWithinTolerance
│   ├── Geometry/
│   │   ├── Involute.lean          -- involute 曲線
│   │   ├── GearProfile.lean       -- GearProfile 構造体
│   │   ├── CircularArc.lean       -- 円弧区間
│   │   ├── ClosedTooth.lean       -- 閉曲線 1 歯分・全歯外郭
│   │   └── Transform.lean         -- SE(2) 剛体変換
│   ├── Tolerance/
│   │   ├── Deviation.lean         -- within_tolerance、actualCenterDistance
│   │   └── Clearance.lean         -- クリアランス保存 ↔ h_couple
│   ├── Meshing/
│   │   ├── CenterDistance.lean
│   │   ├── Interference.lean      -- noTipInterference、L_max
│   │   ├── Meshes.lean            -- Meshes、standard_design
│   │   ├── Contact.lean           -- pitchPointContact（Phase 3）
│   │   └── Transmission.lean      -- angularVelocityRatio（Phase 3）
│   └── Theorems/
│       ├── NominalMesh.lean       -- nominal_meshes、gear20/gear40 例
│       ├── ToleranceMesh.lean     -- tolerance_implies_mesh
│       ├── TransmissionMesh.lean  -- tolerance_preserves_transmission
│       └── ClosedToothMesh.lean   -- closedTooth_is_closed_gear20 など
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
- [x] SE(2) 剛体変換の定義（`Transform.lean`、定理では未使用）
- [x] パラメータ曲線 `γ : ℝ → ℝ²` の基本操作
- [ ] 弧長（`Curve2D.lean` に未実装）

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
- [x] 歯厚誤差の上界補題（`designToothThickness`, `toothThicknessTotalBudget = 4L`）
- [x] **定理** `tolerance_implies_mesh`（`h_couple` によるクリアランス保存が前提）

### Phase 3: 接触・伝達（拡張）

- [x] 共役曲線条件の形式化（簡略版: 圧力角一致 + 基円/ピッチ比）
- [x] 角速度比の定義と具体例（歯数比として定義、剛体運動からの導出は未実装）
- [x] **定理** `tolerance_preserves_transmission`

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

## 簡略化と仮定

プロトタイプでは証明を通すために、以下を仮定する。

| 仮定 | 理由 |
|---|---|
| 歯切り量係数 `x = 0` | パラメータを減らす |
| 歯隙は設計上の最小値で固定 | バックラッシュの連続モデルを避ける |
| 形状誤差は法線方向偏差で表す | 全周の偏差関数を扱いやすくする |
| 剛体のみ（弾性変形なし） | 接触力学を後回しにする |
| 歯数は互いに素でない一般の `z₁, z₂` | 20×20 と 20×40 の具体例で検証済み |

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

## 今後の拡張

プロトタイプ完了後に検討する項目:

1. **干渉判定の強化** — 距離不等式から曲線交差・領域判定へ
2. **公差モデルの拡張** — Hausdorff 距離、ピッチ円上の実測歯厚
3. **剛体運動の統合** — `SE(2)` を噛み合い証明に組み込み、角速度比を運動学から導出
4. **歯切り量** — `profile_shift x ≠ 0` のサポート
5. **任意歯数の一般定理** — 具体例（20, 40）からパラメータ化された証明へ
6. **閉曲線歯廓の連続性** — 区間端点での C⁰ 連続（フランク先端 = 歯頂アーク端点など）**（`gear20`・`gear40` まで具体例適用済み）**

## 次のアクション（完了済み）

1. [x] Lean 4 + Mathlib のプロジェクト `GearMesh2D` を作成する
2. [x] Phase 0 の `Curve2D.lean` と `Involute.lean` から実装を始める
3. [x] 具体例 `m=2, z=20, α≈20°` をテストケースとして固定し、定理をその例に向けて先に通す
4. [x] Phase 3（接触・伝達）と 20×40 ペア、半径オフセット例を追加する
