# GearMesh2D

2 次元 involute 歯車の噛み合いを Lean 4 で形式化するプロトタイプ。

工作機械の加工公差が許容値 `L` 以内であれば、2D 歯車ペアが正しく噛み合うことを証明するための最小骨格。

## ステータス

**プロトタイプ完了**（Phase 0〜3）。`lake build` が通る（style 警告 2 件、いずれも証明に影響なし）。

| フェーズ | 内容 |
|---------|------|
| Phase 0 | 距離・パラメータ曲線 |
| Phase 1 | involute、`GearProfile`、`nominal_meshes` |
| Phase 2 | `within_tolerance`、`tolerance_implies_mesh` |
| Phase 3 | 接触・伝達比（簡略版） |
| 閉曲線歯廓 | 1 歯分閉曲線・全歯外郭・閉性証明 |

設計仕様・ロードマップの詳細は [gear_mesh_2d_prototype.md](gear_mesh_2d_prototype.md) を参照。

## プロジェクト構成

```
GearMesh2D/
├── Basic/          -- ℝ² 距離、パラメータ曲線
├── Geometry/       -- involute、歯車プロファイル、円弧、閉曲線歯廓、SE(2)
├── Tolerance/      -- within_tolerance、クリアランス
├── Meshing/        -- 中心距離、非干渉、接触、伝達比、Meshes
└── Theorems/       -- nominal_meshes, tolerance_implies_mesh, transmission, closedTooth
```

## ビルド

```bash
lake build
```

WSL 上で開発する場合は、VS Code / Cursor で **WSL モード**（`WSL: Reopen Folder in WSL`）で開くこと。

## 主要な定理

| 定理 | ファイル | 内容 |
|------|---------|------|
| `nominal_meshes` | `Theorems/NominalMesh.lean` | ノミナル歯車ペアは標準中心距離で噛み合う |
| `tolerance_implies_mesh` | `Theorems/ToleranceMesh.lean` | 公差 `L ≤ L_max` なら実形状も噛み合う |
| `within_tolerance_tooth_thickness_offset_bound` | `Tolerance/Deviation.lean` | 設計歯厚の偏差 `≤ 2L` |
| `tolerance_preserves_transmission` | `Theorems/TransmissionMesh.lean` | 公差内でもピッチ点接触と伝達比を保持 |
| `closedTooth_is_closed` | `Geometry/ClosedTooth.lean` | 1 歯分閉曲線が閉じる（`γ 4 = γ 0`） |
| `right_flank_addendum_join` | `Geometry/ClosedTooth.lean` | 右フランク先端 = 歯頂アーク始点（C⁰） |
| `addendum_left_flank_join` | `Geometry/ClosedTooth.lean` | 歯頂アーク終点 = 左フランク先端（C⁰） |

### 具体例

`GearMesh2D.Theorems.*.Example` 名前空間に証明済み:

| 定理 | 内容 |
|------|------|
| `nominal_meshes_gear20` | 20 歯同士、中心距離 40 mm |
| `nominal_meshes_gear20_gear40` | 20×40 歯、中心距離 60 mm |
| `L_max_gear20` | 臨界公差 `L_max = 0.5` mm |
| `tolerance_implies_mesh_gear20` | 公差 0.1 mm で噛み合い |
| `designToothThickness_gear20` | 公称歯厚 `π` mm |
| `within_tolerance_tooth_thickness_gear20` | 歯厚偏差 `≤ 0.2` mm |
| `designToothThickness_gear20_offset` | オフセットで歯厚 `+0.08` mm |
| `tolerance_implies_mesh_gear20_gear40` | 20×40 ペア、公差 0.1 mm |
| `correctTransmission_gear20_gear40` | 伝達比 2:1 |
| `angularVelocityRatio_gear20_gear40` | `\|ω₁\|/\|ω₂\| = 2` |
| `tolerance_preserves_transmission_gear20_offset` | 半径オフセット付き（`δ_a=0.04`, `δ_d=-0.04` mm） |
| `tolerance_preserves_transmission_gear20_gear40` | 公差 0.1 mm でも 2:1 伝達 |
| `closedTooth_is_closed_gear20` | 1 歯分閉曲線 `γ 4 = γ 0` |
| `right_flank_radial_involute_join_gear20` | 右フランク内の半径↔involute 接続 |
| `closedTooth_join_at_one_gear20` | 右フランク↔歯頂アーク C⁰ |
| `addendum_left_flank_join_gear20` | 歯頂アーク↔左フランク C⁰ |
| `closedToothHypotheses_gear20` | 閉曲線歯廓仮定（`gear20` で自動導出） |
| `left_flank_root_gap_join_gear20` | 左フランク↔歯底溝アーク C⁰ |
| `root_gap_right_flank_join_gear20` | 歯底溝アーク↔右フランク根元 C⁰ |
| `closedToothHypotheses_gear40` | 閉曲線歯廓仮定（`gear40` で自動導出） |
| `closedTooth_join_at_one_gear40` | `gear40` 右フランク↔歯頂アーク C⁰ |
| `fullGearOutline_domain_gear20` | 全歯外郭のパラメータ域 `[0, 20]` |
| `fullGearOutline_domain_gear40` | 全歯外郭のパラメータ域 `[0, 40]` |

テストケース: `m=2`, `α=π/9`（≈20°）。

## 設計上の簡略化

| 仮定 | 内容 |
|------|------|
| 歯切り量 | `x = 0`（標準歯） |
| 形状誤差 | 法線方向偏差 + 歯頂/歯底オフセット |
| 非干渉 | 歯頂-歯根距離の十分条件（曲線交差ではない） |
| 噛み合い | 中心距離 + 非干渉 |
| 接触・伝達 | ピッチ円外接 + 共役ペア（簡略版）+ 歯数比 |

## ソースの読み方

1. 全体像: [gear_mesh_2d_prototype.md](gear_mesh_2d_prototype.md)
2. 定理から入る: `Theorems/NominalMesh.lean` → `ToleranceMesh.lean` → `TransmissionMesh.lean`
3. 定義を追う: `Geometry/GearProfile.lean` → `Geometry/ClosedTooth.lean` → `Tolerance/Deviation.lean` → `Meshing/Meshes.lean`

## 依存

- Lean 4 (`leanprover/lean4:v4.34.0-rc2`)
- [Mathlib4](https://github.com/leanprover-community/mathlib4) (`v4.34.0-rc2`)

## ライセンス

Apache License 2.0（[LICENSE](LICENSE)）。
