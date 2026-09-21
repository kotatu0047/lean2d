# Claude Code — project context

Lean 4 + Mathlib で 2D 歯車（involute 歯形）の噛み合いを形式化するリポジトリ。
証明側（`GearMesh2D`、`ℝ`）に対応する Float の計算モデル（`GearCad`）と、
CLI（`gearcad`）・Lean 上の DSL（`GearDsl`）を併せ持つ。

## ビルドと検査

- `lake build` — 本体と `GearMesh2DTest` を通す。後者は `sorry` 不在の検査、
  Float モデルと DSL パーサの回帰検査、`gearcad verify` の出力そのものを含む
- `./scripts/regen-verified.sh` — 証明義務の生成側（`GearCad/Verify.lean`）を
  変えたら必ず実行し、`GearMesh2DTest/Verified*.lean` を作り直す
- `lake env lean GearDsl/Demo.lean` — DSL の動く例。`#mesh` の出力が見られる

## 守っている不変条件

- **`sorry` と独自公理を使わない。** `GearMesh2DTest/NoSorry.lean` が、
  このリポジトリのファイルに由来する全宣言（生成物 `Verified*.lean` を含む）に
  ついて `sorryAx` 依存を検査する。名前空間ではなくモジュールで絞るのは、
  生成物が別名前空間にあって以前は検査から漏れていたため
- **Float は結論を出さない。** Float 側は数値の上下界を外向きに丸めて提案し、
  結論は Lean が `ℝ` 上で出す。`#mesh` の `✔` は Lean が通ったときだけ付き、
  Float の判定しかない項目（`·`）は総合判定を通さない
- **設計・工程・現物を混ぜない。** `GearProfile`（設計）、`ProcessSpec`（工程の
  誤差）、`ActualRightFlank`（現物 ＝ 設計の歯面の近くにある連続曲線）は別の型。
  現物にモジュールや転位係数は存在しない
- **仮定は仮定と書く。** 円周方向でまだ導出していないのは累積ピッチ誤差 `F_p` と
  中心距離の線形近似 `2 Δa tan α` の 2 つで、どちらもモジュール説明に明記してある

## 読む順番

`README.md` が全体像と定理の一覧。`gear_mesh_2d_prototype.md` が目的・スコープ・
実装ステータスと、当初の想定から変わった点。
