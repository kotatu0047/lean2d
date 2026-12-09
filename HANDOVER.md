# 引き継ぎ資料（2026-12-09）

別の PC で作業を再開するためのメモです。会話の本文は `CONVERSATION-LOG.md` にあります。

## 1. 現在の状態

- ブランチ: `master`。最新は `e5de49d`（angleBounds の各変数にコメントを入れる）。リモートとの差分はありません
- ビルド・テスト・`regen-verified.sh` は、最後の作業時点（2026-09-30）ですべて通っていて、warning はありませんでした
- 2026-10-01 以降はコードを変えていません

## 2. 新しい PC での準備

```bash
git clone https://github.com/kotatu0047/lean2d.git
cd lean2d
# elan が無ければ入れる（lean-toolchain の v4.34.0-rc2 が自動で入る）
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
lake exe cache get   # Mathlib のビルド済みキャッシュを取得する
lake build           # 本体と GearMesh2DTest（sorry 検査・回帰検査）を通す
```

ビルドが通ったら、次の 2 つでも確認できます。

- `lake env lean GearDsl/Demo.lean` を実行すると、`#mesh` の出力が出ます
- `GearCad/Verify.lean` を変えたら、`./scripts/regen-verified.sh` を必ず実行します

## 3. Claude Code の文脈について

**会話セッションは PC をまたいで引き継げません。** `claude --continue` で再開できるのは、
同じ PC にセッションのファイルが残っている場合だけです。新しい PC では、最初に
「`HANDOVER.md` と `CONVERSATION-LOG.md` を読んで」と頼むと文脈を戻せます。

プロジェクト用のメモ（`~/.claude/projects/-home-yamam-repo-lean2d/memory/`）は
リポジトリの外にあるので、自動では移りません。保存されていたのは次の 2 件で、
新しい PC でも同じ方針で進めてください。

1. **残タスクは自分で進める。** 残タスクを並べて「どれからやりますか」と聞かずに、
   自分で優先順位を決めて、実装・ビルド・コミットまで進める。質問してよいのは、
   方針が大きく分かれる場合（例: 3D 化に進むか、2D の別テーマに進むか）だけ
2. **報告する数字はリポジトリ内で再現できるようにする。** 人に見せた数表や件数は、
   `GearMesh2DTest/GearCadNumerics.lean` などに `#guard` として、列挙の定義ごと
   コミットする。スクラッチで計算しただけの数字を根拠にしない

## 4. 直近でやったこと（2026-09-30）

| コミット | 内容 |
|---|---|
| `b244538` | 偏心を `e ≤ F_p/2`（本体の必須項目）で押さえるようにした。`F_r = 0.9 F_p` は附属書E（参考）の式で、E.6 により等級の表示では保証されないため、判定の根拠から外した。`ProcessSpec` の `runout1/2` は `eccentricity1/2` に改名。DSL は `e` / `e1` / `e2` を受け付け、`F_r = …` と書くと `e = F_r/2` に換算する。全歯形誤差を規格の式(10) `Fα = √(fHα² + ffα²)` に直し、`JisTolerances.FAlpha` を追加した |
| `f19d48e` | 式(10) の修正で古くなった説明と表（`GearCadNumerics.lean` の 4 つの読みの比較表、README）を直した |
| `f07a465` / `e5de49d` | `angleBounds` などに、上下界の伝播規則（引き算と割り算で向きが反転する）と、各変数の意味をコメントで書いた |

この変更で、`Jis.lean` の数値は**すべて規格本文で裏付けが取れた状態**になりました。
感度表のガード `infeasibleAt 8 1.0 == 28` は、変更後の実測と一致しています。

## 5. 残っている作業

| 項目 | 状態 | メモ |
|---|---|---|
| `toothCurve` の削除 | 保留（上司いわく「急ぎません」） | 歯面の幾何は `toothCurve` を参照していないのに、公差 `curve_le` は `toothCurve` を縛っているので、公差が効いているように見えて実は効いていない。代わりの `ActualRightFlank` 側の鎖はできている。ただし 3D 押し出し（`Extrusion/Hausdorff3D.lean`、`Tolerance/Hausdorff.lean`、`Theorems/ExtrusionMesh.lean` など）が実際に使っているので、先に押し出し側を `ActualRightFlank` に移す必要がある。放置しても健全性は損なわれない |
| FDM デモの対比 | 保留（利用者の指示で触らない） | 式(10) の修正後、`GearDsl/Demo.lean` の `fdm_a` / `fdm_b`（m=2, z=20/40, 7 級）は、歯厚を測る工程でも測らない工程でも可能域に収まるようになった。説明文だけ実際の挙動に合わせてある。対比を戻すには別の諸元を探す必要がある |
| `FBeta`（式(13)） | 3D に着手するときに入れる | `fHβ` / `ffβ` は `JisTolerances` に**まだ無い**。入れるときは 3 フィールドを追加する |

## 6. 守っている不変条件（`CLAUDE.md` より）

- `sorry` と独自公理を使わない（`GearMesh2DTest/NoSorry.lean` が生成物も含めて検査する）
- Float は結論を出さない。上下界を外向きに丸めて提案し、結論は Lean が `ℝ` 上で出す
- 設計（`GearProfile`）、工程（`ProcessSpec`）、現物（`ActualRightFlank`）を混ぜない
- 仮定は仮定と書く（残る仮定は、累積ピッチ誤差 `F_p` と中心距離の線形近似 `2 Δa tan α`）
