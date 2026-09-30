/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
import GearCad

/-!
# Float 計算モデルの回帰検査

`GearCad` は `GearMesh2D`（`ℝ`）の定義を Float に移した写しで、作図と
「どの定理が使えるか」の判断に使う。証明側と違って型では守られないので、
教科書の数値と突き合わせる検査をビルド時に走らせる。

`m = 2`, `z = 20`, `α = 20°` を基準に、機械設計便覧に載っている値
（基円半径・基礎円ピッチ・歯厚・切下げ限界歯数・かみあい率・作用圧力角）を
小数 5〜6 桁で確認する。ひとつでもずれれば `lake build` が失敗する。
-/

namespace GearCad

/-- 相対でも絶対でもよい緩い一致（小数 `n` 桁）。 -/
private def near (a b : Float) (eps : Float := 1.0e-6) : Bool :=
  (a - b).abs < eps

private def g20 : GearSpec := { module := 2.0, teeth := 20, pressureAngleDeg := 20.0 }
private def g40 : GearSpec := { module := 2.0, teeth := 40, pressureAngleDeg := 20.0 }
private def g20x : GearSpec :=
  { module := 2.0, teeth := 20, pressureAngleDeg := 20.0, profileShift := 0.3 }

/-! ## 1 個の歯車 -/

-- `r_p = m z / 2 = 20`
#guard near g20.pitchRadius 20.0
-- `r_b = r_p cos α = 20 cos 20° = 18.793852…`
#guard near g20.baseRadius 18.793852
-- `r_a = r_p + m = 22`
#guard near g20.addendumRadius 22.0
-- `r_d = r_p - 1.25 m = 17.5`
#guard near g20.dedendumRadius 17.5
-- `p_b = π m cos α = 5.904263…`
#guard near g20.basePitch 5.904263
-- `s = π m / 2 = 3.141593`（標準歯）
#guard near g20.pitchToothThickness 3.141593
-- 切下げ限界歯数 `2/sin²α = 17.097264…`
#guard near g20.undercutTeethLimit 17.097264
-- `t_max = √((r_a/r_b)² - 1) = 0.608518…`
#guard near g20.involuteTMax 0.608518
-- `inv 20° = tan 20° - 20° = 0.014904…`
#guard near (GearSpec.invFn g20.alpha) 0.014904

/-! ## 転位歯（`x = 0.3`） -/

-- `s = m(π/2 + 2x tan α) = 3.578357…`（便覧の転位歯厚）
#guard near g20x.pitchToothThickness 3.578357
-- 転位で歯先円が `m x = 0.6` 増える
#guard near g20x.addendumRadius 22.6
-- 切下げ限界歯数は `2(1-x)/sin²α = 11.968085…`
#guard near g20x.undercutTeethLimit 11.968085
-- 半歯角の増分 `2x tanα/z = 0.010919…`
#guard near g20x.profileShiftAngle 0.010919

/-! ## ペア -/

private def pair0 : PairSpec := { gear1 := g20, gear2 := g40 }
private def g40pos : GearSpec := { g40 with profileShift := 0.3 }
private def pairShift : PairSpec := PairSpec.shortened { gear1 := g20x, gear2 := g40pos }

-- 標準中心距離 `a₀ = m(z₁+z₂)/2 = 60`
#guard near pair0.standardCenterDistance 60.0
-- かみあい率 `ε = 1.635186…`
#guard near pair0.contactRatio 1.635186
private def g40neg : GearSpec := { g40 with profileShift := -0.3 }
private def pairHeight : PairSpec := { gear1 := g20x, gear2 := g40neg }

-- 転位量の和が 0 なら作用圧力角は基準圧力角
#guard near pairHeight.workingPressureAngle g20.alpha

-- `x₁ = x₂ = 0.3`（和 0.6）の作用圧力角は 22.721087°（便覧の値）
#guard near (pairShift.workingPressureAngle * 180.0 / pi) 22.721087
-- 作用中心距離 `a_w = a₀ cos α / cos α_w = 61.125110…`
#guard near pairShift.workingCenterDistance 61.125110 1.0e-5
-- 歯末のたけ減少 `Δy = Σx - (a_w - a₀)/m = 0.037445…`
#guard near pairShift.addendumShorteningFactor 0.037445
-- 歯末のたけ減少を施しても頂隙は `0.25 m = 0.5`
#guard near pairShift.radialGap 0.5 1.0e-5
#guard near pairShift.radialGap' 0.5 1.0e-5

/-! ## 数値の上下界（証明に渡す側）

丸めの向きが逆だと嘘の `✔` が出るので、真値を挟んでいることを確かめる。 -/

private def b20 : VerifySpec.AngleBounds := VerifySpec.angleBounds 20.0

#guard b20.lo ≤ 0.3490658503988659 && 0.3490658503988659 ≤ b20.hi
#guard b20.sinLo ≤ 0.3420201433256687 && 0.3420201433256687 ≤ b20.sinHi
#guard b20.cosLo ≤ 0.9396926207859084 && 0.9396926207859084 ≤ b20.cosHi
#guard b20.tanLo ≤ 0.36397023426620234 && 0.36397023426620234 ≤ b20.tanHi
#guard b20.invLo ≤ 0.014904383867336446 && 0.014904383867336446 ≤ b20.invHi
-- 6 桁まで詰まっていること（甘すぎると判定できる設計が減る）
#guard b20.sinHi - b20.sinLo < 1.0e-5
#guard b20.cosHi - b20.cosLo < 1.0e-5
#guard b20.tanHi - b20.tanLo < 1.0e-5

/-! ## JIS B 1702-1:2016 の許容値

精度等級 5 級・`m = 2`・`d = 40` を手計算と突き合わせる。等級は `√2` の
べき乗倍なので、2 級上がるとちょうど 2 倍になることも確かめる。 -/

private def t5 : JisTolerances := jisTolerances 5 2.0 40.0

-- `ffα = (0.55·2 + 5)·1 = 6.1`
#guard near t5.ffAlpha 6.1
-- `fHα = (0.4·2 + 0.001·40 + 4)·1 = 4.84`
#guard near t5.fHAlpha 4.84
-- `fp = (0.001·40 + 0.4·2 + 5)·1 = 5.84`
#guard near t5.fp 5.84
-- `Fp = (0.002·40 + 0.55·√40 + 0.7·2 + 12)·1 = 16.958505…`
#guard near t5.Fp 16.958505 1.0e-5
-- `Fr = 0.9 Fp`（附属書E 式(E.1)。参考値で、結論には使わない）
#guard near t5.Fr (0.9 * 16.958505) 1.0e-5
-- 偏心の上界は本体の `Fp` から `e ≤ Fp/2`（`Fr/2 = 0.45 Fp` より 11% 保守側）
#guard near (jisEccentricityBound t5) (16.958505 / 2000.0) 1.0e-8
#guard jisEccentricityBound t5 > t5.Fr / 2000.0

-- 等級の公比は `√2`（2 級上がると 2 倍）
#guard near (jisTolerances 7 2.0 40.0).ffAlpha (2.0 * 6.1)
#guard near (jisTolerances 3 2.0 40.0).ffAlpha (0.5 * 6.1)
#guard near (jisGradeFactor 5) 1.0
#guard near (jisGradeFactor 6) (Float.sqrt 2.0)

-- 全歯形誤差は二乗和平方根（式(10)）。帯の幅をそのまま片側に当てるのが安全側
#guard near t5.FAlpha (Float.sqrt (4.84 * 4.84 + 6.1 * 6.1)) 1.0e-9
#guard near (jisProfileTolerance t5) (Float.sqrt (4.84 * 4.84 + 6.1 * 6.1) / 1000.0) 1.0e-9
#guard near (jisProfileToleranceCentered t5) (Float.sqrt (4.84 * 4.84 + 6.1 * 6.1) / 2000.0) 1.0e-9
-- 以前使っていた `ffα + fHα` は上界として健全だが 29% 過大だった
#guard t5.FAlpha < 6.1 + 4.84
#guard near (t5.FAlpha / (6.1 + 4.84)) 0.7118 1.0e-4
#guard near (jisCumulativePitch t5) (16.958505 / 1000.0) 1.0e-8

-- 適用範囲
#guard jisApplicable 7 2.0 40.0 20
#guard !jisApplicable 12 2.0 40.0 20
#guard !jisApplicable 7 0.4 40.0 20
#guard !jisApplicable 7 2.0 40.0 4

/-! ## 廃止された旧 JIS B 1703 との突き合わせ

旧 JIS B 1703（バックラッシュ、1999 年廃止）は歯車ごとに（モジュール, 基準円直径）で
最小・最大バックラッシュを与え、対では和を取る。一方 JIS B 1702-1（精度、現行）は
同じ等級の誤差許容値を式で与える。**別々に作られた 2 つの規格**なので、円周方向の
予算式に入れて突き合わせると、モデルの妥当性と定義の選び方が検算できる。

`Δs` を表の最小バックラッシュに取ったとき、予算式

```
2 · (L₁ + L₂) / cos α + （ピッチ誤差） ≤ Δs₁ + Δs₂
```

が許す歯形公差の和（`avail`）と、N8 級で実際に出る歯形誤差（`need`）を比べる。
ここでは `m = 2`, `z = 20/40` の 1 点だけを見る。全域の走査は後の節。

バックラッシュは特定の歯対で測る量なので効くのは**隣接ピッチ誤差 `f_p`** で、
累積 `F_p` はバックラッシュではなく伝達誤差（出力角のずれ）を支配する量である。
歯形の系統的な傾き `fHα` は歯厚の設定で吸収されるので、ピッチ点で残るのは
**形状誤差 `ffα`** だけ——これが幾何からの読みで、以下の数字はその傍証。 -/

private def n8a : JisTolerances := jisTolerances 8 2.0 40.0
private def n8b : JisTolerances := jisTolerances 8 2.0 80.0

/-- 予算式が許す歯形公差の和 [mm]（`Δs` を与え、ピッチ誤差を引いた残り）。

係数は現行の鎖（`le_backlashAt_of_actual_flanks` の `2·(L/cos α)`）に合わせる。
以前はここだけ距離を経由する古い鎖の `2π/3` が残っていて、約 5% 悲観側にずれていた。 -/
private def affordableProfile (thinning pitchErr : Float) : Float :=
  (thinning - pitchErr) * g20.alpha.cos / VerifySpec.toothThicknessCoeff

/-! ### 表の引き方 -/

-- `m = 2`, `d = 40` → 最小 50 μm / 最大 190 μm、`d = 80` → 60 / 220
#guard b1703MinBacklash 2.0 40.0 == some 0.050
#guard b1703MaxBacklashN8 2.0 40.0 == some 0.190
#guard b1703MinBacklash 2.0 80.0 == some 0.060
#guard b1703MaxBacklashN8 2.0 80.0 == some 0.220
-- 対では和を取る
#guard match b1703BacklashPair 2.0 40.0 80.0 with
  | some (lo, hi) => near lo 0.110 1.0e-9 && near hi 0.410 1.0e-9
  | none => false
-- 中間のモジュールは上に丸める（安全側）
#guard b1703MinBacklash 1.2 30.0 == b1703MinBacklash 1.5 30.0
-- 公開抜粋の範囲外
#guard (b1703BacklashPair 5.0 100.0 200.0).isNone
#guard (b1703MinBacklash 2.0 10.0).isNone

/-! ### 突き合わせ -/

private def b1703Pair2040 : Float := 0.110

#guard near n8a.ffAlpha 17.2534 1.0e-4
#guard near (jisSinglePitch n8a + jisSinglePitch n8b) 0.033149 1.0e-5
#guard near (jisCumulativePitch n8a + jisCumulativePitch n8b) 0.100232 1.0e-5

-- `f_p` × `ffα`: `m = 2`, `z = 20/40` では比 0.96（歯形公差がちょうど払える）
#guard
  let avail := affordableProfile b1703Pair2040 (jisSinglePitch n8a + jisSinglePitch n8b)
  let need := jisProfileToleranceForm n8a + jisProfileToleranceForm n8b
  (need / avail - 1.0).abs < 0.05

-- `F_p` × `ffα`: 同じ設計で 7 倍以上の超過
#guard
  let avail := affordableProfile b1703Pair2040
    (jisCumulativePitch n8a + jisCumulativePitch n8b)
  let need := jisProfileToleranceForm n8a + jisProfileToleranceForm n8b
  need / avail > 7.0

-- `F_p` の読みが反証される例: `m = 1`, `z = 20/40`（`d = 20 / 40`）では
-- 累積ピッチ誤差だけで表の最小バックラッシュ 35 + 40 = 75 μm を超える
#guard
  let a := jisTolerances 8 1.0 20.0
  let b := jisTolerances 8 1.0 40.0
  jisCumulativePitch a + jisCumulativePitch b > 0.075
#guard match b1703BacklashPair 1.0 20.0 40.0 with
  | some (lo, hi) => near lo 0.075 1.0e-9 && near hi 0.290 1.0e-9
  | none => false

-- 単一ピッチ誤差なら同じ設計で余裕がある
#guard
  let a := jisTolerances 8 1.0 20.0
  let b := jisTolerances 8 1.0 40.0
  jisSinglePitch a + jisSinglePitch b < 0.075

/-! ## 中心距離の項: 一次近似と厳密値

`GearMesh2D/Tolerance/WorkingBacklash.lean` で、中心距離を変えたときの
バックラッシュの増分が `2 a (inv α_w − inv α)`（`cos α_w = a₀ cos α / a`）
であることを作用ピッチ円の幾何から導いた。パイプラインが使っている
`2 Δa tan α` はその一次近似。

**近似の向きが重要。**一次近似は厳密値を**下から**押さえるので、下界
（噛み込まない側）では安全側、上界（ガタの側）では楽観的になる。 -/

private def vcd : VerifySpec := { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0 }

-- `Δa = -0.05`: 厳密 -0.036252 / 一次 -0.036397（一次のほうが小さい＝安全側）
#guard near (vcd.centerDistanceTermExact (-0.05)) (-0.036252) 1.0e-6
#guard near (vcd.centerDistanceTermLinear (-0.05)) (-0.036397) 1.0e-6
-- `Δa = +0.05`: 厳密 0.036542 / 一次 0.036397
#guard near (vcd.centerDistanceTermExact 0.05) 0.036542 1.0e-6

-- 一次近似は厳密値以下（両側で成り立つ）
#guard vcd.centerDistanceTermLinear (-0.05) ≤ vcd.centerDistanceTermExact (-0.05)
#guard vcd.centerDistanceTermLinear (-0.005) ≤ vcd.centerDistanceTermExact (-0.005)
#guard vcd.centerDistanceTermLinear 0.05 ≤ vcd.centerDistanceTermExact 0.05
#guard vcd.centerDistanceTermLinear 0.2 ≤ vcd.centerDistanceTermExact 0.2
-- `Δa = 0` では一致
#guard near (vcd.centerDistanceTermExact 0.0) 0.0 1.0e-12

-- ずれは `Δa = ±0.05` で 0.5 % 未満
#guard
  let e := vcd.centerDistanceTermExact 0.05
  let l := vcd.centerDistanceTermLinear 0.05
  (e - l) / l < 0.005

/-! ### パイプラインが使うのは厳密形

`backlashLoBound` / `backlashHiBound` は `(a/a₀)(Δs ∓ 予算) + 2a(inv α_w − inv α)` を
数値で評価したもの。中心距離の項は `centerDistanceTermLo` / `_Hi`（`cos α_w` を
挟んで `inv` の単調性で得る）で、一次近似 `centerDistanceTermLinear` は使わない。 -/

private def vex : VerifySpec :=
  { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0,
    thinning1 := 0.05, thinning2 := 0.05,
    process := { lProfile1 := 0.01, lProfile2 := 0.01, fp1 := 0.002, fp2 := 0.002,
                 deltaAMin := -0.005, deltaAMax := 0.02 } }

-- `γ_w ≤ α_w ≤ β_w` で挟んでいる（`Δa_min < 0 < Δa_max` なので α を跨ぐ）
#guard vex.gammaWDeg < 20.0
#guard 20.0 < vex.betaWDeg
-- 中心距離の項は下が負・上が正
#guard vex.centerDistanceTermLo < 0.0
#guard 0.0 < vex.centerDistanceTermHi
-- 厳密形は一次近似より保守的（数値の挟み込み分だけ緩い）
#guard vex.centerDistanceTermLo < vex.centerDistanceTermLinear (-0.005)
-- 下界は予算条件を満たす
#guard vex.backlashOk
#guard near vex.backlashLoBound 0.048746 1.0e-6

/-! ## Lean 側の係数との対応

`GearCad.toothThicknessCoeff` は `GearMesh2D` の `le_backlashAt_of_actual_flanks`
（`Tolerance/ActualFlank.lean`）の `2 * (L / cos α)` に対応する。片方だけ変えると
静かにずれるので検査しておく。 -/

-- 左右のフランクの寄与で係数はちょうど 2（Float でも厳密に表せるので丸めが要らない）
#guard VerifySpec.toothThicknessCoeff == 2.0
-- 距離を経由する古い鎖（`curveToothThicknessBudgetTight = 2π/3 · L`）より締まっている
#guard VerifySpec.toothThicknessCoeff < 2.0 * pi / 3.0

/-! ## 検証プランの形

標準歯ペアではすべての義務に Lean のソースが付くこと（`·` が出ないこと）。 -/

private def planStd : VerifyPlan := plan { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0 }
private def planShift : VerifyPlan :=
  plan { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0, x1 := 0.3, x2 := 0.3 }

#guard planStd.goals.all (fun g => !g.src.isEmpty)
#guard planStd.goals.all (·.ok)
#guard planStd.goals.size == 17
#guard planShift.goals.all (fun g => !g.src.isEmpty)
#guard planShift.goals.all (·.ok)
#guard planShift.goals.size == 18

/-! ## 4 つの読み方を表の全域で走らせる

上の 2 つの検算（最小バックラッシュが払えるか／可能域が空でないか）は、
`m = 2`, `z = 20/40` の 1 点でしか見ていなかった。読み方を決めるには全域が要る。

**列挙**: モジュールは旧 JIS B 1703 の区分 6 通り、歯数は `20, 30, 40, 60, 80, 100`、
比は 1:1 と 1:2。両歯車が表と JIS B 1702-1 の適用範囲に入るものだけを残して
**69 通り**。`b1703Cases` がこの列挙そのもので、数字はすべてここから出る。

| 読み方 | `F_p` が `j_min` を食い潰す | 8 級で可能域が空 | 予算中央値 |
|---|---|---|---|
| `Fα`, `F_p`（保守側） | 27 / 69 | **65 / 69** | 0.198 mm |
| `ffα` のみ, `F_p` | 27 / 69 | 54 / 69 | 0.178 mm |
| `Fα`, `f_p` | 0 / 69 | 15 / 69 | 0.123 mm |
| `ffα` のみ, `f_p`（校正側） | 0 / 69 | **7 / 69** | 0.103 mm |

（`Fα = √(ffα² + fHα²)` は式(10)。偏心は入れていない比較。）

等級を振ると差がはっきりする。

| 等級 | 保守側で空 | 校正側で空 |
|---|---|---|
| 6 | 5 / 69 | 0 / 69 |
| 7 | 25 / 69 | 1 / 69 |
| 8 | **65 / 69** | 7 / 69 |

**保守側は自己矛盾する。**旧 JIS B 1703 の最大バックラッシュ表は**旧 4 級 =
N8 相当**の表である。つまり 8 級はこの表が書かれた当の等級で、そこで
「どんな設計にも解が無い」と言う読みは、表と両立しない。

**校正側は整合する。**6 級まで 0 件、7 級で 1 件、8 級で 7 件と滑らかに劣化する。
落ちる 7 件はすべて `m = 0.5` と `m = 1`, `z = 20/20` ——最小の歯車である。
JIS の式は定数項（`ffα` の `5`、`f_p` の `5`）を持つので予算に `0.09` mm 程度の
床があり、寸法に比例して縮む B 1703 の帯がそれを下回る。粗い等級の小さい歯車で
狭いバックラッシュが保てないのは物理的に正しい挙動で、読み方の問題ではない。

**振れのチャンネルではこの 7 件は説明できない。**偏心 `Fr` を中心距離の誤差に
足すと（縮む側と広がる側の両方に入れる必要があるので）帯の消費はむしろ増え、
7 件は悪化する。欠けているものがあるとすれば別の場所にある。 -/

/-- 走査する設計（69 通り）。数字の出どころはこの列挙。 -/
private def b1703Cases : List (Float × Nat × Nat) :=
  let ms := [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]
  let zs := [20, 30, 40, 60, 80, 100]
  ms.flatMap fun m => zs.flatMap fun z1 => [1, 2].filterMap fun r =>
    let z2 := z1 * r
    if (b1703BacklashPair m (m * z1.toFloat) (m * z2.toFloat)).isSome
       && jisApplicable 8 m (m * z1.toFloat) z1 && jisApplicable 8 m (m * z2.toFloat) z2
    then some (m, z1, z2) else none

#guard b1703Cases.length == 69

/-- 1 件ぶんの仕様。`grad` は歯形に勾配 `fHα` を含めるか、`cum` はピッチに
累積 `F_p` を使うか。 -/
private def b1703Spec (grade : Nat) (grad cum run : Bool) (m : Float) (z1 z2 : Nat) : VerifySpec :=
  let t1 := jisTolerances grade m (m * z1.toFloat)
  let t2 := jisTolerances grade m (m * z2.toFloat)
  let prof := fun t => if grad then jisProfileTolerance t else jisProfileToleranceForm t
  let pit := fun t => if cum then jisCumulativePitch t else jisSinglePitch t
  ({ module := m, z1 := z1, z2 := z2, degrees := 20.0,
     process := { lRadial := m / 8.0, deltaAMin := -0.005, deltaAMax := 0.02,
                  lProfile1 := prof t1, lProfile2 := prof t2,
                  fp1 := pit t1, fp2 := pit t2,
                  eccentricity1 := if run then jisEccentricityBound t1 else 0.0,
                  eccentricity2 := if run then jisEccentricityBound t2 else 0.0,
                  backlashTable := 1703 } }
    : VerifySpec).withBacklashTable

/-- 可能域が空になる件数（読み方の比較用。振れは入れない）。 -/
private def infeasibleCount (grade : Nat) (grad cum : Bool) : Nat :=
  b1703Cases.countP fun (m, z1, z2) => !(b1703Spec grade grad cum false m z1 z2).thinningFeasible

/-- 現行の既定（`ffα`, `f_p`）に振れを入れたときの件数。 -/
private def infeasibleNow (grade : Nat) : Nat :=
  b1703Cases.countP fun (m, z1, z2) => !(b1703Spec grade false false true m z1 z2).thinningFeasible

/-- ピッチ誤差だけで表の最小バックラッシュを食い潰す件数（歯形の読みによらない）。 -/
private def pitchStarvedCount (cum : Bool) : Nat :=
  b1703Cases.countP fun (m, z1, z2) =>
    let v := b1703Spec 8 false cum false m z1 z2
    v.process.backlashMin ≤ v.process.fp1 + v.process.fp2

-- `F_p` は 69 通り中 27 通りで最小バックラッシュを食い潰す。`f_p` は一度もない
#guard pitchStarvedCount true == 27
#guard pitchStarvedCount false == 0

-- 8 級での可能域。保守側は全滅、校正側は最小の 7 件だけ
#guard infeasibleCount 8 true true == 65
#guard infeasibleCount 8 false true == 54
#guard infeasibleCount 8 true false == 15
#guard infeasibleCount 8 false false == 7

-- 等級を上げると保守側は 6 級で崩れ、校正側は 6 級まで完全
#guard infeasibleCount 6 true true == 5
#guard infeasibleCount 7 true true == 25
#guard infeasibleCount 6 false false == 0
#guard infeasibleCount 7 false false == 1

-- 落ちる 7 件はすべて最小の歯車（`m ≤ 1`）
#guard b1703Cases.all fun (m, z1, z2) =>
  (b1703Spec 8 false false false m z1 z2).thinningFeasible || m ≤ 1.0

/-! ### 振れを中心距離のチャンネルに入れた場合

偏心は実効中心距離を `±(e₁+e₂)` 振るので、`Δa` の両端を広げる。上界にも
入れないと `j ≤ j_max` を実際より甘い前提で通してしまうため、健全性のために
必要な代償である。8 級では可能域が空になる件数が 7 → 26 に増える。 -/

#guard infeasibleNow 6 == 0
#guard infeasibleNow 7 == 5
#guard infeasibleNow 8 == 28
#guard infeasibleNow 9 == 65

/-! ### `F_r = 0.9 F_p` の係数に対する感度

**この `0.9` はこの鎖で最も出典の弱い数字である。**JIS B 1702-1:2016 の式として
`GearCad/Jis.lean` に書いてあるが、規格本文ではなく転記に基づく。他の 4 つの式が
`0.55 mn + 5` のような一次式なのに対し、これだけ「他の量との比」という異質な形を
している。さらに歯溝の振れは歴史的に第 2 部（ISO 1328-2）の主題で、第 1 部に
載っているかどうか自体が確認できていない。

出典を確かめたあとに係数を差し替える判断ができるよう、係数を振ったときの件数を
ここに固定しておく。結論として人に見せた数字は、再現できる形でリポジトリに残す。

| `F_r / F_p` | 6 級 | 7 級 | 8 級 | 9 級 |
|---|---|---|---|---|
| 0（振れ無視） | 0 | 1 | 7 | 31 |
| 0.6 | 0 | 2 | 15 | 53 |
| 0.7 | 0 | 4 | 21 | 56 |
| 0.8 | 0 | 5 | 22 | 59 |
| **0.9（現行）** | 0 | 5 | **26** | 63 |
| 1.0 | 0 | 5 | 28 | 65 |
| 1.1 | 0 | 5 | 29 | 66 |
| 1.2 | 0 | 6 | 32 | 68 |

読み取れること。**6 級は係数に鈍感**で、どの値でも 0 件——細かい等級では結論が
変わらない。**8 級は敏感**で、`0.7 〜 1.0` の範囲で 21〜28 件と動く。
`m = 2`, `z = 20/40` では窓幅が `0.5` μm しか残っていないので、係数を少し
動かすだけで可否が反転する。 -/

/-- 振れを `k × F_p` として与えた 1 件ぶんの仕様（歯形・ピッチは現行の既定）。 -/
private def b1703SpecRunout (grade : Nat) (k : Float) (m : Float) (z1 z2 : Nat) : VerifySpec :=
  let t1 := jisTolerances grade m (m * z1.toFloat)
  let t2 := jisTolerances grade m (m * z2.toFloat)
  ({ module := m, z1 := z1, z2 := z2, degrees := 20.0,
     process := { lRadial := m / 8.0, deltaAMin := -0.005, deltaAMax := 0.02,
                  lProfile1 := jisProfileToleranceForm t1,
                  lProfile2 := jisProfileToleranceForm t2,
                  fp1 := jisSinglePitch t1, fp2 := jisSinglePitch t2,
                  eccentricity1 := k * t1.Fp / 2000.0, eccentricity2 := k * t2.Fp / 2000.0,
                  backlashTable := 1703 } }
    : VerifySpec).withBacklashTable

/-- `F_r = k F_p` としたときに可能域が空になる件数。 -/
private def infeasibleAt (grade : Nat) (k : Float) : Nat :=
  b1703Cases.countP fun (m, z1, z2) => !(b1703SpecRunout grade k m z1 z2).thinningFeasible

-- 現行の既定は `e = F_p/2`、すなわち係数 1.0 に相当する（`0.9` は附属書E の `F_r`）
#guard infeasibleAt 6 1.0 == infeasibleNow 6
#guard infeasibleAt 7 1.0 == infeasibleNow 7
#guard infeasibleAt 8 1.0 == infeasibleNow 8
#guard infeasibleAt 9 1.0 == infeasibleNow 9

-- 6 級は係数に鈍感（振れを無視しても 1.2 倍にしても 0 件）
#guard [0.0, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2].all (fun k => infeasibleAt 6 k == 0)

-- 7 級
#guard infeasibleAt 7 0.0 == 1
#guard infeasibleAt 7 0.6 == 2
#guard infeasibleAt 7 0.7 == 4
#guard infeasibleAt 7 0.8 == 5
#guard infeasibleAt 7 1.0 == 5
#guard infeasibleAt 7 1.2 == 6

-- 8 級（ここが一番敏感）
#guard infeasibleAt 8 0.0 == 7
#guard infeasibleAt 8 0.6 == 15
#guard infeasibleAt 8 0.7 == 21
#guard infeasibleAt 8 0.8 == 22
#guard infeasibleAt 8 1.0 == 28
#guard infeasibleAt 8 1.1 == 29
#guard infeasibleAt 8 1.2 == 32

-- 9 級
#guard infeasibleAt 9 0.0 == 31
#guard infeasibleAt 9 0.6 == 53
#guard infeasibleAt 9 0.7 == 56
#guard infeasibleAt 9 0.8 == 59
#guard infeasibleAt 9 1.0 == 65
#guard infeasibleAt 9 1.1 == 66
#guard infeasibleAt 9 1.2 == 68

-- 件数は係数について単調非減少（振れが増えれば設計は楽にならない）
#guard [6, 7, 8, 9].all fun g =>
  [(0.0, 0.6), (0.6, 0.7), (0.7, 0.8), (0.8, 0.9), (0.9, 1.0), (1.0, 1.1), (1.1, 1.2)].all
    fun (a, b) => infeasibleAt g a ≤ infeasibleAt g b

/-! ## 上下のバックラッシュが両立するか

`j` に上下の限界があると `Δs` は両側から挟まれる。区間が空なら `Δs` を
どう選んでも設計は成立しない。区間の幅は円周方向の予算の 2 倍で効くので、
予算を決める「JIS の読み方」が可否をそのまま決める。

旧 JIS B 1703 の帯（`m = 2`, `z = 20/40` で `0.110 〜 0.410` mm）に対し、
7 級なら歯厚を測る工程（予算 `0.075` mm）でも測らない工程（`0.090` mm）でも入り、
8 級ではどちらも入らない。式(10) を二乗和平方根に直して `ffα + fHα` の
29% 過大が取れたので、この諸元では 2 つの工程の差が可否を分けなくなった。 -/

private def bl (grade : Nat) (controlled : Bool) : VerifySpec :=
  ({ module := 2.0, z1 := 20, z2 := 40, degrees := 20.0,
     thinning1 := 0.11, thinning2 := 0.11,
     process := { lRadial := 0.1, deltaAMin := -0.005, deltaAMax := 0.02,
                  jisGrade := grade, thicknessControlled := controlled,
                  backlashTable := 1703 } }
    : VerifySpec).withJis.withBacklashTable

-- 7 級ではどちらの工程でも入る。指定した Δs = 0.11 + 0.11 も区間の中にある
#guard (bl 7 true).thinningFeasible && (bl 7 false).thinningFeasible
#guard near (bl 7 true).toothThicknessBudget 0.075372 1.0e-5
#guard near (bl 7 false).toothThicknessBudget 0.089842 1.0e-5
#guard (bl 7 true).thinningRequired ≤ 0.220 && 0.220 ≤ (bl 7 true).thinningAllowed
#guard (bl 7 true).backlashOk && (bl 7 true).backlashMaxOk
-- 8 級ではどちらの工程でも解が存在しない
#guard !(bl 8 true).thinningFeasible && !(bl 8 false).thinningFeasible
-- 歯厚を測らない工程のほうが予算は大きい（勾配 fHα を落とせない分）
#guard (bl 7 true).toothThicknessBudget < (bl 7 false).toothThicknessBudget
-- 区間の幅は予算の 2 倍で効く: 予算を d/2 下げると不足 d がちょうど埋まる
#guard near ((bl 7 true).thinningAllowed - (bl 7 true).thinningRequired -
  ((bl 7 false).thinningAllowed - (bl 7 false).thinningRequired))
  (2.0 * ((bl 7 false).toothThicknessBudget - (bl 7 true).toothThicknessBudget)) 1.0e-5
-- 上界を課さなければ常に成立する（挟まれない）
#guard ({ bl 7 false with process := { (bl 7 false).process with backlashMax := 0.0 } }
  : VerifySpec).thinningFeasible

end GearCad
