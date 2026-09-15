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
-- `Fr = 0.9 Fp`
#guard near t5.Fr (0.9 * 16.958505) 1.0e-5

-- 等級の公比は `√2`（2 級上がると 2 倍）
#guard near (jisTolerances 7 2.0 40.0).ffAlpha (2.0 * 6.1)
#guard near (jisTolerances 3 2.0 40.0).ffAlpha (0.5 * 6.1)
#guard near (jisGradeFactor 5) 1.0
#guard near (jisGradeFactor 6) (Float.sqrt 2.0)

-- 歯形公差は帯の幅（`ffα + fHα`）をそのまま片側に当てる安全側
#guard near (jisProfileTolerance t5) ((6.1 + 4.84) / 1000.0)
#guard near (jisProfileToleranceCentered t5) ((6.1 + 4.84) / 2000.0)
#guard near (jisCumulativePitch t5) (16.958505 / 1000.0) 1.0e-8

-- 適用範囲
#guard jisApplicable 7 2.0 40.0 20
#guard !jisApplicable 12 2.0 40.0 20
#guard !jisApplicable 7 0.4 40.0 20
#guard !jisApplicable 7 2.0 40.0 4

/-! ## Lean 側の係数との対応

`GearCad.toothThicknessCoeff` は `GearMesh2D` の `curveToothThicknessBudgetTight`
（`2π/3 · L`）に対応する。片方だけ変えると静かにずれるので、上界であること
（判定が安全側に倒れること）と、無駄に緩くないことを両方見る。 -/

-- `2π/3 = 2.0943951…` の上界であること
#guard 2.0 * pi / 3.0 ≤ VerifySpec.toothThicknessCoeff
-- ただし 6 桁以上は緩めていないこと
#guard VerifySpec.toothThicknessCoeff - 2.0 * pi / 3.0 < 1.0e-6

/-! ## 検証プランの形

標準歯ペアではすべての義務に Lean のソースが付くこと（`·` が出ないこと）。 -/

private def planStd : VerifyPlan := plan { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0 }
private def planShift : VerifyPlan :=
  plan { module := 2.0, z1 := 20, z2 := 40, degrees := 20.0, x1 := 0.3, x2 := 0.3 }

#guard planStd.goals.all (fun g => !g.src.isEmpty)
#guard planStd.goals.all (·.ok)
#guard planStd.goals.size == 15
#guard planShift.goals.all (fun g => !g.src.isEmpty)
#guard planShift.goals.all (·.ok)
#guard planShift.goals.size == 16

end GearCad
