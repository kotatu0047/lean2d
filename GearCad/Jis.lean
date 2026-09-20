import GearCad.Spec

/-!
# JIS B 1702-1:2016（ISO 1328-1:2013 MOD）の許容値

歯車の精度等級から誤差の許容値を計算する。出典は JIS B 1702-1:2016
「円筒歯車—ISO 方式による精度等級—第 1 部：歯車の歯面に関する誤差の定義及び
許容値」（ISO 1328-1:2013 の修正採用）。**規格本文は著作物なので、正規版は
日本規格協会から入手すること。**英語圏に出すなら ISO 1328-1:2013 を引く。

## なぜ JIS の値をそのまま使えるのか

規格 5.4.4 は、歯形誤差の許容値の方向を **軸直角平面上における基礎円の接線方向**
と定めている。これは `GearMesh2D/Tolerance/Transversality.lean` が使っている
「involute の法線は基円の接線である」という事実そのもので、規格自身も
「歯面のどの点でも法線ベクトルは基礎円筒に接する」と書いている。

つまり JIS の歯形誤差は**歯面の法線方向の量**であり、`ProcessSpec.lProfile` が
要求する量と一致する。換算係数は 1。

## 式（単位 μm、`A` は精度等級、`mn` は歯直角モジュール、`d` は基準円直径）

```
歯形形状誤差   ffαT = (0.55 mn + 5)                        · (√2)^(A−5)
歯形勾配誤差   fHαT = (0.4 mn + 0.001 d + 4)               · (√2)^(A−5)
単一ピッチ誤差 fpT  = (0.001 d + 0.4 mn + 5)               · (√2)^(A−5)
累積ピッチ誤差 FpT  = (0.002 d + 0.55 √d + 0.7 mn + 12)    · (√2)^(A−5)
歯溝の振れ     FrT  = 0.9 FpT
```

等級は単なるスカラー倍で、5 級の値に `(√2)^(A−5)` を掛ける。規格本文も
「二つの連続した等級間の許容値の公比は `√2`」と述べている。

> **公比について注意**: 二次情報（解説ブログや計算サイト）には「1 等級ごとに
> 2 倍」と書いているものがあるが、それだと 1 級から 11 級で 2¹⁰ = 1024 倍に
> なってしまい実態と合わない。`√2` なら 2⁵ = 32 倍で、公開されている等級表の
> 幅と一致する。ここでは規格本文の記述（公比 `√2`）を採る。

## 全歯形誤差 `FαT` について

規格の式(10) は入手したページで画像化されていて読めなかった。そこで
`Fα ≤ ffα + fHα`（帯の幅は形状誤差と勾配の寄与の和以下）という**幾何的に
常に成り立つ不等式**で上から押さえている。真の式が何であれ安全側。

さらに `Fα` は測定歯形を挟む **帯の幅** であって片側の偏差ではない。
`ProcessSpec.lProfile` は片側の半径なので素直には `Fα/2` だが、帯の中心が
ノミナルと一致する保証がないので `Fα` をそのまま当てる。二重に安全側なので、
攻めたい場合は `jisProfileToleranceCentered` を使う。

## 丸めについて

規格は「計算値が 10 μm より大きい場合は最も近い整数に丸める」としているが、
これは**四捨五入**なので方向が保証されない。このパイプラインは外向き丸めで
健全性を保っているので、ここでは丸めない値を返す。

## この規格から取れないもの

規格 5.2 は「歯厚 `s` はこの規格の規定範囲外」と明記している。したがって
設計上の歯厚減少 `Δs`（`toothThinning`）はここからは取れない。バックラッシュ側
（JIS B 1703 / ISO/TR 10064-2）が出どころになる。中心距離の誤差 `Δa` は組立側、
半径方向の公差 `L_radial` は素材加工側で、どちらも歯車の精度規格には出てこない。
-/

namespace GearCad

/-- JIS B 1702-1 の許容値。単位はすべて μm。 -/
structure JisTolerances where
  /-- 歯形形状誤差 `ffα`。 -/
  ffAlpha : Float
  /-- 歯形勾配誤差 `fHα`。 -/
  fHAlpha : Float
  /-- 単一ピッチ誤差 `fp`。 -/
  fp : Float
  /-- 累積ピッチ誤差 `Fp`。 -/
  Fp : Float
  /-- 歯溝の振れ `Fr = 0.9 Fp`。 -/
  Fr : Float
  deriving Repr, Inhabited, BEq

/-- 等級の係数 `(√2)^(A−5)`。等級がひとつ上がるごとに許容値は `√2` 倍。 -/
def jisGradeFactor (grade : Nat) : Float :=
  Float.pow 2.0 ((grade.toFloat - 5.0) / 2.0)

/-- 精度等級と諸元から許容値を計算する。 -/
def jisTolerances (grade : Nat) (mn d : Float) : JisTolerances :=
  let k := jisGradeFactor grade
  let fpCum := (0.002 * d + 0.55 * Float.sqrt d + 0.7 * mn + 12.0) * k
  { ffAlpha := (0.55 * mn + 5.0) * k
    fHAlpha := (0.4 * mn + 0.001 * d + 4.0) * k
    fp := (0.001 * d + 0.4 * mn + 5.0) * k
    Fp := fpCum
    Fr := 0.9 * fpCum }

/-- 規格の適用範囲（`5 ≤ z ≤ 1000`, `5 ≤ d ≤ 15000` mm, `0.5 ≤ mn ≤ 70` mm,
等級 1〜11）。規格は範囲外への外挿を禁じている。 -/
def jisApplicable (grade : Nat) (mn d : Float) (z : Nat) : Bool :=
  1 ≤ grade && grade ≤ 11 && 5 ≤ z && z ≤ 1000 &&
    5.0 ≤ d && d ≤ 15000.0 && 0.5 ≤ mn && mn ≤ 70.0

/-- 範囲外のときの理由（診断に出す）。空文字列なら範囲内。 -/
def jisRangeNote (grade : Nat) (mn d : Float) (z : Nat) : String :=
  if grade < 1 || grade > 11 then "精度等級は 1〜11 級"
  else if z < 5 || z > 1000 then "歯数は 5〜1000"
  else if d < 5.0 || d > 15000.0 then "基準円直径は 5〜15000 mm"
  else if mn < 0.5 || mn > 70.0 then "モジュールは 0.5〜70 mm"
  else ""

/-- 歯形公差 `L_profile` [mm]、**勾配 `fHα` を含める版**（`ffα + fHα`）。

歯厚を測って直さない工程（3D プリントなど）で使う。`ProcessSpec` の
`thicknessControlled := false` がこちらを選ぶ。 -/
def jisProfileTolerance (t : JisTolerances) : Float :=
  (t.ffAlpha + t.fHAlpha) / 1000.0

/-- 帯の中心がノミナルと一致すると仮定した版 [mm]。`jisProfileTolerance` の半分。 -/
def jisProfileToleranceCentered (t : JisTolerances) : Float :=
  (t.ffAlpha + t.fHAlpha) / 2000.0

/-- **歯形形状誤差だけを取る版** [mm]（`ffα`、勾配 `fHα` を含めない）。**既定。**

勾配誤差 `fHα` は歯形の平均線の傾きで、ピッチ円上の歯厚を系統的にずらす。
しかし歯厚をまたぎ歯厚やオーバーピンで測って工具の切り込みを合わせる工程
（ホブ切り、研削）では、その系統分は設計上の歯厚減少 `Δs` に吸収される。
傾きが効くのは歯先寄り・歯元寄りで、そこはバックラッシュに効かない。
ピッチ円で残る未制御の偏差は形状誤差 `ffα` だけ。

したがってこれは「攻めた読み」ではなく、**ピッチ円で測る量としては正しい読み**
である。成り立たないのは歯厚を測って直さない工程（3D プリント）で、そのときは
`thicknessControlled := false` にして `jisProfileTolerance` を使う。

廃止された旧 JIS B 1703 のバックラッシュ表との突き合わせ（69 通り、
`GearMesh2DTest/GearCadNumerics.lean`）もこの読みを支持する。 -/
def jisProfileToleranceForm (t : JisTolerances) : Float := t.ffAlpha / 1000.0

/-- 累積ピッチ誤差 `F_p` [mm]。

**歯厚の予算には使わない。**`F_p` が支配するのは伝達誤差（出力角が理想から
どれだけずれるか）で、バックラッシュではない。バックラッシュは特定の歯対の
局所量なので、効くのは隣接ピッチ誤差 `jisSinglePitch` のほう。回転精度を
評価したいときのために残してある。 -/
def jisCumulativePitch (t : JisTolerances) : Float := t.Fp / 1000.0

/-- 単一ピッチ誤差 `f_p` [mm]（隣接歯との相対位置）。 -/
def jisSinglePitch (t : JisTolerances) : Float := t.fp / 1000.0

end GearCad
