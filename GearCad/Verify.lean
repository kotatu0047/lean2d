import GearCad.Diagnostics
import GearCad.Jis
import GearCad.Backlash1703

/-!
# 検証プラン（Lean で確かめる証明義務）

OpenSCAD がパラメータからメッシュを作るように、`gearcad` はパラメータから
**Lean の証明義務** を作る。義務ごとに

* Float 側の判定と、満たすために足りないもの（`Goal.detail` / `Goal.fix`）
* Lean 側で実際に確かめるソース（`Goal.src`）

を持たせる。`gearcad verify` はこれをファイルに書き出し、`GearDsl` の `#mesh`
コマンドは同じものをその場でエラボレートして結果を表示する。

Float の計算は「どの定理が使えるか」「あと何が足りないか」の判断に使い、
結論そのものは Lean の定理が担う。
-/

namespace GearCad

private def pow10 : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * pow10 n

/-! ### 外向き丸め

このファイルの上下界はすべてこの 2 つを通す。**丸めの向きを値の役割で固定する**
のが要点で、Float の演算誤差がどちらに出ても区間は必ず外へ広がる。内向きに
丸めた界が 1 つでも混じると、Lean 側の証明が通らなくなって気づく（そこが
このパイプラインの安全網である）。

小数 `n` 桁に落とすのは、生成する Lean ソースに `0.939693` のような**有限小数**
として埋め込むため。Float のビット列をそのまま `ℝ` の項にはできない。 -/

/-- 下界として使うため小さい側に丸める。

`floorTo 6 x ≤ x` が常に成り立つ。下界どうしの演算結果や、上界を割る分子など、
**小さくても困らない側**に使う。 -/
def floorTo (n : Nat) (x : Float) : Float := (x * pow10 n).floor / pow10 n

/-- 上界として使うため大きい側に丸める。

`x ≤ ceilTo 6 x` が常に成り立つ。 -/
def ceilTo (n : Nat) (x : Float) : Float := (x * pow10 n).ceil / pow10 n

/-- 生成する Lean ソースに埋め込む十進表記（小数 6 桁固定）。

`Float.toString` は `1e-2` のような指数表記を出すことがあり、そのまま
`f 1e-2` と並べると Lean が `1e-2` を関数適用の頭と読んでしまう。負数も
`- x` と読まれるので括弧で包む。 -/
def fmtD (x : Float) : String :=
  let n := (Float.abs x * 1000000.0).round.toUInt64.toNat
  let frac := toString (n % 1000000)
  let pad := "".pushn '0' (6 - frac.length)
  let s := s!"{n / 1000000}.{pad}{frac}"
  if x < 0.0 then "-" ++ s else s

/-- `fmtD` を Lean の項として安全に置ける形にする（負なら括弧で包む）。 -/
def fmtR (x : Float) : String :=
  if x < 0.0 then "(" ++ fmtD x ++ ")" else fmtD x

/-- **工程の仕様**（設計とは直交する誤差の入力）。

同じ設計でも CNC で削るか FDM で刷るかで値が変わる。設計値（`m`, `z`, `α`, `x`, `Δs`）
とは別に持つことで、「このプリンタ設定ならこの設計が保証付きで作れる」という形の
主張ができるようにする。 -/
structure ProcessSpec where
  /-- 半径方向の公差 `L_radial`（歯先円・歯底円の半径偏差の上界）[mm]。 -/
  lRadial : Float := 0.0
  /-- 歯車 1 の歯形公差 `L_profile` [mm]。 -/
  lProfile1 : Float := 0.0
  /-- 歯車 2 の歯形公差 `L_profile` [mm]。 -/
  lProfile2 : Float := 0.0
  /-- 中心距離の最悪側 `Δa_min` [mm]（負なら噛み込む向き）。 -/
  deltaAMin : Float := 0.0
  /-- 歯車 1 の単一ピッチ誤差 `f_p` [mm]（JIS 精度等級から与える仮定）。

  **累積ピッチ誤差 `F_p` ではない。**バックラッシュは特定の歯対の局所量で、
  かみ合っている歯の反対側の隙間は相手の隣り合う 2 歯が作る歯溝幅で決まる。
  これは隣接ピッチの管轄であり、全周の累積 `F_p` が支配するのは伝達誤差
  （出力角が理想からどれだけずれるか）という別の量である。 -/
  fp1 : Float := 0.0
  /-- 歯車 2 の単一ピッチ誤差 `f_p` [mm]。 -/
  fp2 : Float := 0.0
  /-- 中心距離の最良側 `Δa_max` [mm]（正なら穴が広い側）。ガタの上限に効く。 -/
  deltaAMax : Float := 0.0
  /-- 歯車 1 の**偏心量の上界** `e` [mm]。

  偏心した歯車は歯形の中心が回転軸からずれているので、回転位置によって
  **かみ合う瞬間の実効中心距離が変わる**。縮む側ではバックラッシュを食い、
  広がる側では増やす。つまり偏心は歯厚のチャンネルではなく
  **中心距離のチャンネル**に属する量である。

  **歯溝の振れ `F_r` ではなく偏心量そのものを持つ。**`grade` から引くときは
  本体の累積ピッチ誤差から `e ≤ F_p / 2` として出す（`jisEccentricityBound`）。
  参考附属書の `F_r` を使うと `e ≤ F_r/2` と少し締まるが、E.6 により
  精度等級の表示はその値を保証しない。DSL で `F_r` を書いた場合は
  `e = F_r / 2` に換算して入る。 -/
  eccentricity1 : Float := 0.0
  /-- 歯車 2 の偏心量の上界 `e` [mm]。 -/
  eccentricity2 : Float := 0.0
  /-- `grade` を指定したとき偏心量も規格から引くか。

  `F_r` か `e` を手で書くと偽になり、書いた値が使われる。中心距離を組立ごとに
  測って合わせるなら `e = 0` で外せるが、**書かずに済ませると暗黙に `e = 0` を
  主張することになる**ので、外すときは明示的に。 -/
  eccentricityFromGrade : Bool := true
  /-- 要求する最小バックラッシュ `j_min` [mm]（既定 `0` = 噛み込まないこと）。 -/
  backlashMin : Float := 0.0
  /-- 許容する最大バックラッシュ `j_max` [mm]。`0` なら上限を課さない。 -/
  backlashMax : Float := 0.0
  /-- 旧 JIS B 1703（1999 年廃止）の表からバックラッシュの範囲を引く。
  `1703` を指定したときだけ有効で、`j_min` / `j_max` を上書きする。 -/
  backlashTable : Nat := 0
  /-- **歯厚を測って合わせる工程か。**

  真なら歯形誤差はピッチ円での形状分 `ffα` だけを取る。歯形勾配誤差 `fHα` は
  歯形の平均線の傾きで、ピッチ円上の歯厚を系統的にずらすが、歯厚を
  またぎ歯厚やオーバーピンで測って工具の切り込みを合わせる工程（ホブ切り、
  研削）ではその系統分は設計上の歯厚減少 `Δs` に吸収される。傾きが効くのは
  歯先寄り・歯元寄りで、そこはバックラッシュに効かない。

  偽なら全歯形誤差 `Fα = √(ffα² + fHα²)`（式(10)）を取る。**3D プリントのように
  出てきたものをそのまま使う工程では歯厚を測って直さない**ので、勾配の系統分が
  残る。 -/
  thicknessControlled : Bool := true
  /-- JIS B 1702-1 の精度等級（1〜11）。`0` なら未指定。

  指定すると `lProfile` と `fp` を規格の式から埋める（`GearCad/Jis.lean`）。
  歯厚減少 `Δs`・中心距離 `Δa`・半径方向の公差 `L_radial` は規格の範囲外なので
  手で与える。 -/
  jisGrade : Nat := 0
  deriving Repr, Inhabited, BEq

/-- `#mesh` に出す公差の欄 1 行分。

「設計（`m`, `z`, `α`, `x`, `Δs`）を決めると工程に要求される限界が決まる」
という向きの表示。`limit` が設計から決まる限界、`value` が `process` で
指定した値。 -/
structure ToleranceLine where
  /-- `L_radial` などの記号。 -/
  label : String
  /-- 限界との向き（`≤` か `≥`）。 -/
  rel : String
  /-- 設計から決まる限界 [mm]。 -/
  limit : Float
  /-- 工程として指定された値 [mm]。 -/
  value : Float
  /-- 指定値が限界を満たしているか。 -/
  ok : Bool
  /-- 限界の出どころ。 -/
  note : String
  deriving Repr, Inhabited

/-- 検証したいパラメータ。 -/
structure VerifySpec where
  module : Float := 2.0
  z1 : Nat := 20
  z2 : Nat := 40
  degrees : Float := 20.0
  /-- 転位係数（`0` 以外では標準歯の定理が使えない）。 -/
  x1 : Float := 0.0
  x2 : Float := 0.0
  /-- 設計上の歯厚減少 `Δs` [mm]（両歯車）。 -/
  thinning1 : Float := 0.0
  thinning2 : Float := 0.0
  /-- 工程の誤差（省略すれば全部 0 = 誤差なしの主張になる）。 -/
  process : ProcessSpec := {}
  deriving Repr, Inhabited, BEq

namespace VerifySpec

def spec1 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z1, pressureAngleDeg := v.degrees, profileShift := v.x1,
    toothThinning := v.thinning1 }

def spec2 (v : VerifySpec) : GearSpec :=
  { module := v.module, teeth := v.z2, pressureAngleDeg := v.degrees, profileShift := v.x2,
    toothThinning := v.thinning2 }

/-- 基準円直径 `d = m z` [mm]。 -/
def refDiameter (module : Float) (z : Nat) : Float := module * z.toFloat

/-- `jisGrade` が指定されていれば、歯形公差と累積ピッチ誤差を JIS の式で埋める。

歯厚減少・中心距離誤差・半径方向の公差は規格の範囲外なので触らない。 -/
def withJis (v : VerifySpec) : VerifySpec :=
  if v.process.jisGrade == 0 then v
  else
    let t1 := jisTolerances v.process.jisGrade v.module (refDiameter v.module v.z1)
    let t2 := jisTolerances v.process.jisGrade v.module (refDiameter v.module v.z2)
    let prof := if v.process.thicknessControlled then jisProfileToleranceForm
      else jisProfileTolerance
    { v with process := { v.process with
        lProfile1 := prof t1, lProfile2 := prof t2,
        fp1 := jisSinglePitch t1, fp2 := jisSinglePitch t2,
        eccentricity1 := if v.process.eccentricityFromGrade then jisEccentricityBound t1
          else v.process.eccentricity1,
        eccentricity2 := if v.process.eccentricityFromGrade then jisEccentricityBound t2
          else v.process.eccentricity2 } }

/-- `backlashTable = 1703` なら旧 JIS B 1703 の表から `j_min` / `j_max` を埋める。 -/
def withBacklashTable (v : VerifySpec) : VerifySpec :=
  if v.process.backlashTable != 1703 then v
  else
    match b1703BacklashPair v.module (refDiameter v.module v.z1)
        (refDiameter v.module v.z2) with
    | none => v
    | some (lo, hi) =>
        { v with process := { v.process with backlashMin := lo, backlashMax := hi } }

/-- バックラッシュ表を引けたか（`1703` を指定したのに範囲外なら偽）。 -/
def backlashTableOk (v : VerifySpec) : Bool :=
  v.process.backlashTable != 1703 ||
    (b1703BacklashPair v.module (refDiameter v.module v.z1)
      (refDiameter v.module v.z2)).isSome

/-- JIS 等級が適用範囲内か（歯車 1・2 の両方）。 -/
def jisOk (v : VerifySpec) : Bool :=
  v.process.jisGrade == 0 ||
    (jisApplicable v.process.jisGrade v.module (refDiameter v.module v.z1) v.z1 &&
      jisApplicable v.process.jisGrade v.module (refDiameter v.module v.z2) v.z2)

/-- バックラッシュ表の範囲外のときの理由。 -/
def b1703Note (v : VerifySpec) : String :=
  b1703RangeNote v.module (refDiameter v.module v.z1) (refDiameter v.module v.z2)

/-- 適用範囲外のときの理由。 -/
def jisNote (v : VerifySpec) : String :=
  if v.process.jisGrade == 0 then ""
  else
    let n1 := jisRangeNote v.process.jisGrade v.module (refDiameter v.module v.z1) v.z1
    if n1.isEmpty then jisRangeNote v.process.jisGrade v.module (refDiameter v.module v.z2) v.z2
    else n1

/-- 宣言された 2 枚の歯車と工程から検証仕様を作る。

DSL 側（`GearDsl`）は `process` を構文のトークンにするので、フィールド名を
直接書けない。ここで組み立てて渡す。 -/
def ofSpecs (g₁ g₂ : GearSpec) (p : ProcessSpec) : VerifySpec :=
  withBacklashTable <| withJis
    { module := g₁.module, z1 := g₁.teeth, z2 := g₂.teeth
      degrees := g₁.pressureAngleDeg, x1 := g₁.profileShift, x2 := g₂.profileShift
      thinning1 := g₁.toothThinning, thinning2 := g₂.toothThinning
      process := p }

def pair (v : VerifySpec) : PairSpec :=
  PairSpec.shortened { gear1 := v.spec1, gear2 := v.spec2 }

/-- ひとつの角度（度）についての数値の上下界。`α` にも探索上限 `β` にも使う。 -/
structure AngleBounds where
  /-- 元の角度（度）。界の由来を追うために保持する。 -/
  deg : Float
  /-- `π > 3.141592` から得る下界。 -/
  lo : Float
  /-- `π < 3.141593` から得る上界。 -/
  hi : Float
  /-- `θ²` の下界。 -/
  sqLo : Float
  /-- `θ²` の上界。 -/
  sqHi : Float
  /-- `θ³` の下界（`sin` の上界の第 2 項に使う）。 -/
  cubeLo : Float
  /-- `θ³` の上界（`sin` の下界の第 2 項に使う）。 -/
  cubeHi : Float
  /-- `θ⁴` の下界（`cos` の下界の第 3 項）。 -/
  fourLo : Float
  /-- `θ⁴` の上界（`cos` の上界の第 3 項）。 -/
  fourHi : Float
  /-- `θ⁵` の下界（`sin` の下界の第 3 項）。 -/
  fiveLo : Float
  /-- `θ⁵` の上界（`sin` の上界の第 3 項）。 -/
  fiveHi : Float
  /-- `θ⁶` の下界（`cos` の上界の第 4 項。引く側なので下界を使う）。 -/
  sixLo : Float
  /-- `θ⁶` の上界（`cos` の下界の第 4 項）。 -/
  sixHi : Float
  /-- `θ⁷` の上界。`sin` の下界の打ち切り誤差を押さえるだけなので上界のみ。 -/
  sevenHi : Float
  /-- `θ⁸` の上界。`cos` の上界の打ち切り誤差を押さえるだけなので上界のみ。 -/
  eightHi : Float
  /-- `sin θ ≥ θ - θ³/6 + θ⁵/120 - θ⁷/5040`（`sin_ge_septic`）。 -/
  sinLo : Float
  /-- `sin θ ≤ θ - θ³/6 + θ⁵/120`（`sin_le_quintic`）。 -/
  sinHi : Float
  /-- `cos θ ≥ 1 - θ²/2 + θ⁴/24 - θ⁶/720`（`cos_ge_sextic`）。 -/
  cosLo : Float
  /-- `cos θ ≤ 1 - θ²/2 + θ⁴/24 - θ⁶/720 + θ⁸/40320`（`cos_le_octic`）。 -/
  cosHi : Float
  /-- `tan θ ≥ sinLo / cosHi`（商なので分母は上界を使う）。 -/
  tanLo : Float
  /-- `tan θ ≤ sinHi / cosLo`。 -/
  tanHi : Float
  /-- `inv θ = tan θ - θ` の下界。 -/
  invLo : Float
  /-- `inv θ` の上界。 -/
  invHi : Float
  deriving Repr, Inhabited

/-- 度数から上下界をまとめて作る。

**すべての数値義務の出発点。**ここで作った界が予算・作用圧力角・かみあい率まで
伝播し、対応する Lean の定理（`hα_cos_lo` など）として生成ソースに現れる。

## 界の伝播規則

演算ごとに「どちらの界を使うと外へ広がるか」が決まる。この 4 行がすべて。

| 演算 | 下界の作り方 | 上界の作り方 |
|---|---|---|
| `a + b` | `aLo + bLo` | `aHi + bHi` |
| `a - b` | `aLo - bHi` | `aHi - bLo` |
| `a * b`（`a, b > 0`） | `aLo * bLo` | `aHi * bHi` |
| `a / b`（`a, b > 0`） | `aLo / bHi` | `aHi / bLo` |

**引き算と割り算で向きが反転する**のが事故の起きやすい箇所で、`tanLo` が
`cosHi` で割り、`invLo` が `hi` を引いているのはこの規則による。

## 段階

1. **`π` の既知の界から始める。**`3.141592 < π < 3.141593` は Mathlib の
   `Real.pi_gt_d6` / `Real.pi_lt_d6` に対応する。度からラジアンへの換算で
   すでに区間になる。
2. **冪は界どうしを掛ける。**`θ > 0` なので下界どうしの積が下界になる。
   テイラー展開に要る 8 乗まで用意する。
3. **三角関数は級数の打ち切り方向で挟む。**`sin`・`cos` の展開は交代級数
   なので、奇数項で止めれば下から、偶数項で止めれば上から押さえられる。
   各項には**足す側に下界・引く側に上界**（下界を作るとき）を入れる。
   対応する Lean 側の補題名は `AngleBounds` の各フィールドに書いてある。
4. **`tan` と `inv` は商と差なので向きが反転する。** -/
def angleBounds (deg : Float) : AngleBounds :=
  -- 1. 度をラジアンに直す。`3.141592 < π < 3.141593`（`Real.pi_gt_d6` / `pi_lt_d6`）
  --    を使うので、換算した時点ですでに区間になる
  let lo := floorTo 6 (3.141592 * deg / 180.0)      -- θ の下界
  let hi := ceilTo 6 (3.141593 * deg / 180.0)       -- θ の上界
  -- 2. 冪。`θ > 0` なので下界どうし・上界どうしの積でよい。
  --    1 つ下の冪の同じ向きの界から積み上げる（`θ³` の下界は `θ²` の下界 × `θ` の下界）
  let sqLo := floorTo 6 (lo * lo)                   -- θ²
  let sqHi := ceilTo 6 (hi * hi)
  let cubeLo := floorTo 6 (sqLo * lo)               -- θ³
  let cubeHi := ceilTo 6 (sqHi * hi)
  let fourLo := floorTo 6 (sqLo * sqLo)             -- θ⁴
  let fourHi := ceilTo 6 (sqHi * sqHi)
  let fiveLo := floorTo 6 (fourLo * lo)             -- θ⁵
  let fiveHi := ceilTo 6 (fourHi * hi)
  let sixLo := floorTo 6 (fourLo * sqLo)            -- θ⁶
  let sixHi := ceilTo 6 (fourHi * sqHi)
  -- 7 乗・8 乗は打ち切り誤差を押さえるだけなので上界しか要らない
  let sevenHi := ceilTo 6 (sixHi * hi)              -- θ⁷
  let eightHi := ceilTo 6 (fourHi * fourHi)         -- θ⁸
  -- 3. 交代級数の打ち切り。項ごとに符号が違うので、**足す項には下界・引く項には
  --    上界**を入れると全体が下界になる（上界はその逆）
  -- sin θ ≥ θ − θ³/6 + θ⁵/120 − θ⁷/5040   （`sin_ge_septic`）
  let sinLo := floorTo 6 (lo - cubeHi / 6.0 + fiveLo / 120.0 - sevenHi / 5040.0)
  -- sin θ ≤ θ − θ³/6 + θ⁵/120             （`sin_le_quintic`。5 次で止めれば上界）
  let sinHi := ceilTo 6 (hi - cubeLo / 6.0 + fiveHi / 120.0)
  -- cos θ ≥ 1 − θ²/2 + θ⁴/24 − θ⁶/720     （`cos_ge_sextic`）
  let cosLo := floorTo 6 (1.0 - sqHi / 2.0 + fourLo / 24.0 - sixHi / 720.0)
  -- cos θ ≤ 1 − θ²/2 + θ⁴/24 − θ⁶/720 + θ⁸/40320  （`cos_le_octic`）
  let cosHi := ceilTo 6 (1.0 - sqLo / 2.0 + fourHi / 24.0 - sixLo / 720.0 + eightHi / 40320.0)
  -- 4. tan は商なので分母の界が反転する。`0 < α < π/2` で `cos > 0` だから
  --    場合分けは要らない
  let tanLo := floorTo 6 (sinLo / cosHi)
  let tanHi := ceilTo 6 (sinHi / cosLo)
  { deg, lo, hi, sqLo, sqHi, cubeLo, cubeHi, fourLo, fourHi, fiveLo, fiveHi, sixLo, sixHi,
    sevenHi, eightHi, sinLo, sinHi, cosLo, cosHi, tanLo, tanHi,
    -- `inv θ = tan θ - θ`。差なので引く側の界が反転する
    invLo := floorTo 6 (tanLo - hi), invHi := ceilTo 6 (tanHi - lo) }

/-- 圧力角 `α` の上下界。 -/
def alphaB (v : VerifySpec) : AngleBounds := angleBounds v.degrees

def alphaLo (v : VerifySpec) : Float := v.alphaB.lo
def alphaHi (v : VerifySpec) : Float := v.alphaB.hi
def alphaSqHi (v : VerifySpec) : Float := v.alphaB.sqHi
def alphaCubeHi (v : VerifySpec) : Float := v.alphaB.cubeHi
def sinLo (v : VerifySpec) : Float := v.alphaB.sinLo
def alphaSqLo (v : VerifySpec) : Float := v.alphaB.sqLo
def alphaFourHi (v : VerifySpec) : Float := v.alphaB.fourHi
def cosLo (v : VerifySpec) : Float := v.alphaB.cosLo
def cosHi (v : VerifySpec) : Float := v.alphaB.cosHi

def tanLo (v : VerifySpec) : Float := v.alphaB.tanLo
def tanHi (v : VerifySpec) : Float := v.alphaB.tanHi

/-! ### 角度転位（`x₁ + x₂ > 0`）の探索上限 `β`

`inv α_w = inv α + 2(x₁+x₂) tanα/(z₁+z₂)` を中間値の定理で解くために、
`inv β ≥`（右辺の上界）となる角度 `β` を度数で探す。 -/

/-- `inv α_w` の目標値の下界。 -/
def workingInvLo (v : VerifySpec) : Float :=
  let t := if v.x1 + v.x2 ≥ 0.0 then v.tanLo else v.tanHi
  floorTo 6 (v.alphaB.invLo + 2.0 * (v.x1 + v.x2) * t / (v.z1.toFloat + v.z2.toFloat))

/-- 角度転位として扱うか（転位量の和が 0 でない）。 -/
def angleShift (v : VerifySpec) : Bool :=
  (v.x1 + v.x2 > 0.0 || v.x1 + v.x2 < 0.0) && v.workingInvLo > 0.0

/-- `inv α_w` の目標値の上界。転位量の和の符号で使う `tan` の界が変わる。 -/
def workingInvHi (v : VerifySpec) : Float :=
  let t := if v.x1 + v.x2 ≥ 0.0 then v.tanHi else v.tanLo
  ceilTo 6 (v.alphaB.invHi + 2.0 * (v.x1 + v.x2) * t / (v.z1.toFloat + v.z2.toFloat))

/-- Float で解いた作用圧力角（度）。探索の出発点に使う。 -/
def workingAlphaDeg (v : VerifySpec) : Float :=
  v.pair.workingPressureAngle * 180.0 / pi

private def searchBeta : Nat → Float → Float → Option Float
  | 0, _, _ => none
  | n + 1, deg, target =>
    if deg ≥ 57.0 then none
    else if (angleBounds deg).invLo ≥ target then some deg
    else searchBeta n (deg + 0.002) target

/-- 探索上限 `β`（度）。`inv β ≥ inv α_w` となる、`α_w` のすぐ上の角度。 -/
def betaDeg (v : VerifySpec) : Option Float :=
  if v.angleShift then searchBeta 2000 (ceilTo 3 (v.workingAlphaDeg + 0.001)) v.workingInvHi
  else none

/-- 転位による半歯角の増分 `2x tanα/z` の下界。`x` の符号で使う `tan` の界が変わる。 -/
def shiftAngleLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 6 (2.0 * x * (if x ≥ 0.0 then v.tanLo else v.tanHi) / z.toFloat)

/-- 歯先円半径 `r_a = m z/2 + m(1 + x)`。 -/
def tipRad (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  v.module * z.toFloat / 2.0 + v.module * (1.0 + x)

/-- 基円半径の下界 `m z/2 · cos_lo`。 -/
def baseLo (v : VerifySpec) (z : Nat) : Float := v.module * z.toFloat / 2.0 * v.cosLo

/-- 基円半径の上界 `m z/2 · cos_hi`。 -/
def baseHi (v : VerifySpec) (z : Nat) : Float := v.module * z.toFloat / 2.0 * v.cosHi

/-- involute パラメータ上限 `t_max` の上界（大きい側に丸める）。 -/
def tMaxHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let r := v.tipRad z x / v.baseLo z
  ceilTo 6 (Float.sqrt (r * r - 1.0))

/-- 7 次評価 `T³/3 - T⁵/5 + T⁷/7` の方が立方評価より鋭いか（`T ≲ 1.18`）。 -/
def tipUsesSeptic (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  let t := v.tMaxHi z x
  t * t < 1.4

/-- `φ(T)` の上界の候補: 立方・7 次・弦（`T ≤ 1` のときだけ）。一番小さいものを選ぶ。 -/
def phiHiOf (t : Float) : Float × String :=
  let t3 := t * t * t
  let cube := t3 / 3.0
  let sept := t3 / 3.0 - t3 * t * t / 5.0 + t3 * t * t * t * t / 7.0
  let b0 := if sept < cube then (sept, "septic") else (cube, "cube")
  let b1 :=
    if t ≤ 1.0 then
      let chord := t * (1.0 - 3.141592 / 4.0)
      if chord < b0.1 then (chord, "chord") else b0
    else b0
  if t > 0.0 then
    let w := (t - 1.0) / (t + 1.0)
    let w3 := w * w * w
    let w5 := w3 * w * w
    let shift :=
      if t ≥ 1.0 then t - 3.141592 / 4.0 - w + w3 / 3.0 - w5 / 5.0 + w5 * w * w / 7.0
      else t - 3.141592 / 4.0 - w + w3 / 3.0 - w5 / 5.0
    let sname := if t ≥ 1.0 then "shift" else "shift'"
    let b2 := if shift < b1.1 then (shift, sname) else b1
    let invt := t - 3.141592 / 4.0 - (1.0 - 1.0 / t) / 2.0
    if invt < b2.1 then (invt, "invtan") else b2
  else b1

/-- 転位項 `2x tanα/z` の上界。 -/
def shiftAngleHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  ceilTo 6 (2.0 * x * (if x ≥ 0.0 then v.tanHi else v.tanLo) / z.toFloat)

/-- `t_max` の下界（小さい側に丸める）。 -/
def tMaxLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let r := v.tipRad z x / v.baseHi z
  let q := r * r - 1.0
  if q ≤ 0.0 then 0.0 else floorTo 6 (Float.sqrt q)

/-- 半歯角 `ψ` の上界。 -/
def halfAngleHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  ceilTo 6 (3.141593 / (2.0 * z.toFloat) + v.shiftAngleHi z x + v.tanHi - v.alphaLo)

/-- 接線評価 `(t+1)/2 - π/4` の方が交代級数より鋭いか。 -/
def tipUsesTangent (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  let t := v.tMaxLo z x
  let t3 := t * t * t
  (t + 1.0) / 2.0 - 3.141593 / 4.0 > t3 / 3.0 - t3 * t * t / 5.0

/-- `φ(T)` の下界の候補: 交代級数・接線・加法定理の分解。一番大きいものを選ぶ。 -/
def phiLoOf (t : Float) : Float × String :=
  let t3 := t * t * t
  let quint := t3 / 3.0 - t3 * t * t / 5.0
  let tang := (t + 1.0) / 2.0 - 3.141593 / 4.0
  let b0 := if tang > quint then (tang, "tangent") else (quint, "quintic")
  if t > 0.0 then
    let w := (t - 1.0) / (t + 1.0)
    let sh := if t ≥ 1.0 then t - 3.141593 / 4.0 - w else t - 3.141593 / 4.0 - w + w * w * w / 3.0
    let nm := if t ≥ 1.0 then "shift" else "shift'"
    if sh > b0.1 then (sh, nm) else b0
  else b0

/-- `φ(t_max)` の下界。 -/
def tipShiftLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  (phiLoOf (v.tMaxLo z x)).1

/-- どの評価を使うか。 -/
def tipPhiLoKind (v : VerifySpec) (z : Nat) (x : Float) : String :=
  (phiLoOf (v.tMaxLo z x)).2

/-- `φ(t_max)` の上界（立方評価と 7 次評価の小さい方）。 -/
def tipShiftHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  (phiHiOf (v.tMaxHi z x)).1

/-- どの評価を使うか。 -/
def tipPhiKind (v : VerifySpec) (z : Nat) (x : Float) : String :=
  (phiHiOf (v.tMaxHi z x)).2

/-- 半歯角 `ψ = π/(2z) + 2x tanα/z + inv α` の下界。 -/
def halfAngleLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 6 (3.141592 / (2.0 * z.toFloat) + v.shiftAngleLo z x + v.sinLo / v.cosHi - v.alphaHi)

/-- かみあい長さの片側 `√(r_a² - r_b²)` の下界。 -/
def approachLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  floorTo 6 (Float.sqrt (v.tipRad z x * v.tipRad z x - v.baseHi z * v.baseHi z))

/-- フォーム点の作用線上の位置 `r_p sin α − m(1−x)/sin α` の上界。

`sin α` の上界ひとつで両方の項が安全側に倒れる（第 1 項は大きく、
引く側の第 2 項は小さくなる）。 -/
def formPosHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  ceilTo 6 (v.module * z.toFloat / 2.0 * v.alphaB.sinHi -
    v.module * (1.0 - x) / v.alphaB.sinHi)

/-- 基礎円ピッチ `p_b = π m cos α` の下界。 -/
def basePitchLo (v : VerifySpec) : Float := floorTo 6 (3.141592 * v.module * v.cosLo)

/-- かみあい長さの片側 `√(r_a² - r_b²)` の上界（標準・高さ転位）。 -/
def approachHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let q := v.tipRad z x * v.tipRad z x - v.baseLo z * v.baseLo z
  if q ≤ 0.0 then 0.0 else ceilTo 6 (Float.sqrt q)

/-- 基礎円ピッチ `p_b = π m cos α` の上界。 -/
def basePitchHi (v : VerifySpec) : Float := ceilTo 6 (3.141593 * v.module * v.cosHi)

/-! ### 公差の 2 チャンネル

半径方向（頂隙）と円周方向（バックラッシュ）は効き方がまったく違うので、
別々に判定する。 -/

/-- 半径方向の上限 `L_max = m/4`（標準歯ペア）。 -/
def radialToleranceMax (v : VerifySpec) : Float := v.module / 4.0

/-- 円周方向に効く歯厚予算の係数 `2`。

`GearMesh2D` 側の `le_backlashAt_of_actual_flanks`（`Tolerance/ActualFlank.lean`）の
`2 * (L / cos α)` と対応する。現物のフランクから出発すると横断性が弧長の上界
`r_p |Δ| ≤ L / cos α` を直接くれるので、左右で足して係数 `2`。

距離を経由する古い鎖（`curveToothThicknessBudgetTight = 2π/3 · L`）は、弧長 → 弦 →
弧長の往復で `π/3 ≈ 1.047` 倍だけ損をしていた。係数が `2` なら Float でも厳密に
表せるので丸めが要らない。 -/
def toothThicknessCoeff : Float := 2.0

/-- 歯形公差 `L_profile`（歯面の法線方向）がピッチ円上で作る周方向のずれ。

`Tolerance/Transversality.lean` の `pitchCircle_shift_le_of_dist_le` により
`L / cos α`。`cos α` は下界で割って安全側（大きい側）に丸める。 -/
def crossShift1 (v : VerifySpec) : Float := ceilTo 6 (v.process.lProfile1 / v.alphaB.cosLo)

def crossShift2 (v : VerifySpec) : Float := ceilTo 6 (v.process.lProfile2 / v.alphaB.cosLo)

/-- 偏心量の和 `e₁ + e₂` [mm]。 -/
def eccentricitySum (v : VerifySpec) : Float :=
  v.process.eccentricity1 + v.process.eccentricity2

/-- **実効的な中心距離の最悪側**（穴の公差に偏心の縮む側を足したもの）。

`Δa_min` はハウジングの公差だが、かみ合う瞬間の中心距離はそれだけで決まらない。
偏心した歯車は 1 回転のあいだに実効中心距離を `±(e₁ + e₂)` 振るので、
証明が前提にすべき下端は `Δa_min − (e₁ + e₂)` である。 -/
def effDeltaAMin (v : VerifySpec) : Float :=
  v.process.deltaAMin - v.eccentricitySum

/-- 実効的な中心距離の最良側。**上界にも同じだけ入れないと不健全になる**——
偏心は縮める側だけでなく広げる側にも振れるので、広がる側を見落とすと
`j ≤ j_max` を実際より甘い前提で通してしまう。 -/
def effDeltaAMax (v : VerifySpec) : Float :=
  v.process.deltaAMax + v.eccentricitySum

/-- 予算判定に使う `tan α` の界（`Δa` の符号で入れ替わる）。

`Δa ≥ 0` なら `2Δa tanα` は正の寄与なので小さい側、`Δa < 0` なら負の寄与なので
大きい側を取ると安全側に倒れる。判定（`backlashOk`）と表示（`profileToleranceBudget`）
で基準を揃えるため、両方ともこれを使う。 -/
def backlashTan (v : VerifySpec) : Float :=
  if v.effDeltaAMin ≥ 0.0 then v.tanLo else v.tanHi

/-- 中心距離 `a` での作用圧力角 `α_w`（`cos α_w = a₀ cos α / a`）。

`GearMesh2D/Tolerance/WorkingBacklash.lean` の
`exists_workingPressureAngle_of_centerDistance` に対応する。 -/
def workingAlphaAt (v : VerifySpec) (deltaA : Float) : Float :=
  let a0 := v.module * (v.z1 + v.z2).toFloat / 2.0
  Float.acos (a0 * Float.cos v.spec1.alpha / (a0 + deltaA))

/-- 中心距離の項の **厳密値** `2 a (inv α_w − inv α)`。 -/
def centerDistanceTermExact (v : VerifySpec) (deltaA : Float) : Float :=
  let a := v.module * (v.z1 + v.z2).toFloat / 2.0 + deltaA
  2.0 * a * (GearSpec.invFn (workingAlphaAt v deltaA) - GearSpec.invFn v.spec1.alpha)

/-- 標準中心距離 `a₀ = m(z₁+z₂)/2`（`centerDist` の前方参照を避けた版）。 -/
def refCenterDist (v : VerifySpec) : Float := v.module * (v.z1 + v.z2).toFloat / 2.0

/-- `cos α_w` の上界。

`cos α_w = a₀ cos α / a` は `a` について単調減少なので、**`a` が最小のとき最大**に
なる。分子は上界（`cosHi`）、分母は最小（`effDeltaAMin` 側）を取る——商の規則で
分母には逆向きの界が要る。 -/
def workingCosHi (v : VerifySpec) : Float :=
  let a0 := v.refCenterDist
  ceilTo 6 (a0 * v.alphaB.cosHi / (a0 + v.effDeltaAMin))

/-- `cos α_w` の下界。上界の裏返しで、分子は `cosLo`、分母は最大の `a` を取る。 -/
def workingCosLo (v : VerifySpec) : Float :=
  let a0 := v.refCenterDist
  floorTo 6 (a0 * v.alphaB.cosLo / (a0 + v.effDeltaAMax))

private def searchBelowCos : Nat → Float → Float → Float
  | 0, deg, _ => deg
  | n + 1, deg, target =>
    if deg ≤ 0.05 then 0.05
    else if (angleBounds deg).cosLo ≥ target then deg
    else searchBelowCos n (floorTo 4 (deg - 0.0001)) target

private def searchAboveCos : Nat → Float → Float → Float
  | 0, deg, _ => deg
  | n + 1, deg, target =>
    if deg ≥ 89.0 then 89.0
    else if (angleBounds deg).cosHi ≤ target then deg
    else searchAboveCos n (ceilTo 4 (deg + 0.0001)) target

/-- `α_w` を下から挟む角度 `γ_w`（度）。

`α_w` は `inv` の逆解なので閉じた式で書けない。そこで **`cos` の単調性で挟む**：
`cos γ_w ≥ cos α_w` なら `γ_w ≤ α_w` である。`acos` の Float 値から 0.0001° ずつ
下げて、`angleBounds` が出す `cosLo` が目標を超える角度を探す。探索が当たったか
どうかは Lean 側で検証されるので、外れても不健全にはならない（証明が通らない）。 -/
def gammaWDeg (v : VerifySpec) : Float :=
  let c := v.workingCosHi
  searchBelowCos 400 (floorTo 4 (Float.acos c * 180.0 / pi)) c

/-- `α_w` を上から挟む角度 `β_w`（度）。 -/
def betaWDeg (v : VerifySpec) : Float :=
  let c := v.workingCosLo
  searchAboveCos 400 (ceilTo 4 (Float.acos c * 180.0 / pi)) c

/-- `inv α_w − inv α` の下界。

差なので引く側には上界（`alphaB.invHi`）を使う。`Δa_min ≥ 0`、つまり中心距離が
決して縮まないなら `α_w ≥ α` が直ちに言えるので、探索を経ずに `0` でよい
（このとき `γ_w` の探索は走らない）。 -/
def invDiffLo (v : VerifySpec) : Float :=
  if v.effDeltaAMin ≥ 0.0 then 0.0
  else floorTo 6 ((angleBounds v.gammaWDeg).invLo - v.alphaB.invHi)

/-- `inv α_w − inv α` の上界。下界の裏返し。 -/
def invDiffHi (v : VerifySpec) : Float :=
  if v.effDeltaAMax ≤ 0.0 then 0.0
  else ceilTo 6 ((angleBounds v.betaWDeg).invHi - v.alphaB.invLo)

/-- 中心距離の項 `2 a (inv α_w − inv α)` の下界。

**`a` の端は括弧の中の符号で選ぶ。**`I < 0` なら `a` を大きくするほど積が
小さくなるので `a` の上端を、`I ≥ 0` なら下端を取る。積の界の規則は
「両方が正」を前提にしているので、負になりうる因子があるときはこうして
場合分けする。ここを機械的に `Lo × Lo` にすると不健全になる。 -/
def centerDistanceTermLo (v : VerifySpec) : Float :=
  let I := v.invDiffLo
  let a := if I < 0.0 then v.refCenterDist + v.effDeltaAMax
           else v.refCenterDist + v.effDeltaAMin
  floorTo 6 (2.0 * a * I)

/-- 中心距離の項の上界。下界と同じ理由で `a` の端を符号で選ぶ（向きは逆）。 -/
def centerDistanceTermHi (v : VerifySpec) : Float :=
  let J := v.invDiffHi
  let a := if J > 0.0 then v.refCenterDist + v.effDeltaAMax
           else v.refCenterDist + v.effDeltaAMin
  ceilTo 6 (2.0 * a * J)

/-- `a / a₀` の下界・上界。`a₀` は設計から決まる厳密値なので割り算の向きは効かない。 -/
def centerRatioLo (v : VerifySpec) : Float :=
  floorTo 6 ((v.refCenterDist + v.effDeltaAMin) / v.refCenterDist)

def centerRatioHi (v : VerifySpec) : Float :=
  ceilTo 6 ((v.refCenterDist + v.effDeltaAMax) / v.refCenterDist)

/-- 中心距離の項の **一次近似** `2 Δa tan α`（比較用に残してある）。 -/
def centerDistanceTermLinear (v : VerifySpec) (deltaA : Float) : Float :=
  2.0 * deltaA * Float.tan v.spec1.alpha

/-- 上限の判定に使う `tan α` の界。`Δa_max ≥ 0` なら大きい側が安全側。 -/
def backlashTanHi (v : VerifySpec) : Float :=
  if v.effDeltaAMax ≥ 0.0 then v.tanHi else v.tanLo

/-- 円周方向の予算を **歯形公差** で表したもの
`(Δs₁ + Δs₂ + 2Δa tanα − f_p₁ − f_p₂) · 3 cos α / (2π)`。

`L₁ + L₂` がこれ以下ならバックラッシュは正（噛み込まない）。係数 `2` は左右の
フランクの寄与、`cos α` は歯面の法線方向から周方向への換算（横断性）。 -/
def profileToleranceBudget (v : VerifySpec) : Float :=
  let p := v.process
  let slack := (p.backlashMin - v.centerDistanceTermLo) / v.centerRatioLo
  (v.thinning1 + v.thinning2 - p.fp1 - p.fp2 - slack) * v.alphaB.cosLo /
    toothThicknessCoeff

/-- 半径方向の公差が `L_max` 以内か。 -/
def radialToleranceOk (v : VerifySpec) : Bool :=
  v.process.lRadial ≤ v.radialToleranceMax

/-- 周方向のずれが半径以下か（実測歯厚の定理が要求する `L ≤ r_p`）。 -/
def profileLeRadiusOk (v : VerifySpec) : Bool :=
  v.crossShift1 ≤ v.spec1.pitchRadius && v.crossShift2 ≤ v.spec2.pitchRadius

/-- 誤差予算 `2·(L₁+L₂)/cos α + f_p₁ + f_p₂`（歯厚に効く分の和）。 -/
def toothThicknessBudget (v : VerifySpec) : Float :=
  let p := v.process
  toothThicknessCoeff * (v.crossShift1 + v.crossShift2) + p.fp1 + p.fp2

/-- 歯厚の項 `Δs − 予算`（比が掛かる中身の下側）。 -/
def thicknessBracketLo (v : VerifySpec) : Float :=
  v.thinning1 + v.thinning2 - v.toothThicknessBudget

/-- 歯厚の項 `Δs + 予算`（上側）。 -/
def thicknessBracketHi (v : VerifySpec) : Float :=
  v.thinning1 + v.thinning2 + v.toothThicknessBudget

/-- 保証されるバックラッシュの下界 `(a/a₀)(Δs − 予算) + 2a(inv α_w − inv α)`。

`GearMesh2D/Tolerance/WorkingBacklash.lean` の厳密形。中心距離の項は線形近似
ではなく、`cos α_w = a₀ cos α / a` を数値で挟んで評価する。 -/
def backlashLoBound (v : VerifySpec) : Float :=
  v.centerRatioLo * v.thicknessBracketLo + v.centerDistanceTermLo

/-- バックラッシュの上界。 -/
def backlashHiBound (v : VerifySpec) : Float :=
  v.centerRatioHi * v.thicknessBracketHi + v.centerDistanceTermHi

/-- 下界を満たすのに要る歯厚減少の合計 `Δs₁ + Δs₂` の最小値。

`ratio_lo (Δs − 予算) + 中心距離の項 ≥ j_min` を `Δs` について解いたもの。 -/
def thinningRequired (v : VerifySpec) : Float :=
  v.toothThicknessBudget +
    (v.process.backlashMin - v.centerDistanceTermLo) / v.centerRatioLo

/-- 上界を満たせる歯厚減少の合計の最大値（`j_max` 未指定なら上限なし）。 -/
def thinningAllowed (v : VerifySpec) : Float :=
  if v.process.backlashMax == 0.0 then 1.0e9
  else (v.process.backlashMax - v.centerDistanceTermHi) / v.centerRatioHi -
    v.toothThicknessBudget

/-- **上下の条件を同時に満たす `Δs` が存在するか。**

存在しなければ、歯厚減少をどう選んでも設計は成立しない。条件は実質
`2 × 予算 ≤ j_max − j_min`（比と中心距離の項の差を除けば）。 -/
def thinningFeasible (v : VerifySpec) : Bool :=
  v.thinningRequired ≤ v.thinningAllowed

/-- 円周方向の下側の条件（既定では `j ≥ 0`、噛み込まないこと）。 -/
def backlashOk (v : VerifySpec) : Bool :=
  v.profileLeRadiusOk && 0.0 ≤ v.thicknessBracketLo &&
    v.process.backlashMin ≤ v.backlashLoBound

/-- 円周方向の上側の条件（`j_max` が指定されたときだけ）。 -/
def backlashMaxOk (v : VerifySpec) : Bool :=
  v.process.backlashMax == 0.0 || v.backlashHiBound ≤ v.process.backlashMax

/-- 許せる中心距離の最悪側 `Δa_min`。

`2 Δa tanα ≥ π(L₁+L₂) + f_p₁ + f_p₂ - Δs₁ - Δs₂` を `Δa` について解いた値で、
指定した `Δa_min` がこれ以上なら噛み込まない。右辺の符号で `tan α` の界を
入れ替える（安全側に倒すため）。 -/
def centerDistanceBudget (v : VerifySpec) : Float :=
  let p := v.process
  let need := v.toothThicknessBudget + p.backlashMin - v.thinning1 - v.thinning2
  -- 中心距離は表示上は一次近似で解く（厳密形は `a` について閉じた式にならない）
  need / (2.0 * (if need ≥ 0.0 then v.tanLo else v.tanHi)) + v.eccentricitySum

/-- 中心距離の指定が予算に収まっているか。 -/
def centerDistanceOk (v : VerifySpec) : Bool :=
  v.centerDistanceBudget ≤ v.process.deltaAMin

/-- 工程の誤差がひとつでも指定されているか（全部 0 なら公差の欄を出さない）。 -/
def hasProcess (v : VerifySpec) : Bool :=
  let p := v.process
  p.lRadial != 0.0 || p.lProfile1 != 0.0 || p.lProfile2 != 0.0 ||
    p.deltaAMin != 0.0 || p.fp1 != 0.0 || p.fp2 != 0.0 ||
    p.jisGrade != 0 || p.backlashTable != 0 || p.deltaAMax != 0.0 || p.backlashMin != 0.0 ||
    p.eccentricity1 != 0.0 || p.eccentricity2 != 0.0 ||
    p.backlashMax != 0.0 || v.thinning1 != 0.0 || v.thinning2 != 0.0

/-- 公差の欄（半径方向・歯形・中心距離の 3 本）。

`L_profile` の行は 2 枚の歯車の和で見る（定理が `L₁ + L₂` で効くため）。 -/
def toleranceLines (v : VerifySpec) : Array ToleranceLine :=
  let p := v.process
  #[{ label := "L_radial", rel := "≤", limit := v.radialToleranceMax
      value := p.lRadial, ok := v.radialToleranceOk, note := "m/4" },
    { label := "L_profile", rel := "≤", limit := v.profileToleranceBudget
      value := p.lProfile1 + p.lProfile2, ok := v.backlashOk
      note := "(Δs + 2Δa tanα − f_p − j_min)·cos α/2" },
    { label := "Δa_min", rel := "≥", limit := v.centerDistanceBudget
      value := p.deltaAMin, ok := v.centerDistanceOk
      note := if v.eccentricitySum == 0.0 then
          "(2·L_profile/cos α + f_p + j_min − Δs)/(2 tanα)"
        else s!"同左 + 偏心 {v.eccentricitySum}（実効 Δa = {v.effDeltaAMin}〜{v.effDeltaAMax}）" },
    { label := "j（下界）", rel := "≥", limit := p.backlashMin
      value := v.backlashLoBound, ok := v.backlashOk
      note := "Δs − 予算 + 2Δa_min tanα" }] ++
    (if p.backlashMax == 0.0 then #[] else
      #[{ label := "j（上界）", rel := "≤", limit := p.backlashMax
          value := v.backlashHiBound, ok := v.backlashMaxOk
          note := "Δs + 予算 + 2Δa_max tanα" },
        { label := "Δs の可能域", rel := "≤", limit := v.thinningAllowed
          value := v.thinningRequired, ok := v.thinningFeasible
          note := "下界に要る Δs ≤ 上界が許す Δs" }])

/-- 標準中心距離 `a₀ = m(z₁+z₂)/2`。 -/
def centerDist (v : VerifySpec) : Float := v.module * (v.z1 + v.z2).toFloat / 2.0

private def searchGamma : Nat → Float → Float → Float
  | 0, deg, _ => deg
  | n + 1, deg, target =>
    if deg ≤ 0.1 then 0.1
    else if (angleBounds deg).invHi ≤ target then deg
    else searchGamma n (deg - 0.002) target

/-- 探索下限 `γ`（度）。`inv γ ≤ inv α_w` となる、`α_w` のすぐ下の角度。 -/
def gammaDeg (v : VerifySpec) : Float :=
  if v.angleShift then searchGamma 2000 (floorTo 3 (v.workingAlphaDeg - 0.001)) v.workingInvLo
  else 0.1

/-- 作用中心距離 `a_w = a₀ cos α / cos α_w` の下界（`cos α_w ≤ cos γ`）。 -/
def workingCdLo (v : VerifySpec) : Float :=
  floorTo 6 (v.centerDist * v.cosLo / (angleBounds v.gammaDeg).cosHi)

/-- 作用中心距離の上界（`cos α_w ≥ cos β`）。 -/
def workingCdHi (v : VerifySpec) : Float :=
  match v.betaDeg with
  | none => v.centerDist
  | some bd => ceilTo 6 (v.centerDist * v.cosHi / (angleBounds bd).cosLo)

/-- 角度転位で `Δy` を施した歯先円半径 `r_p + m(1+x) - m Σx + (a_w - a₀)` の下界。 -/
def shortTipRadLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  v.module * z.toFloat / 2.0 + v.module * (1.0 + x) - v.module * (v.x1 + v.x2)
    + (v.workingCdLo - v.centerDist)

/-- 同、上界。 -/
def shortTipRadHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  v.module * z.toFloat / 2.0 + v.module * (1.0 + x) - v.module * (v.x1 + v.x2)
    + (v.workingCdHi - v.centerDist)

/-- 歯末のたけ減少 `Δy = Σx - (a_w - a₀)/m` の下界。 -/
def shiftAngleDyLo (v : VerifySpec) : Float :=
  floorTo 6 (v.x1 + v.x2 - (v.workingCdHi - v.centerDist) / v.module)

/-- 同、上界。 -/
def shiftAngleDyHi (v : VerifySpec) : Float :=
  ceilTo 6 (v.x1 + v.x2 - (v.workingCdLo - v.centerDist) / v.module)

/-- 角度転位歯車の `t_max` の上界。 -/
def shortTMaxHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let r := v.shortTipRadHi z x / v.baseLo z
  ceilTo 6 (Float.sqrt (r * r - 1.0))

/-- 角度転位歯車の `√(r_a² - r_b²)` の下界。 -/
def shortApproachLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let ra := v.shortTipRadLo z x
  let q := ra * ra - v.baseHi z * v.baseHi z
  if q ≤ 0.0 then 0.0 else floorTo 6 (Float.sqrt q)

/-- 角度転位歯車の `√(r_a² - r_b²)` の上界。 -/
def shortApproachHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let ra := v.shortTipRadHi z x
  let q := ra * ra - v.baseLo z * v.baseLo z
  if q ≤ 0.0 then 0.0 else ceilTo 6 (Float.sqrt q)

/-- 角度転位歯車の `φ(t_max)` の上界。 -/
def shortTipShiftHi (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  (phiHiOf (v.shortTMaxHi z x)).1

/-- 角度転位歯車でどの評価を使うか。 -/
def shortTipPhiKind (v : VerifySpec) (z : Nat) (x : Float) : String :=
  (phiHiOf (v.shortTMaxHi z x)).2

/-- 角度転位歯車の `t_max` の下界。 -/
def shortTMaxLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  let r := v.shortTipRadLo z x / v.baseHi z
  let q := r * r - 1.0
  if q ≤ 0.0 then 0.0 else floorTo 6 (Float.sqrt q)

/-- 角度転位歯車の `φ(t_max)` の下界（交代級数と接線評価の大きい方）。 -/
def shortTipShiftLo (v : VerifySpec) (z : Nat) (x : Float) : Float :=
  (phiLoOf (v.shortTMaxLo z x)).1

/-- どの評価を使うか。 -/
def shortTipPhiLoKind (v : VerifySpec) (z : Nat) (x : Float) : String :=
  (phiLoOf (v.shortTMaxLo z x)).2

/-- 角度転位歯車で接線評価の方が鋭いか。 -/
def shortTipUsesTangent (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  let t := v.shortTMaxLo z x
  let t3 := t * t * t
  (t + 1.0) / 2.0 - 3.141593 / 4.0 > t3 / 3.0 - t3 * t * t / 5.0

/-- 角度転位でも「歯先が尖る」を証明できるか。 -/
def shortTipPointedProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  v.angleShift && v.cosLo > 0.0 && v.baseHi z > 0.0 &&
    v.shortTipRadLo z x > v.baseHi z &&
    v.halfAngleHi z x ≤ v.shortTipShiftLo z x

/-- 角度転位でも「歯先が尖らない」を証明できるか。 -/
def shortTipProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  v.angleShift && v.cosLo > 0.0 && v.baseLo z > 0.0 &&
    v.shortTipRadLo z x > v.baseHi z &&
    v.shortTipShiftHi z x < v.halfAngleLo z x

/-- 角度転位でも「かみあい率 < 1」を証明できるか。 -/
def shortRatioBelowProvable (v : VerifySpec) : Bool :=
  v.angleShift && v.cosLo > 0.0 &&
    v.shortApproachHi v.z1 v.x1 + v.shortApproachHi v.z2 v.x2 -
      v.workingCdLo * (angleBounds v.gammaDeg).sinLo < v.basePitchLo

/-- 角度転位でも「かみあい率 ≥ 1」を証明できるか。 -/
def shortRatioProvable (v : VerifySpec) : Bool :=
  match v.betaDeg with
  | none => false
  | some bd =>
    v.angleShift && v.cosLo > 0.0 &&
      v.shortTipRadLo v.z1 v.x1 > v.baseHi v.z1 &&
      v.shortTipRadLo v.z2 v.x2 > v.baseHi v.z2 &&
      v.basePitchHi ≤ v.shortApproachLo v.z1 v.x1 + v.shortApproachLo v.z2 v.x2 -
        v.workingCdHi * (angleBounds bd).sinHi

/-- **トロコイド干渉なしを Lean で証明できるか**（標準・高さ転位）。

相手の歯先が作用線上でフォーム点より手前で終わること。両方向に要る。
`approachLength` は歯先までの長さで歯元のトロコイドまで含んでいるので、
これを確かめないと `ε ≥ 1` は接触が途切れないことの十分条件にならない。 -/
def filletProvable (v : VerifySpec) : Bool :=
  !v.angleShift && v.alphaB.sinLo > 0.0 && v.x1 ≤ 1.0 && v.x2 ≤ 1.0 &&
    v.approachHi v.z2 v.x2 + v.formPosHi v.z1 v.x1 ≤ v.centerDist * v.sinLo &&
    v.approachHi v.z1 v.x1 + v.formPosHi v.z2 v.x2 ≤ v.centerDist * v.sinLo

/-- **角度転位でトロコイド干渉なしを証明できるか。**

`a_w sin α_w` は下界（`workingCdLo × sin γ`）で押さえる。 -/
def shortFilletProvable (v : VerifySpec) : Bool :=
  let sLo := (angleBounds v.gammaDeg).sinLo
  let aw := v.workingCdLo
  v.angleShift && sLo > 0.0 && aw > 0.0 && v.x1 ≤ 1.0 && v.x2 ≤ 1.0 &&
    v.shortApproachHi v.z2 v.x2 + v.formPosHi v.z1 v.x1 ≤ aw * sLo &&
    v.shortApproachHi v.z1 v.x1 + v.formPosHi v.z2 v.x2 ≤ aw * sLo

def standard (v : VerifySpec) : Bool := v.x1 == 0.0 && v.x2 == 0.0

def cosProvable (v : VerifySpec) : Bool := 1.0 - v.alphaHi * v.alphaHi / 2.0 ≥ 0.75

/-- 転位量の和が 0（高さ転位ペア）。標準中心距離の定理がそのまま使える。

**厳密等値でよい理由**: 真なら `x₂ == -x₁` が Float として厳密に成り立つので、
生成する Lean ソースで歯車 2 の転位量を `-x₁` と書いても設計が入れ替わらない
（`xArg2`）。許容誤差を入れると、利用者が書いた `x₂` と違う値を検証してしまう。

偽になっても不健全ではなく、角度転位の経路（作用圧力角を探索する）に落ちるだけ。
ただし「打ち消すつもりが打ち消せていない」ときは分かりにくいので、
`shiftSumNearZero` で検出して助言を出す。 -/
def shiftSumZero (v : VerifySpec) : Bool := v.x1 + v.x2 == 0.0

/-- 転位量の和がゼロのつもりで、ちょうど打ち消せていない疑いがあるか。

`x₁ + x₂` が 0 ではないが設計の分解能よりずっと小さいとき。角度転位の経路に
落ちて分かりにくい失敗になるので、その旨を出す。 -/
def shiftSumNearZero (v : VerifySpec) : Bool :=
  let sum := v.x1 + v.x2
  sum != 0.0 && (if sum < 0.0 then -sum else sum) < 1.0e-9

/-- 切下げ限界 `2(1 - x) ≤ z sin²α` を `sin α ≥ sin_lo` で示せるか。 -/
def noUndercutProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  z.toFloat * v.sinLo * v.sinLo ≥ 2.0 * (1.0 - x)

/-- 逆に「切下げが起きる」を `sin α ≤ sin_hi` で示せるか。 -/
def undercutProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  z.toFloat * v.alphaB.sinHi * v.alphaB.sinHi < 2.0 * (1.0 - x)

/-- 「歯先が尖らない」を Lean で証明できるか（`t_max³/3 < ψ` が数値で通るか）。 -/
def tipProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  !v.angleShift && v.cosLo > 0.0 && v.baseLo z > 0.0 &&
    v.tipShiftHi z x < v.halfAngleLo z x

/-- 逆に「歯先が尖る」を Lean で証明できるか。 -/
def tipPointedProvable (v : VerifySpec) (z : Nat) (x : Float) : Bool :=
  !v.angleShift && v.cosLo > 0.0 && v.baseHi z > 0.0 &&
    v.halfAngleHi z x ≤ v.tipShiftLo z x

/-- 「かみあい率 < 1」を Lean で証明できるか（標準・高さ転位）。 -/
def ratioBelowProvable (v : VerifySpec) : Bool :=
  !v.angleShift && v.cosLo > 0.0 &&
    v.approachHi v.z1 v.x1 + v.approachHi v.z2 v.x2 - v.centerDist * v.sinLo < v.basePitchLo

/-- 「かみあい率 ≥ 1」を Lean で証明できるか。 -/
def ratioProvable (v : VerifySpec) : Bool :=
  !v.angleShift && v.cosLo > 0.0 &&
    v.baseHi v.z1 * v.baseHi v.z1 < v.tipRad v.z1 v.x1 * v.tipRad v.z1 v.x1 &&
    v.baseHi v.z2 * v.baseHi v.z2 < v.tipRad v.z2 v.x2 * v.tipRad v.z2 v.x2 &&
    v.basePitchHi ≤ v.approachLo v.z1 v.x1 + v.approachLo v.z2 v.x2 -
      v.centerDist * v.alphaB.sinHi

end VerifySpec

/-- 証明義務ひとつ。 -/
structure Goal where
  /-- 表示名。 -/
  label : String
  /-- 数式での主張。 -/
  statement : String
  /-- Lean で確かめるソース（1 コマンド）。空なら Lean では確かめない。 -/
  src : String
  /-- Float 側の判定。 -/
  ok : Bool
  /-- 数値の内訳。 -/
  detail : String
  /-- 満たすために足りないもの（満たしているなら空）。 -/
  fix : String
  deriving Repr, Inhabited

/-- 義務ひとつの検査結果。`leanOk` が `none` なら Lean では確かめていない。 -/
structure GoalResult where
  goal : Goal
  /-- `none` なら Lean では確かめていない（数値のみ）。 -/
  leanOk : Option Bool := none
  /-- Lean 側のエラーメッセージ。 -/
  err : Option String := none
  deriving Inhabited

/-- 表示記号。`✔` は Lean で証明済み、`·` は数値のみ、`✘` は不成立、`⚠` は確かめられず。 -/
def GoalResult.mark (r : GoalResult) : String :=
  if !r.goal.ok then "✘"
  else match r.leanOk with
    | some true => "✔"
    | some false => "⚠"
    | none => "·"

/-- 検証プラン: 前提（必ず通す）と証明義務。 -/
structure VerifyPlan where
  prelude : Array String
  goals : Array Goal
  deriving Inhabited

/-- 最小転位量 `x_min = 1 - z sin²α/2`（`minProfileShift`）。 -/
def minProfileShift (z : Nat) (alpha : Float) : Float :=
  1.0 - z.toFloat * alpha.sin * alpha.sin / 2.0

/-- 歯先が尖らないことの `refine` 行（`φ` の評価の種類で補題が変わる）。 -/
def tipRefine (kind gname T B : String) : String :=
  match kind with
  | "chord" =>
    s!"toothTipNotPointed_of_bounds_chord {gname} (T := {T}) (B := {B}) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)"
  | "shift" =>
    s!"toothTipNotPointed_of_bounds_shift {gname} (T := {T}) (B := {B}) (Q := 3.141592)
    (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)"
  | "shift'" =>
    s!"toothTipNotPointed_of_bounds_shift' {gname} (T := {T}) (B := {B}) (Q := 3.141592)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)"
  | "invtan" =>
    s!"toothTipNotPointed_of_bounds_invtan {gname} (T := {T}) (B := {B}) (Q := 3.141592)
    (by norm_num) ?_ ?_ (by linarith [Real.pi_gt_d6]) (by norm_num)"
  | "septic" =>
    s!"toothTipNotPointed_of_bounds_septic {gname} (T := {T}) (B := {B})
    (by norm_num) ?_ ?_ (by norm_num)"
  | _ =>
    s!"toothTipNotPointed_of_bounds {gname} (T := {T}) (B := {B})
    (by norm_num) ?_ ?_ (by norm_num)"

/-- 歯先が尖ることの `refine` 行。 -/
def tipPointedRefine (kind gname T B : String) : String :=
  match kind with
  | "shift" =>
    s!"not_toothTipNotPointed_of_bounds_shift {gname} (T := {T}) (B := {B}) (Q := 3.141593)
    (by norm_num) ?_ ?_ (by linarith [Real.pi_lt_d6]) (by norm_num)"
  | "shift'" =>
    s!"not_toothTipNotPointed_of_bounds_shift' {gname} (T := {T}) (B := {B}) (Q := 3.141593)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith [Real.pi_lt_d6]) (by norm_num)"
  | "tangent" =>
    s!"not_toothTipNotPointed_of_bounds_tangent {gname} (T := {T}) (B := {B}) (Q := 3.141593)
    (by norm_num) ?_ ?_ (by linarith [Real.pi_lt_d6]) (by norm_num)"
  | _ =>
    s!"not_toothTipNotPointed_of_bounds {gname} (T := {T}) (B := {B})
    (by norm_num) ?_ ?_ (by norm_num)"

/-- 生成した各コマンドに付ける `open`（単体でエラボレートできるようにする）。 -/
def withOpens (src : String) : String :=
  if src.isEmpty then src else "open GearMesh2D GearMesh2D.GearProfile in\n" ++ src

/-- ひとつの角度についての前提一式（`π`・`sin`・`cos`・`tan`・`inv` の上下界）。

`sym` は Lean 側での記号（`α` / `β`）、`defLine` はその定義コマンド。
定理名は `h{sym}_lo` のように記号を含めるので、`α` と `β` で衝突しない。 -/
def angleBlock (sym : String) (defLine : String) (b : VerifySpec.AngleBounds) : Array String :=
  let lo := fmtR b.lo
  let hi := fmtR b.hi
  #[defLine,
s!"theorem h{sym}_pos : 0 < {sym} := by unfold {sym}; linarith [Real.pi_pos]",
s!"theorem h{sym}_lt : {sym} < Real.pi / 2 := by unfold {sym}; linarith [Real.pi_pos]",
s!"theorem h{sym}_lo : ({lo} : ℝ) ≤ {sym} := by unfold {sym}; linarith [Real.pi_gt_d6]",
s!"theorem h{sym}_hi : {sym} ≤ ({hi} : ℝ) := by unfold {sym}; linarith [Real.pi_lt_d6]",
s!"theorem h{sym}_sq_hi : {sym} ^ 2 ≤ ({fmtR b.sqHi} : ℝ) :=
  calc {sym} ^ 2 = {sym} * {sym} := by ring
    _ ≤ ({hi} : ℝ) * ({hi} : ℝ) := mul_le_mul h{sym}_hi h{sym}_hi h{sym}_pos.le (by norm_num)
    _ ≤ ({fmtR b.sqHi} : ℝ) := by norm_num",
s!"theorem h{sym}_sq_lo : ({fmtR b.sqLo} : ℝ) ≤ {sym} ^ 2 :=
  calc ({fmtR b.sqLo} : ℝ) ≤ ({lo} : ℝ) * ({lo} : ℝ) := by norm_num
    _ ≤ {sym} * {sym} := mul_le_mul h{sym}_lo h{sym}_lo (by norm_num) h{sym}_pos.le
    _ = {sym} ^ 2 := by ring",
s!"theorem h{sym}_cube_hi : {sym} ^ 3 ≤ ({fmtR b.cubeHi} : ℝ) :=
  calc {sym} ^ 3 = {sym} ^ 2 * {sym} := by ring
    _ ≤ ({fmtR b.sqHi} : ℝ) * ({hi} : ℝ) :=
      mul_le_mul h{sym}_sq_hi h{sym}_hi h{sym}_pos.le (by norm_num)
    _ ≤ ({fmtR b.cubeHi} : ℝ) := by norm_num",
s!"theorem h{sym}_cube_lo : ({fmtR b.cubeLo} : ℝ) ≤ {sym} ^ 3 :=
  calc ({fmtR b.cubeLo} : ℝ) ≤ ({fmtR b.sqLo} : ℝ) * ({lo} : ℝ) := by norm_num
    _ ≤ {sym} ^ 2 * {sym} := mul_le_mul h{sym}_sq_lo h{sym}_lo (by norm_num) (sq_nonneg {sym})
    _ = {sym} ^ 3 := by ring",
s!"theorem h{sym}_four_hi : {sym} ^ 4 ≤ ({fmtR b.fourHi} : ℝ) :=
  calc {sym} ^ 4 = {sym} ^ 2 * {sym} ^ 2 := by ring
    _ ≤ ({fmtR b.sqHi} : ℝ) * ({fmtR b.sqHi} : ℝ) :=
      mul_le_mul h{sym}_sq_hi h{sym}_sq_hi (sq_nonneg {sym}) (by norm_num)
    _ ≤ ({fmtR b.fourHi} : ℝ) := by norm_num",
s!"theorem h{sym}_four_lo : ({fmtR b.fourLo} : ℝ) ≤ {sym} ^ 4 :=
  calc ({fmtR b.fourLo} : ℝ) ≤ ({fmtR b.sqLo} : ℝ) * ({fmtR b.sqLo} : ℝ) := by norm_num
    _ ≤ {sym} ^ 2 * {sym} ^ 2 :=
      mul_le_mul h{sym}_sq_lo h{sym}_sq_lo (by norm_num) (sq_nonneg {sym})
    _ = {sym} ^ 4 := by ring",
s!"theorem h{sym}_five_hi : {sym} ^ 5 ≤ ({fmtR b.fiveHi} : ℝ) :=
  calc {sym} ^ 5 = {sym} ^ 4 * {sym} := by ring
    _ ≤ ({fmtR b.fourHi} : ℝ) * ({hi} : ℝ) :=
      mul_le_mul h{sym}_four_hi h{sym}_hi h{sym}_pos.le (by norm_num)
    _ ≤ ({fmtR b.fiveHi} : ℝ) := by norm_num",
s!"theorem h{sym}_five_lo : ({fmtR b.fiveLo} : ℝ) ≤ {sym} ^ 5 :=
  calc ({fmtR b.fiveLo} : ℝ) ≤ ({fmtR b.fourLo} : ℝ) * ({lo} : ℝ) := by norm_num
    _ ≤ {sym} ^ 4 * {sym} :=
      mul_le_mul h{sym}_four_lo h{sym}_lo (by norm_num) (by positivity)
    _ = {sym} ^ 5 := by ring",
s!"theorem h{sym}_six_hi : {sym} ^ 6 ≤ ({fmtR b.sixHi} : ℝ) :=
  calc {sym} ^ 6 = {sym} ^ 4 * {sym} ^ 2 := by ring
    _ ≤ ({fmtR b.fourHi} : ℝ) * ({fmtR b.sqHi} : ℝ) :=
      mul_le_mul h{sym}_four_hi h{sym}_sq_hi (sq_nonneg {sym}) (by norm_num)
    _ ≤ ({fmtR b.sixHi} : ℝ) := by norm_num",
s!"theorem h{sym}_six_lo : ({fmtR b.sixLo} : ℝ) ≤ {sym} ^ 6 :=
  calc ({fmtR b.sixLo} : ℝ) ≤ ({fmtR b.fourLo} : ℝ) * ({fmtR b.sqLo} : ℝ) := by norm_num
    _ ≤ {sym} ^ 4 * {sym} ^ 2 :=
      mul_le_mul h{sym}_four_lo h{sym}_sq_lo (by norm_num) (by positivity)
    _ = {sym} ^ 6 := by ring",
s!"theorem h{sym}_seven_hi : {sym} ^ 7 ≤ ({fmtR b.sevenHi} : ℝ) :=
  calc {sym} ^ 7 = {sym} ^ 6 * {sym} := by ring
    _ ≤ ({fmtR b.sixHi} : ℝ) * ({hi} : ℝ) :=
      mul_le_mul h{sym}_six_hi h{sym}_hi h{sym}_pos.le (by norm_num)
    _ ≤ ({fmtR b.sevenHi} : ℝ) := by norm_num",
s!"theorem h{sym}_eight_hi : {sym} ^ 8 ≤ ({fmtR b.eightHi} : ℝ) :=
  calc {sym} ^ 8 = {sym} ^ 4 * {sym} ^ 4 := by ring
    _ ≤ ({fmtR b.fourHi} : ℝ) * ({fmtR b.fourHi} : ℝ) :=
      mul_le_mul h{sym}_four_hi h{sym}_four_hi (by positivity) (by norm_num)
    _ ≤ ({fmtR b.eightHi} : ℝ) := by norm_num",
s!"theorem h{sym}_sin_lo : ({fmtR b.sinLo} : ℝ) ≤ Real.sin {sym} := by
  linarith [sin_ge_septic h{sym}_pos.le, h{sym}_lo, h{sym}_cube_hi, h{sym}_five_lo,
    h{sym}_seven_hi]",
s!"theorem h{sym}_sin_hi : Real.sin {sym} ≤ ({fmtR b.sinHi} : ℝ) := by
  linarith [sin_le_quintic h{sym}_pos.le, h{sym}_hi, h{sym}_cube_lo, h{sym}_five_hi]",
s!"theorem h{sym}_cos_lo : ({fmtR b.cosLo} : ℝ) ≤ Real.cos {sym} := by
  linarith [cos_ge_sextic h{sym}_pos.le, h{sym}_sq_hi, h{sym}_four_lo, h{sym}_six_hi]",
s!"theorem h{sym}_cos_hi : Real.cos {sym} ≤ ({fmtR b.cosHi} : ℝ) := by
  linarith [cos_le_octic h{sym}_pos.le, h{sym}_sq_lo, h{sym}_four_hi, h{sym}_six_lo,
    h{sym}_eight_hi]",
s!"theorem h{sym}_tan_lo : ({fmtR b.tanLo} : ℝ) ≤ Real.tan {sym} :=
  le_trans (by norm_num) (le_tan_of_angle_bounds (S := {fmtR b.sinLo}) (C := {fmtR b.cosHi})
    h{sym}_pos.le h{sym}_lt (by norm_num) h{sym}_sin_lo (by norm_num) h{sym}_cos_hi)",
s!"theorem h{sym}_tan_hi : Real.tan {sym} ≤ ({fmtR b.tanHi} : ℝ) :=
  le_trans (tan_le_of_angle_bounds (U := {fmtR b.sinHi}) (D := {fmtR b.cosLo})
    h{sym}_pos.le h{sym}_lt h{sym}_sin_hi (by norm_num) h{sym}_cos_lo) (by norm_num)",
s!"theorem h{sym}_inv_lo : ({fmtR b.invLo} : ℝ) ≤ involuteFunction {sym} := by
  unfold involuteFunction
  linarith [h{sym}_tan_lo, h{sym}_hi]",
s!"theorem h{sym}_inv_hi : involuteFunction {sym} ≤ ({fmtR b.invHi} : ℝ) := by
  unfold involuteFunction
  linarith [h{sym}_tan_hi, h{sym}_lo]"]

/-- 歯車 ₂ の転位量の Lean 式（和が 0 のペアでは `-x₁` と書く）。 -/
def xArg2 (v : VerifySpec) : String :=
  if v.shiftSumZero then s!"(-({fmtR v.x1} : ℝ))" else s!"({fmtR v.x2} : ℝ)"

/-- 角度転位の前提（`x₁ + x₂ > 0` のときだけ）。

`inv α_w` を挟む 2 つの角度 `γ ≤ α_w ≤ β` を用意し、作用圧力角 `α_w` を
中間値の定理で構成する。`α_w` が決まれば作用中心距離 `a_w`・歯末のたけ減少 `Δy`・
`Δy` を施した歯車 `G₁` / `G₂` まで具体的に作れるので、以降の義務は
標準歯と同じ形で書ける。 -/
def betaPrelude (v : VerifySpec) : Array String :=
  match v.betaDeg with
  | none => #[]
  | some bd =>
    let b := VerifySpec.angleBounds bd
    let c := VerifySpec.angleBounds v.gammaDeg
    let xs := fmtR (v.x1 + v.x2)
    let cd := fmtR v.centerDist
    -- 目標値 `inv α + 2Σx tanα/Σz` の上下界に使う `tan` の界は Σx の符号で入れ替わる
    let tanLoRef := if v.x1 + v.x2 ≥ 0.0 then "hα_tan_lo" else "hα_tan_hi"
    let tanHiRef := if v.x1 + v.x2 ≥ 0.0 then "hα_tan_hi" else "hα_tan_lo"
    angleBlock "β" s!"noncomputable def β : ℝ := Real.pi * {fmtR bd} / 180" b ++
    angleBlock "γ" s!"noncomputable def γ : ℝ := Real.pi * {fmtR v.gammaDeg} / 180" c ++ #[
s!"theorem hαw_exists : ∃ αw, IsWorkingPressureAngle g₁' g₂' αw ∧ αw ∈ Set.Icc 0 β := by
  have hαg : g₁'.pressureAngle = α := rfl
  refine exists_workingPressureAngle' g₁' g₂' hβ_pos.le hβ_lt ?_ ?_
  · rw [hαg, hteeth_sum, hshift_sum]
    linarith [hα_inv_lo, {tanLoRef}]
  · rw [hαg, hteeth_sum, hshift_sum]
    linarith [hα_inv_hi, {tanHiRef}, hβ_inv_lo]",
"noncomputable def αw : ℝ := Classical.choose hαw_exists",
"theorem hαw : IsWorkingPressureAngle g₁' g₂' αw := (Classical.choose_spec hαw_exists).1",
"theorem hαw_ub : αw ≤ β := (Classical.choose_spec hαw_exists).2.2",
s!"theorem hαw_lb : γ ≤ αw := by
  refine le_workingPressureAngle g₁' g₂' hαw ⟨hγ_pos.le, hγ_lt⟩ ?_
  have hαg : g₁'.pressureAngle = α := rfl
  rw [hαg, hteeth_sum, hshift_sum]
  linarith [hα_inv_lo, {tanLoRef}, hγ_inv_hi]",
s!"theorem hcosw_lo : ({fmtR b.cosLo} : ℝ) ≤ Real.cos αw := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hαw.1.1
    (by linarith [hβ_lt, Real.pi_pos]) hαw_ub
  linarith [hβ_cos_lo]",
s!"theorem hcosw_hi : Real.cos αw ≤ ({fmtR c.cosHi} : ℝ) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hγ_pos.le
    (by linarith [hαw.1.2, Real.pi_pos]) hαw_lb
  linarith [hγ_cos_hi]",
s!"theorem ha₀ : standardCenterDistance g₁' g₂' = ({cd} : ℝ) := by
  norm_num [standardCenterDistance, g₁', g₂', g₁, g₂]",
s!"theorem haw_lo : ({fmtR v.workingCdLo} : ℝ) ≤ workingCenterDistance g₁' g₂' αw := by
  refine le_workingCenterDistance_of_bounds g₁' g₂' hαw (by rw [ha₀]; norm_num)
    (by norm_num) hα_cos_lo (by norm_num) hcosw_hi ?_
  rw [ha₀]; norm_num",
s!"theorem haw_hi : workingCenterDistance g₁' g₂' αw ≤ ({fmtR v.workingCdHi} : ℝ) := by
  refine workingCenterDistance_le_of_bounds g₁' g₂' (by rw [ha₀]; norm_num)
    hα_cos_hi (by norm_num) hcosw_lo ?_
  rw [ha₀]; norm_num",
s!"theorem hΔy_lo : ({fmtR (v.shiftAngleDyLo)} : ℝ) ≤ addendumShorteningFactor g₁' g₂' αw := by
  have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
  unfold addendumShorteningFactor centerDistanceIncrement
  rw [hshift_sum, ha₀, hm]
  linarith [haw_hi]",
s!"theorem hΔy_hi : addendumShorteningFactor g₁' g₂' αw ≤ ({fmtR (v.shiftAngleDyHi)} : ℝ) := by
  have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
  unfold addendumShorteningFactor centerDistanceIncrement
  rw [hshift_sum, ha₀, hm]
  linarith [haw_lo]",
"theorem hk₁ : g₁'.dedendumOffset - g₁'.addendumOffset <
    g₁'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw) := by
  have h := hΔy_hi
  have hm : (0 : ℝ) < g₁'.module := g₁'.module_pos
  change (0 : ℝ) - 0 < g₁'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw)
  nlinarith [h, hm]",
"theorem hk₂ : g₂'.dedendumOffset - g₂'.addendumOffset <
    g₂'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw) := by
  have h := hΔy_hi
  have hm : (0 : ℝ) < g₂'.module := g₂'.module_pos
  change (0 : ℝ) - 0 < g₂'.module * (2.25 - addendumShorteningFactor g₁' g₂' αw)
  nlinarith [h, hm]",
s!"noncomputable def G₁ : GearProfile :=
  g₁'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₁
    (by have h := hΔy_hi
        have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
        have hx : g₁'.profileShift = {fmtR v.x1} := rfl
        have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
        rw [hm, hx, ho]; linarith)",
s!"noncomputable def G₂ : GearProfile :=
  g₂'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₂
    (by have h := hΔy_hi
        have hm : g₂'.module = ({fmtR v.module} : ℝ) := rfl
        have hx : g₂'.profileShift = {xArg2 v} := rfl
        have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
        rw [hm, hx, ho]; linarith)",
s!"theorem hRb₁ : baseRadius G₁ = {fmtR v.module} * ({toString v.z1} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, G₁, g₁', g₁]",
s!"theorem hRb₂ : baseRadius G₂ = {fmtR v.module} * ({toString v.z2} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, G₂, g₂', g₂]",
s!"theorem hRa₁ : addendumRadius G₁ = {fmtR v.module} * ({toString v.z1} : ℝ) / 2
    + {fmtR v.module} * (1 + ({fmtR v.x1} : ℝ)) - {fmtR v.module} * ({xs} : ℝ)
    + (workingCenterDistance g₁' g₂' αw - ({cd} : ℝ)) := by
  rw [show G₁ = g₁'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₁
      (by have h := hΔy_hi
          have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₁'.profileShift = {fmtR v.x1} := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith) from rfl,
    addendumRadius_withAddendumShortening g₁' g₂' g₁' αw hk₁ rfl rfl _, ha₀, hshift_sum]
  norm_num [pitchRadius, g₁', g₁]",
s!"theorem hRa₂ : addendumRadius G₂ = {fmtR v.module} * ({toString v.z2} : ℝ) / 2
    + {fmtR v.module} * (1 + {xArg2 v}) - {fmtR v.module} * ({xs} : ℝ)
    + (workingCenterDistance g₁' g₂' αw - ({cd} : ℝ)) := by
  rw [show G₂ = g₂'.withAddendumShortening (addendumShorteningFactor g₁' g₂' αw) hk₂
      (by have h := hΔy_hi
          have hm : g₂'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₂'.profileShift = {xArg2 v} := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith) from rfl,
    addendumRadius_withAddendumShortening g₁' g₂' g₂' αw hk₂ rfl rfl _, ha₀, hshift_sum]
  norm_num [pitchRadius, g₂', g₂]",
s!"theorem hRa₁_lo : ({fmtR (v.shortTipRadLo v.z1 v.x1)} : ℝ) ≤ addendumRadius G₁ := by
  rw [hRa₁]; linarith [haw_lo]",
s!"theorem hRa₁_hi : addendumRadius G₁ ≤ ({fmtR (v.shortTipRadHi v.z1 v.x1)} : ℝ) := by
  rw [hRa₁]; linarith [haw_hi]",
s!"theorem hRa₂_lo : ({fmtR (v.shortTipRadLo v.z2 v.x2)} : ℝ) ≤ addendumRadius G₂ := by
  rw [hRa₂]; linarith [haw_lo]",
s!"theorem hRa₂_hi : addendumRadius G₂ ≤ ({fmtR (v.shortTipRadHi v.z2 v.x2)} : ℝ) := by
  rw [hRa₂]; linarith [haw_hi]",
s!"theorem haw_G : workingCenterDistance G₁ G₂ αw = workingCenterDistance g₁' g₂' αw := rfl"]

/-- 中心距離を変えたときの作用圧力角 `α_w` を挟む角度の前提。

`cos α_w = a₀ cos α / a` を数値で挟み、`γ_w ≤ α_w ≤ β_w` となる角度を用意する。
`Δa` が両側とも 0 なら `α_w = α` なので何も要らない。 -/
def workingAnglePrelude (v : VerifySpec) : Array String :=
  if !(v.hasProcess && v.standard) then #[] else
    angleBlock "γw"
        s!"noncomputable def γw : ℝ := Real.pi * {fmtR v.gammaWDeg} / 180"
        (VerifySpec.angleBounds v.gammaWDeg) ++
      angleBlock "βw"
        s!"noncomputable def βw : ℝ := Real.pi * {fmtR v.betaWDeg} / 180"
        (VerifySpec.angleBounds v.betaWDeg)

/-- パラメータから検証プランを組み立てる。 -/
def plan (v : VerifySpec) : VerifyPlan :=
  let m := fmtR v.module
  let d := fmtR v.degrees
  let z1 := toString v.z1
  let z2 := toString v.z2
  let alo := fmtR v.alphaLo
  let ahi := fmtR v.alphaHi
  let _a2 := fmtR v.alphaSqHi
  let _a3 := fmtR v.alphaCubeHi
  let slo := fmtR v.sinLo
  let _a2lo := fmtR v.alphaSqLo
  let _a4 := fmtR v.alphaFourHi
  let clo := fmtR v.cosLo
  let chi := fmtR v.cosHi
  let cd := fmtR v.centerDist
  let _tlo := fmtR v.tanLo
  let _thi := fmtR v.tanHi
  let x1 := fmtR v.x1
  let x2 := fmtR v.x2
  -- 転位ペアでは `g₁' = g₁.withProfileShift x` を対象にする
  let gn := fun (n : String) => if v.standard then s!"g{n}" else s!"g{n}'"
  -- 角度転位では歯末のたけ減少まで施した `G₁` / `G₂` が実形状
  let gs := fun (n : String) =>
    if v.standard then s!"g{n}" else if v.angleShift then s!"G{n}" else s!"g{n}'"
  let unfolds := fun (n : String) =>
    if v.standard then s!"g{n}" else if v.angleShift then s!"G{n}, g{n}', g{n}" else s!"g{n}', g{n}"
  -- 歯車 ₂ の転位量は、和が 0 のペアでは `-x₁` と書いて定義に合わせる
  let xArg := fun (n : String) =>
    if n == "₁" then s!"({x1} : ℝ)"
    else if v.shiftSumZero then s!"(-({x1} : ℝ))" else s!"({x2} : ℝ)"
  let g1 := v.spec1
  let g2 := v.spec2
  let p := v.pair
  let alpha := g1.alpha
  let prelude : Array String :=
    angleBlock "α" s!"noncomputable def α : ℝ := Real.pi * {d} / 180" v.alphaB ++ #[
s!"theorem hm : (0 : ℝ) < {m} := by norm_num",
s!"theorem hz₁ : 0 < {z1} := by norm_num",
s!"theorem hz₂ : 0 < {z2} := by norm_num",
s!"noncomputable def g₁ : GearProfile := mkStandard {m} {z1} α hm hz₁ hα_pos hα_lt",
s!"noncomputable def g₂ : GearProfile := mkStandard {m} {z2} α hm hz₂ hα_pos hα_lt"] ++
    (if v.standard then #[] else #[
s!"noncomputable def g₁' : GearProfile :=
  g₁.withProfileShift ({x1} : ℝ) (by norm_num [g₁])",
(if v.shiftSumZero then
s!"noncomputable def g₂' : GearProfile :=
  g₂.withProfileShift (-({x1} : ℝ)) (by norm_num [g₂])"
 else
s!"noncomputable def g₂' : GearProfile :=
  g₂.withProfileShift ({x2} : ℝ) (by norm_num [g₂])"),
s!"theorem hshift_sum : g₁'.profileShift + g₂'.profileShift = ({fmtR (v.x1 + v.x2)} : ℝ) := by
  norm_num [g₁', g₂']",
s!"theorem hteeth_sum : ((g₁'.teeth : ℕ) : ℝ) + ((g₂'.teeth : ℕ) : ℝ) =
    {toString (v.z1 + v.z2)} := by norm_num [g₁', g₂', g₁, g₂]"]) ++ #[
s!"noncomputable def T₁ : GearProfile := g₁.withToothThinning ({fmtR v.thinning1} : ℝ)",
s!"noncomputable def T₂ : GearProfile := g₂.withToothThinning ({fmtR v.thinning2} : ℝ)",
s!"theorem hrb₁ : baseRadius {gn "₁"} = {m} * ({z1} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, {gn "₁"}, g₁]",
s!"theorem hra₁ : addendumRadius {gn "₁"} = {m} * ({z1} : ℝ) / 2 + {m} * (1 + ({x1} : ℝ)) := by
  norm_num [addendumRadius, pitchRadius, {gn "₁"}, g₁]",
s!"theorem hrb₂ : baseRadius {gn "₂"} = {m} * ({z2} : ℝ) / 2 * Real.cos α := by
  norm_num [baseRadius, pitchRadius, {gn "₂"}, g₂]",
s!"theorem hra₂ : addendumRadius {gn "₂"} = {m} * ({z2} : ℝ) / 2 + {m} * (1 + {xArg "₂"}) := by
  norm_num [addendumRadius, pitchRadius, {gn "₂"}, g₂]"] ++
    betaPrelude v ++ workingAnglePrelude v
  -- 同一設計（同じモジュール・圧力角から 2 つの歯車を作っていること）
  let sameDesign : Array Goal := #[
    { label := "同一モジュール", statement := "m₁ = m₂"
      src := "theorem verified_sameModule : g₁.module = g₂.module := rfl"
      ok := true, detail := s!"m = {m} mm", fix := "" },
    { label := "同一圧力角", statement := "α₁ = α₂"
      src := "theorem verified_samePressureAngle : g₁.pressureAngle = g₂.pressureAngle := rfl"
      ok := true, detail := s!"α = {d}°", fix := "" }]
  -- 標準設計（z ≥ 17）
  let teethGoal (z : Nat) (n : String) : Goal :=
    { label := s!"切下げ限界の歯数（歯車 {n}）"
      statement := s!"17 ≤ z{n}"
      src := if z ≥ 17 then
          s!"theorem verified_teeth{n} : 17 ≤ g{n}.teeth := by norm_num [g{n}]"
        else
          s!"theorem verified_teeth{n} : ¬ (17 ≤ g{n}.teeth) := by norm_num [g{n}]"
      ok := z ≥ 17
      detail := s!"z{n} = {z}"
      fix := if z ≥ 17 then "" else s!"z{n} を 17 以上にする（標準設計の前提）" }
  let meshGoals : Array Goal :=
    if v.standard && v.z1 ≥ 17 && v.z2 ≥ 17 then #[
      { label := "半径方向の非干渉", statement := "NoRadialInterference g₁ g₂ a₀"
        src := s!"theorem verified_meshes : NoRadialInterference g₁ g₂ (standardCenterDistance g₁ g₂) :=
  nominal_noRadialInterference_mkStandard hm hα_pos hα_lt hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"頂隙 {fmtR p.radialGap} / {fmtR p.radialGap'} mm", fix := "" },
      { label := "臨界公差", statement := "L_max = m/4"
        src := s!"theorem verified_L_max : L_max g₁ g₂ = {m} / 4 :=
  L_max_mkStandard hm hα_pos hα_lt hz₁ hz₂"
        ok := true, detail := s!"L_max = {fmtR p.lMax} mm", fix := "" },
      { label := "伝達比", statement := "correctTransmission g₁ g₂ a₀"
        src := s!"theorem verified_transmission :
    correctTransmission g₁ g₂ (standardCenterDistance g₁ g₂) :=
  correctTransmission_mkStandard hm hα_pos hα_lt hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"{fmtR (g2.z / g1.z)} : 1", fix := "" }]
    else if v.shiftSumZero && v.z1 ≥ 17 && v.z2 ≥ 17 then #[
      { label := "標準設計", statement := "standard_design g₁ g₂"
        src := s!"theorem verified_standardDesign : standard_design g₁ g₂ :=
  standard_design_mkStandard hm hα_pos hα_lt hz₁ hz₂ (by norm_num) (by norm_num)"
        ok := true, detail := s!"x₁ + x₂ = 0（高さ転位ペア）", fix := "" },
      { label := "半径方向の非干渉（転位）", statement := "NoRadialInterference g₁' g₂' a₀"
        src := s!"theorem verified_meshes : NoRadialInterference g₁' g₂' (standardCenterDistance g₁' g₂') :=
  nominal_noRadialInterference_withProfileShift g₁ g₂ ({x1} : ℝ)
    (by norm_num [g₁]) (by norm_num [g₂]) verified_standardDesign rfl rfl rfl rfl"
        ok := true, detail := s!"頂隙 {fmtR p.radialGap} / {fmtR p.radialGap'} mm", fix := "" },
      { label := "臨界公差（転位）", statement := "L_max = m/4"
        src := s!"theorem verified_L_max : L_max g₁' g₂' = {m} / 4 :=
  L_max_withProfileShift g₁ g₂ ({x1} : ℝ) (by norm_num [g₁]) (by norm_num [g₂])
    rfl rfl rfl rfl rfl rfl rfl"
        ok := true, detail := s!"L_max = {fmtR p.lMax} mm（転位によらない）", fix := "" },
      { label := "伝達比（転位）", statement := "correctTransmission g₁' g₂' a₀"
        src := s!"theorem verified_transmission :
    correctTransmission g₁' g₂' (standardCenterDistance g₁' g₂') :=
  correctTransmission_withProfileShift g₁ g₂ ({x1} : ℝ)
    (by norm_num [g₁]) (by norm_num [g₂]) verified_standardDesign
    rfl rfl rfl rfl"
        ok := true, detail := s!"{fmtR (g2.z / g1.z)} : 1（転位によらない）", fix := "" }]
    else #[]
  let cosGoal : Array Goal :=
    if v.cosProvable then #[
      { label := "実用圧力角", statement := "3/4 ≤ cos α"
        src := "theorem verified_cos : (3 : ℝ) / 4 ≤ Real.cos α := by
  have h := Real.one_sub_sq_div_two_le_cos (x := α)
  nlinarith [hα_hi, hα_pos.le]"
        ok := true, detail := s!"cos α = {fmtR alpha.cos}", fix := "" }]
    else #[
      { label := "実用圧力角", statement := "3/4 ≤ cos α"
        src := if v.cosHi < 0.75 then
            "theorem verified_cos_fails : ¬ ((3 : ℝ) / 4 ≤ Real.cos α) := by
  intro h
  linarith [hα_cos_hi]"
          else ""
        ok := false
        detail := s!"α = {d}°, cos α = {fmtR alpha.cos}"
        fix := "α を 40° 以下にする（閉曲線歯廓の前提）" }]
  let closedGoal (z : Nat) (n : String) (x : Float) : Array Goal :=
    if v.cosProvable && z ≥ 17 && (v.standard || x.abs ≤ 1.0) &&
        (!v.angleShift || (v.shiftAngleDyLo ≥ 0.0 && v.shiftAngleDyHi ≤ 1.0 + x)) then #[
      { label := s!"閉曲線歯廓（歯車 {n}）", statement := s!"ClosedToothHypotheses {gs n}"
        src := if v.standard then
            s!"theorem verified_closedTooth{n} : ClosedToothHypotheses g{n} :=
  closedToothHypotheses_mkStandard hm hα_pos hα_lt hz{n} (by norm_num) verified_cos"
          else if v.angleShift then
            s!"theorem verified_closedTooth{n} : ClosedToothHypotheses G{n} := by
  refine ClosedToothHypotheses.of_standard G{n} rfl (by norm_num [{unfolds n}])
    verified_cos (by norm_num [{unfolds n}]) ?_ ?_
  · change (0 : ℝ) ≤ addendumShorteningFactor g₁' g₂' αw
    linarith [hΔy_lo]
  · change addendumShorteningFactor g₁' g₂' αw ≤ 1 + {xArg n}
    linarith [hΔy_hi]"
          else
            s!"theorem verified_closedTooth{n} : ClosedToothHypotheses {gn n} :=
  closedToothHypotheses_withProfileShift g{n} {xArg n} (by norm_num [g{n}]) rfl
    (by norm_num [g{n}]) verified_cos (by norm_num) rfl"
        ok := true, detail := "", fix := "" }]
    else #[]
  let undercutGoal (z : Nat) (n : String) (x : Float) (g : GearSpec) : Goal :=
    let lim := g.undercutTeethLimit
    let xmin := minProfileShift z alpha
    let stmt := s!"2(1 - x{n}) ≤ z{n} sin²α"
    if v.noUndercutProvable z x then
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := if v.standard then
            s!"theorem verified_noUndercut{n} : NoUndercut g{n} :=
  noUndercut_mkStandard hm hα_pos hα_lt hz{n}
    (by push_cast; nlinarith [hα_sin_lo, sq_nonneg (Real.sin α - ({slo} : ℝ))])"
          else
            s!"theorem verified_noUndercut{n} : NoUndercut {gs n} := by
  refine noUndercut_of_bounds {gs n} (S := {slo}) (Z := {z})
    (by norm_num [{unfolds n}]) (by norm_num) (by norm_num) ?_ (by norm_num [{unfolds n}])
  exact hα_sin_lo"
        ok := true, detail := s!"z{n} = {z} ≥ 限界 {fmtR lim}", fix := "" }
    else if v.undercutProvable z x then
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := s!"theorem verified_undercut{n} :
    ((({z} : ℕ) : ℝ)) * Real.sin α ^ 2 < 2 * (1 - {xArg n}) := by
  have h0 : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith [Real.pi_pos, hα_lt])
  push_cast
  nlinarith [hα_sin_hi, h0]"
        ok := false
        detail := s!"z{n} = {z} < 限界 {fmtR lim}（切下げが起きることを証明）"
        fix := s!"z{n} ≥ {toString (lim.ceil.toUInt32.toNat)} にするか、転位 x{n} ≥ {fmtR xmin}" }
    else
      { label := s!"切下げなし（歯車 {n}）", statement := stmt
        src := "", ok := z.toFloat ≥ lim
        detail := s!"z{n} = {z}, 限界 {fmtR lim}（境界に近く Lean で確かめられていない: \
Float の符号判定のみ）"
        fix := if z.toFloat ≥ lim then "転位を増やすか歯数を増やして境界から離す"
          else s!"転位 x{n} ≥ {fmtR xmin}" }
  let tipGoal (z : Nat) (g : GearSpec) (n : String) (x : Float) : Goal :=
    let thi := fmtR (v.tMaxHi z x)
    let blo := fmtR (v.halfAngleLo z x)
    let xlo := fmtR (v.shiftAngleLo z x)
    -- 転位項 `X ≤ 2x tanα/z` の出し方は `x` の符号で変わる
    let shiftSrc :=
      if v.standard then s!"(by norm_num [profileShiftAngle, {gn n}, g{n}])"
      else if x ≥ 0.0 then
        s!"(le_profileShiftAngle_of_nonneg {gn n} (Z := {z}) (T := {fmtR v.tanLo})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) hα_tan_lo
      (by norm_num [{gn n}]))"
      else
        s!"(le_profileShiftAngle_of_nonpos {gn n} (Z := {z}) (T := {fmtR v.tanHi})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) hα_tan_hi
      (by norm_num [{gn n}]))"
    if v.shortTipProvable z x then
      let sthi := fmtR (v.shortTMaxHi z x)
      let raHi := fmtR (v.shortTipRadHi z x)
      let raLo := fmtR (v.shortTipRadLo z x)
      let shiftSrc3 :=
        if x ≥ 0.0 then
          s!"(le_profileShiftAngle_of_nonneg G{n} (Z := {z}) (T := {fmtR v.tanLo})
      (by norm_num [{unfolds n}]) (by norm_num) (by norm_num [{unfolds n}]) hα_tan_lo
      (by norm_num [{unfolds n}]))"
        else
          s!"(le_profileShiftAngle_of_nonpos G{n} (Z := {z}) (T := {fmtR v.tanHi})
      (by norm_num [{unfolds n}]) (by norm_num) (by norm_num [{unfolds n}]) hα_tan_hi
      (by norm_num [{unfolds n}]))"
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := s!"theorem verified_tipNotPointed{n} : ToothTipNotPointed G{n} := by
  refine {tipRefine (v.shortTipPhiKind z x) s!"G{n}" sthi blo}
  · refine involuteTMax_le_of_sq_le G{n} (by norm_num) ?_
    · have hsq : addendumRadius G{n} ^ 2 ≤ ({raHi} : ℝ) ^ 2 := by
        nlinarith [hRa{n}_hi, hRa{n}_lo]
      rw [hRb{n}]
      nlinarith [hsq, hα_cos_lo, sq_nonneg (Real.cos α - ({clo} : ℝ))]
  · refine le_toothHalfAngle_of_bounds G{n} (P := 3.141592) (S := {slo}) (C := {chi})
      (A := {ahi}) (Z := {z}) (X := {xlo}) (Y := 0) (by norm_num [{unfolds n}]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      {shiftSrc3} (by norm_num [toothThinningAngle, {unfolds n}]) (by norm_num)"
        ok := true
        detail := s!"歯先歯厚 {fmtR (tipThickness g)} mm（φ(t_max) ≤ {fmtR (v.shortTipShiftHi z x)} \
< {blo} ≤ ψ、r_a ∈ [{raLo}, {raHi}]）"
        fix := "" }
    else if v.tipProvable z x then
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := s!"theorem verified_tipNotPointed{n} : ToothTipNotPointed {gn n} := by
  refine {tipRefine (v.tipPhiKind z x) (gn n) thi blo}
  · refine involuteTMax_le_of_sq_le {gn n} (by norm_num) ?_
    · rw [hrb{n}, hra{n}]; nlinarith [hα_cos_lo, sq_nonneg (Real.cos α - ({clo} : ℝ))]
  · refine le_toothHalfAngle_of_bounds {gn n} (P := 3.141592) (S := {slo}) (C := {chi})
      (A := {ahi}) (Z := {z}) (X := {xlo}) (Y := 0) (by norm_num [{gn n}, g{n}]) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_sin_lo (by norm_num) hα_cos_hi hα_hi
      {shiftSrc} (by norm_num [toothThinningAngle, {gn n}, g{n}]) (by norm_num)"
        ok := true
        detail := s!"歯先歯厚 {fmtR (tipThickness g)} mm（φ(t_max) ≤ {fmtR (v.tipShiftHi z x)} \
< {blo} ≤ ψ）"
        fix := "" }
    else if v.shortTipPointedProvable z x then
      let stlo := fmtR (v.shortTMaxLo z x)
      let bhi2 := fmtR (v.halfAngleHi z x)
      let shiftSrc4 :=
        if x ≥ 0.0 then
          s!"(profileShiftAngle_le_of_nonneg G{n} (Z := {z}) (T := {fmtR v.tanHi})
      (by norm_num [{unfolds n}]) (by norm_num) (by norm_num [{unfolds n}]) hα_tan_hi
      (by norm_num [{unfolds n}]))"
        else
          s!"(profileShiftAngle_le_of_nonpos G{n} (Z := {z}) (T := {fmtR v.tanLo})
      (by norm_num [{unfolds n}]) (by norm_num) (by norm_num [{unfolds n}]) hα_tan_lo
      (by norm_num [{unfolds n}]))"
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := s!"theorem verified_tipPointed{n} : ¬ ToothTipNotPointed G{n} := by
  refine {tipPointedRefine (v.shortTipPhiLoKind z x) s!"G{n}" stlo bhi2}
  · refine le_involuteTMax_of_le_sq G{n} (by norm_num) ?_
    · have hsq : ({fmtR (v.shortTipRadLo z x)} : ℝ) ^ 2 ≤ addendumRadius G{n} ^ 2 := by
        nlinarith [hRa{n}_lo]
      rw [hRb{n}]
      nlinarith [hsq, hα_cos_hi, hα_cos_lo]
  · refine toothHalfAngle_le_of_bounds G{n} (Q := 3.141593) (A := {alo}) (Z := {z})
      (TU := {fmtR v.tanHi}) (X := {fmtR (v.shiftAngleHi z x)}) (Y := 0)
      (by norm_num [{unfolds n}]) (by norm_num)
      (by linarith [Real.pi_lt_d6]) hα_tan_hi hα_lo {shiftSrc4}
      (by norm_num [toothThinningAngle, {unfolds n}]) (by norm_num)"
        ok := false
        detail := s!"歯先歯厚 {fmtR (tipThickness g)} mm（ψ ≤ {bhi2} ≤ \
{fmtR (v.shortTipShiftLo z x)} ≤ φ(t_max)：尖ることを証明）"
        fix := "転位を減らすか歯数を増やす" }
    else if v.tipPointedProvable z x then
      let tlo2 := fmtR (v.tMaxLo z x)
      let bhi := fmtR (v.halfAngleHi z x)
      let shiftSrc2 :=
        if v.standard then s!"(by norm_num [profileShiftAngle, {gn n}, g{n}])"
        else if x ≥ 0.0 then
          s!"(profileShiftAngle_le_of_nonneg {gn n} (Z := {z}) (T := {fmtR v.tanHi})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) hα_tan_hi
      (by norm_num [{gn n}]))"
        else
          s!"(profileShiftAngle_le_of_nonpos {gn n} (Z := {z}) (T := {fmtR v.tanLo})
      (by norm_num [{gn n}, g{n}]) (by norm_num) (by norm_num [{gn n}]) hα_tan_lo
      (by norm_num [{gn n}]))"
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := s!"theorem verified_tipPointed{n} : ¬ ToothTipNotPointed {gn n} := by
  refine {tipPointedRefine (v.tipPhiLoKind z x) (gn n) tlo2 bhi}
  · refine le_involuteTMax_of_le_sq {gn n} (by norm_num) ?_
    · rw [hrb{n}, hra{n}]; nlinarith [hα_cos_hi, hα_cos_lo]
  · refine toothHalfAngle_le_of_bounds {gn n} (Q := 3.141593) (A := {alo}) (Z := {z})
      (TU := {fmtR v.tanHi}) (X := {fmtR (v.shiftAngleHi z x)}) (Y := 0)
      (by norm_num [{gn n}, g{n}]) (by norm_num)
      (by linarith [Real.pi_lt_d6]) hα_tan_hi hα_lo {shiftSrc2}
      (by norm_num [toothThinningAngle, {gn n}, g{n}]) (by norm_num)"
        ok := false
        detail := s!"歯先歯厚 {fmtR (tipThickness g)} mm（ψ ≤ {bhi} ≤ {fmtR (v.tipShiftLo z x)} \
≤ φ(t_max)：尖ることを証明）"
        fix := "転位を減らすか歯数を増やす" }
    else
      let phiHi := if v.angleShift then v.shortTipShiftHi z x else v.tipShiftHi z x
      { label := s!"歯先が尖らない（歯車 {n}）", statement := s!"0 < ψ_a{n}"
        src := "", ok := g.tipHalfAngle > 0.0
        detail := s!"歯先歯厚 {fmtR (tipThickness g)} mm（境界に近く Lean で確かめられていない: \
φ(t_max) ≤ {fmtR phiHi}, ψ ≥ {blo} で挟みきれず、ψ_a の符号は Float の判定のみ）"
        fix := if g.tipHalfAngle > 0.0 then "歯数を増やすか圧力角を下げて境界から離す"
          else "転位を減らすか歯数を増やす" }
  -- 工程の公差（`ProcessSpec` が与えられたときだけ）
  let pr := v.process
  -- JIS の等級は入力の妥当性検査なので、Lean の証明義務には数えない。
  -- 範囲外のときだけ `✘` として出す（規格は外挿を禁じている）。
  -- 転位量の和がゼロのつもりで打ち消せていない疑い
  let shiftGoals : Array Goal :=
    if !v.shiftSumNearZero then #[] else
      #[{ label := "転位量の和", statement := "x₁ + x₂ = 0 のつもり？"
          src := "", ok := false
          detail := s!"x₁ + x₂ = {fmtD (v.x1 + v.x2)} は 0 ではないが極端に小さい"
          fix := "高さ転位にするなら x₂ をちょうど -x₁ にする（浮動小数で厳密に \
打ち消す値を書く）。意図どおりなら無視してよいが、角度転位として扱われる" }]
  let blGoals : Array Goal :=
    if pr.backlashTable == 0 || v.backlashTableOk then #[] else
      #[{ label := "バックラッシュ表の範囲", statement := "m ≤ 3, 6 < d ≤ 400"
          src := "", ok := false
          detail := s!"m = {fmtD v.module}, d = {fmtD (VerifySpec.refDiameter v.module v.z1)} / \
{fmtD (VerifySpec.refDiameter v.module v.z2)} mm は表にない"
          fix := s!"{v.b1703Note}（旧 JIS B 1703 の公開抜粋の範囲外）" }]
  let jisGoals : Array Goal :=
    if pr.jisGrade == 0 || v.jisOk then #[] else
      #[{ label := "JIS 等級の適用範囲", statement := "1 ≤ A ≤ 11, 5 ≤ z, 0.5 ≤ m"
          src := "", ok := false
          detail := s!"{pr.jisGrade} 級, m = {fmtD v.module}, \
d = {fmtD (VerifySpec.refDiameter v.module v.z1)} / \
{fmtD (VerifySpec.refDiameter v.module v.z2)} mm は適用範囲外"
          fix := s!"{v.jisNote}（規格は範囲外への外挿を禁じている）" }]
  -- `inv α_w` の界の出し方は `Δa` の符号で変わる。`Δa_min ≥ 0` なら `a ≥ a₀` から
  -- 直接 `α ≤ α_w` が出るので、挟む角度 `γ_w` を経由しなくてよい。
  -- `Δa_min ≥ 0` なら中心距離の項が 0 になり、`a` の上界は要らなくなる
  let haName : String := if v.effDeltaAMin ≥ 0.0 then "_hahi" else "hahi"
  let hILines : String :=
    if v.effDeltaAMin ≥ 0.0 then
      s!"  have hcw : Real.cos αw ≤ Real.cos α := by
    rw [hawc, div_le_iff₀ hapos]
    nlinarith [hα_cos_lo, halo, hapos]
  have hI : ({fmtR v.invDiffLo} : ℝ) ≤ involuteFunction αw - involuteFunction α := by
    linarith [involuteFunction_le_of_cos_le hα_pos.le hα_lt haw0 haw1 hcw]"
    else
      s!"  have hcw : Real.cos αw ≤ Real.cos γw := by
    rw [hawc, div_le_iff₀ hapos]
    have hprod : ({fmtR (VerifySpec.angleBounds v.gammaWDeg).cosLo} : ℝ) *
        {fmtR (v.refCenterDist + v.effDeltaAMin)} ≤ Real.cos γw * a := by
      nlinarith [hγw_cos_lo, halo]
    linarith [hα_cos_hi]
  have hinv : involuteFunction γw ≤ involuteFunction αw :=
    involuteFunction_le_of_cos_le hγw_pos.le hγw_lt haw0 haw1 hcw
  have hI : ({fmtR v.invDiffLo} : ℝ) ≤ involuteFunction αw - involuteFunction α := by
    linarith [hγw_inv_lo, hα_inv_hi]"
  let hJLines : String :=
    if v.effDeltaAMax ≤ 0.0 then
      s!"  have hcw : Real.cos α ≤ Real.cos αw := by
    rw [hawc, le_div_iff₀ hapos]
    nlinarith [hα_cos_lo, hahi, hapos]
  have hJ : involuteFunction αw - involuteFunction α ≤ ({fmtR v.invDiffHi} : ℝ) := by
    linarith [involuteFunction_le_of_le_cos hα_pos.le hα_lt haw0 haw1 hcw]"
    else
      s!"  have hcw : Real.cos βw ≤ Real.cos αw := by
    rw [hawc, le_div_iff₀ hapos]
    have hprod : Real.cos βw * a ≤
        ({fmtR (VerifySpec.angleBounds v.betaWDeg).cosHi} : ℝ) *
          {fmtR (v.refCenterDist + v.effDeltaAMax)} := by
      nlinarith [hβw_cos_hi, hahi, hapos]
    linarith [hα_cos_lo]
  have hinv : involuteFunction αw ≤ involuteFunction βw :=
    involuteFunction_le_of_le_cos hβw_pos.le hβw_lt haw0 haw1 hcw
  have hJ : involuteFunction αw - involuteFunction α ≤ ({fmtR v.invDiffHi} : ℝ) := by
    linarith [hβw_inv_hi, hα_inv_lo]"
  let toleranceGoals : Array Goal :=
    if !v.hasProcess then #[] else
    shiftGoals ++ blGoals ++ jisGoals ++ #[
      { label := "半径方向の公差", statement := "L_radial ≤ L_max"
        src := if v.standard && v.z1 ≥ 17 && v.z2 ≥ 17 && v.radialToleranceOk then
            s!"theorem verified_radial_tolerance :
    ({fmtR pr.lRadial} : ℝ) ≤ L_max g₁ g₂ := by
  rw [verified_L_max]
  norm_num"
          else ""
        ok := v.radialToleranceOk
        detail := s!"L_radial = {fmtD pr.lRadial} ≤ {fmtD v.radialToleranceMax} mm（= m/4）"
        fix := if v.radialToleranceOk then ""
          else s!"L_radial を {fmtD v.radialToleranceMax} mm 以下にする" },
      { label := "横断性", statement := "L_profile / cos α ≤ L_cross"
        src := s!"theorem verified_transversality :
    ({fmtR pr.lProfile1} : ℝ) / Real.cos α ≤ {fmtR v.crossShift1} ∧
      ({fmtR pr.lProfile2} : ℝ) / Real.cos α ≤ {fmtR v.crossShift2} := by
  have hc : (0 : ℝ) < Real.cos α := by linarith [hα_cos_lo]
  refine ⟨?_, ?_⟩ <;> rw [div_le_iff₀ hc] <;> linarith [hα_cos_lo]"
        ok := true
        detail := s!"歯面の法線方向 {fmtD pr.lProfile1} / {fmtD pr.lProfile2} mm → \
周方向 {fmtD v.crossShift1} / {fmtD v.crossShift2} mm（1/cos α = \
{fmtD (1.0 / v.alphaB.cosLo)}）"
        fix := "" },
      { label := "周方向のずれが半径以下", statement := "L_cross ≤ r_p"
        src := if v.profileLeRadiusOk then
            s!"theorem verified_cross_le_pitchRadius :
    ({fmtR v.crossShift1} : ℝ) ≤ pitchRadius T₁ ∧
      ({fmtR v.crossShift2} : ℝ) ≤ pitchRadius T₂ := by
  constructor <;> norm_num [pitchRadius, T₁, T₂, g₁, g₂]"
          else ""
        ok := v.profileLeRadiusOk
        detail := s!"L_cross = {fmtD v.crossShift1} / {fmtD v.crossShift2} ≤ \
r_p = {fmtD v.spec1.pitchRadius} / {fmtD v.spec2.pitchRadius} mm（実測歯厚の定理の前提）"
        fix := if v.profileLeRadiusOk then "" else "歯形公差をピッチ円半径以下にする" },
      { label := "バックラッシュの下界", statement := "j_min ≤ (a/a₀)(Δs − 予算) + 2a(inv α_w − inv α)"
        src := if v.standard && v.backlashOk then
            s!"theorem verified_backlash_ge (a s₁ s₂ αw : ℝ)
    (d₁ : PitchCrossingData T₁ {fmtR pr.lProfile1})
    (d₂ : PitchCrossingData T₂ {fmtR pr.lProfile2})
    (hp₁ : |s₁ - d₁.thickness| ≤ ({fmtR pr.fp1} : ℝ))
    (hp₂ : |s₂ - d₂.thickness| ≤ ({fmtR pr.fp2} : ℝ))
    (halo : standardCenterDistance T₁ T₂ + ({fmtR v.effDeltaAMin} : ℝ) ≤ a)
    ({haName} : a ≤ standardCenterDistance T₁ T₂ + ({fmtR v.effDeltaAMax} : ℝ))
    (haw0 : 0 ≤ αw) (haw1 : αw < Real.pi / 2)
    (hawc : Real.cos αw = standardCenterDistance T₁ T₂ * Real.cos α / a) :
    ({fmtR pr.backlashMin} : ℝ) ≤ workingBacklash T₁ T₂ a αw s₁ s₂ := by
  have hcd : standardCenterDistance T₁ T₂ = ({fmtR v.refCenterDist} : ℝ) := by
    norm_num [standardCenterDistance, pitchRadius, T₁, T₂, g₁, g₂]
  have hαT : T₁.pressureAngle = α := rfl
  have hαU : T₂.pressureAngle = α := rfl
  have hT₁ : T₁.toothThinning = ({fmtR v.thinning1} : ℝ) := rfl
  have hT₂ : T₂.toothThinning = ({fmtR v.thinning2} : ℝ) := rfl
  rw [hcd] at halo {haName} hawc
  have hapos : (0 : ℝ) < a := by linarith
{hILines}
  have hR : ({fmtR v.centerRatioLo} : ℝ) ≤ a / ({fmtR v.refCenterDist} : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨hx₁, hx₂⟩ := verified_transversality
  refine le_trans ?_ (le_workingBacklash_of_actual_flanks T₁ T₂ a αw s₁ s₂
    ({fmtR pr.fp1} : ℝ) ({fmtR pr.fp2} : ℝ) ({fmtR v.invDiffLo} : ℝ) d₁ d₂ rfl rfl rfl hp₁ hp₂
    (by norm_num [pitchRadius, T₁, g₁]) (by norm_num [pitchRadius, T₂, g₂])
    (by rw [hαT]; exact hI) hapos.le (by rw [hcd]; positivity))
  rw [hcd, hαT, hαU, hT₁, hT₂]
  have hX : ({fmtR v.thicknessBracketLo} : ℝ) ≤
      {fmtR v.thinning1} + {fmtR v.thinning2} -
        (2 * ({fmtR pr.lProfile1} / Real.cos α) + {fmtR pr.fp1} +
          (2 * ({fmtR pr.lProfile2} / Real.cos α) + {fmtR pr.fp2})) := by
    linarith [hx₁, hx₂]
  have hRX : ({fmtR v.centerRatioLo} : ℝ) * {fmtR v.thicknessBracketLo} ≤
      a / ({fmtR v.refCenterDist} : ℝ) *
        ({fmtR v.thinning1} + {fmtR v.thinning2} -
          (2 * ({fmtR pr.lProfile1} / Real.cos α) + {fmtR pr.fp1} +
            (2 * ({fmtR pr.lProfile2} / Real.cos α) + {fmtR pr.fp2}))) := by
    nlinarith [hR, hX]
  nlinarith [hRX, halo, {haName}]"
          else ""
        ok := v.backlashOk
        detail := s!"j ≥ {fmtD v.backlashLoBound} ≥ {fmtD pr.backlashMin} mm\
（Δs = {fmtD v.thinning1} + {fmtD v.thinning2}, 予算 = {fmtD v.toothThicknessBudget}, \
中心距離の項 = {fmtD v.centerDistanceTermLo}, a/a₀ ≥ {fmtD v.centerRatioLo}）"
        fix := if v.backlashOk then ""
          else "歯厚減少 Δs を増やすか、歯形公差・中心距離誤差・f_p を減らす" }] ++
    (if pr.backlashMax == 0.0 then #[] else
      #[{ label := "バックラッシュの上界"
          statement := "(a/a₀)(Δs + 予算) + 2a(inv α_w − inv α) ≤ j_max"
          src := if v.standard && v.backlashMaxOk then
              s!"theorem verified_backlash_le (a s₁ s₂ αw : ℝ)
    (d₁ : PitchCrossingData T₁ {fmtR pr.lProfile1})
    (d₂ : PitchCrossingData T₂ {fmtR pr.lProfile2})
    (hp₁ : |s₁ - d₁.thickness| ≤ ({fmtR pr.fp1} : ℝ))
    (hp₂ : |s₂ - d₂.thickness| ≤ ({fmtR pr.fp2} : ℝ))
    (halo : standardCenterDistance T₁ T₂ + ({fmtR v.effDeltaAMin} : ℝ) ≤ a)
    (hahi : a ≤ standardCenterDistance T₁ T₂ + ({fmtR v.effDeltaAMax} : ℝ))
    (haw0 : 0 ≤ αw) (haw1 : αw < Real.pi / 2)
    (hawc : Real.cos αw = standardCenterDistance T₁ T₂ * Real.cos α / a) :
    workingBacklash T₁ T₂ a αw s₁ s₂ ≤ ({fmtR pr.backlashMax} : ℝ) := by
  have hcd : standardCenterDistance T₁ T₂ = ({fmtR v.refCenterDist} : ℝ) := by
    norm_num [standardCenterDistance, pitchRadius, T₁, T₂, g₁, g₂]
  have hαT : T₁.pressureAngle = α := rfl
  have hαU : T₂.pressureAngle = α := rfl
  have hT₁ : T₁.toothThinning = ({fmtR v.thinning1} : ℝ) := rfl
  have hT₂ : T₂.toothThinning = ({fmtR v.thinning2} : ℝ) := rfl
  rw [hcd] at halo hahi hawc
  have hapos : (0 : ℝ) < a := by linarith
{hJLines}
  have hR : a / ({fmtR v.refCenterDist} : ℝ) ≤ ({fmtR v.centerRatioHi} : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨hx₁, hx₂⟩ := verified_transversality
  refine le_trans (workingBacklash_le_of_actual_flanks T₁ T₂ a αw s₁ s₂
    ({fmtR pr.fp1} : ℝ) ({fmtR pr.fp2} : ℝ) ({fmtR v.invDiffHi} : ℝ) d₁ d₂ rfl rfl rfl hp₁ hp₂
    (by norm_num [pitchRadius, T₁, g₁]) (by norm_num [pitchRadius, T₂, g₂])
    (by rw [hαT]; exact hJ) hapos.le (by rw [hcd]; positivity)) ?_
  rw [hcd, hαT, hαU, hT₁, hT₂]
  have hY : {fmtR v.thinning1} + {fmtR v.thinning2} +
      (2 * ({fmtR pr.lProfile1} / Real.cos α) + {fmtR pr.fp1} +
        (2 * ({fmtR pr.lProfile2} / Real.cos α) + {fmtR pr.fp2})) ≤
      ({fmtR v.thicknessBracketHi} : ℝ) := by
    linarith [hx₁, hx₂]
  have hYpos : (0 : ℝ) ≤ {fmtR v.thinning1} + {fmtR v.thinning2} +
      (2 * ({fmtR pr.lProfile1} / Real.cos α) + {fmtR pr.fp1} +
        (2 * ({fmtR pr.lProfile2} / Real.cos α) + {fmtR pr.fp2})) := by
    have hc : (0 : ℝ) < Real.cos α := by linarith [hα_cos_lo]
    positivity
  have hRY : a / ({fmtR v.refCenterDist} : ℝ) *
      ({fmtR v.thinning1} + {fmtR v.thinning2} +
        (2 * ({fmtR pr.lProfile1} / Real.cos α) + {fmtR pr.fp1} +
          (2 * ({fmtR pr.lProfile2} / Real.cos α) + {fmtR pr.fp2}))) ≤
      ({fmtR v.centerRatioHi} : ℝ) * {fmtR v.thicknessBracketHi} := by
    nlinarith [hR, hY, hYpos]
  nlinarith [hRY, halo, hahi]"
            else ""
          ok := v.backlashMaxOk
          detail := s!"j ≤ {fmtD v.backlashHiBound} ≤ {fmtD pr.backlashMax} mm\
（a/a₀ ≤ {fmtD v.centerRatioHi}, 中心距離の項 ≤ {fmtD v.centerDistanceTermHi}）"
          fix := if v.backlashMaxOk then ""
            else "歯厚減少 Δs を減らすか、中心距離の上側の誤差を締める" }])
  let ratioGoal : Goal :=
    if v.shortRatioProvable then
      let bhi := match v.betaDeg with
        | none => ahi
        | some bd => fmtR (VerifySpec.angleBounds bd).sinHi
      { label := "かみあい率", statement := "1 ≤ ε"
        src := s!"theorem verified_contactRatio :
    1 ≤ contactRatio G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw := by
  rw [haw_G]
  refine one_le_contactRatio_of_bounds' G₁ G₂ (workingCenterDistance g₁' g₂' αw) αw
    (A₁ := {fmtR (v.shortApproachLo v.z1 v.x1)}) (A₂ := {fmtR (v.shortApproachLo v.z2 v.x2)})
    (P := {fmtR v.basePitchHi}) (S := {bhi}) (AH := {fmtR v.workingCdHi})
    ?_ ?_ ?_ (by norm_num) (by linarith [haw_lo]) haw_hi ?_ (by norm_num)
  · refine le_approachLength_of_le_sq G₁ (by norm_num) ?_
    have hsq : ({fmtR (v.shortTipRadLo v.z1 v.x1)} : ℝ) ^ 2 ≤ addendumRadius G₁ ^ 2 := by
      nlinarith [hRa₁_lo]
    rw [hRb₁]
    nlinarith [hsq, hα_cos_hi, hα_cos_lo]
  · refine le_approachLength_of_le_sq G₂ (by norm_num) ?_
    have hsq : ({fmtR (v.shortTipRadLo v.z2 v.x2)} : ℝ) ^ 2 ≤ addendumRadius G₂ ^ 2 := by
      nlinarith [hRa₂_lo]
    rw [hRb₂]
    nlinarith [hsq, hα_cos_hi, hα_cos_lo]
  · exact le_trans (sin_le_sin_of_le_of_le_pi_div_two hαw.1.1 hαw_ub hβ_lt.le) hβ_sin_hi
  · exact basePitch_le_of_bounds G₁ (Q := 3.141593) (C := {chi})
      (by linarith [Real.pi_lt_d6]) hα_cos_hi (by norm_num) G₁.module_pos
      (by norm_num [G₁, g₁', g₁])"
        ok := true
        detail := s!"ε = {fmtR p.contactRatio}（p_b ≤ {fmtR v.basePitchHi} ≤ L_a）"
        fix := "" }
    else if v.ratioProvable then
      { label := "かみあい率", statement := "1 ≤ ε"
        src := s!"theorem verified_contactRatio :
    1 ≤ contactRatio {gn "₁"} {gn "₂"} (standardCenterDistance {gn "₁"} {gn "₂"}) α := by
  have hcd : standardCenterDistance {gn "₁"} {gn "₂"} = ({cd} : ℝ) := by
    norm_num [standardCenterDistance, {gn "₁"}, {gn "₂"}, g₁, g₂]
  rw [hcd]
  refine one_le_contactRatio_of_bounds {gn "₁"} {gn "₂"} {cd} α
    (A₁ := {fmtR (v.approachLo v.z1 v.x1)}) (A₂ := {fmtR (v.approachLo v.z2 v.x2)})
    (P := {fmtR v.basePitchHi}) (S := {fmtR v.alphaB.sinHi})
    ?_ ?_ hα_sin_hi (by norm_num) ?_ (by norm_num)
  · refine le_approachLength_of_le_sq {gn "₁"} (by norm_num) ?_
    rw [hrb₁, hra₁]; nlinarith [hα_cos_hi, hα_cos_lo]
  · refine le_approachLength_of_le_sq {gn "₂"} (by norm_num) ?_
    rw [hrb₂, hra₂]; nlinarith [hα_cos_hi, hα_cos_lo]
  · exact basePitch_le_of_bounds {gn "₁"} (Q := 3.141593) (C := {chi})
      (by linarith [Real.pi_lt_d6]) hα_cos_hi (by norm_num) {gn "₁"}.module_pos
      (by norm_num [{gn "₁"}, g₁])"
        ok := true
        detail := s!"ε = {fmtR p.contactRatio}（p_b ≤ {fmtR v.basePitchHi} ≤ L_a）"
        fix := "" }
    else if v.shortRatioBelowProvable then
      let c := VerifySpec.angleBounds v.gammaDeg
      { label := "かみあい率", statement := "1 ≤ ε"
        src := s!"theorem verified_contactRatio_lt_one :
    contactRatio G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw < 1 := by
  rw [haw_G]
  refine contactRatio_lt_one_of_bounds G₁ G₂ (workingCenterDistance g₁' g₂' αw) αw
    (A₁ := {fmtR (v.shortApproachHi v.z1 v.x1)}) (A₂ := {fmtR (v.shortApproachHi v.z2 v.x2)})
    (P := {fmtR v.basePitchLo}) (S := {fmtR c.sinLo}) (AL := {fmtR v.workingCdLo})
    ?_ ?_ ?_ (by norm_num) haw_lo (by norm_num) ?_ (by norm_num)
  · refine approachLength_le_of_sq_le G₁ (by norm_num) ?_
    have hsq : addendumRadius G₁ ^ 2 ≤ ({fmtR (v.shortTipRadHi v.z1 v.x1)} : ℝ) ^ 2 := by
      nlinarith [hRa₁_hi, hRa₁_lo]
    rw [hRb₁]
    nlinarith [hsq, hα_cos_lo]
  · refine approachLength_le_of_sq_le G₂ (by norm_num) ?_
    have hsq : addendumRadius G₂ ^ 2 ≤ ({fmtR (v.shortTipRadHi v.z2 v.x2)} : ℝ) ^ 2 := by
      nlinarith [hRa₂_hi, hRa₂_lo]
    rw [hRb₂]
    nlinarith [hsq, hα_cos_lo]
  · exact le_trans hγ_sin_lo
      (sin_le_sin_of_le_of_le_pi_div_two hγ_pos.le hαw_lb hαw.1.2.le)
  · exact le_basePitch_of_bounds G₁ (Q := 3.141592) (C := {clo})
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_cos_lo (by norm_num) G₁.module_pos
      (by norm_num [G₁, g₁', g₁])"
        ok := false
        detail := s!"ε = {fmtR p.contactRatio}（L_a ≤ {fmtR (v.shortApproachHi v.z1 v.x1 +
          v.shortApproachHi v.z2 v.x2 - v.workingCdLo * c.sinLo)} < p_b：\
接触が途切れることを証明）"
        fix := "歯数を増やすか転位を減らす" }
    else if v.ratioBelowProvable then
      { label := "かみあい率", statement := "1 ≤ ε"
        src := s!"theorem verified_contactRatio_lt_one :
    contactRatio {gn "₁"} {gn "₂"} (standardCenterDistance {gn "₁"} {gn "₂"}) α < 1 := by
  have hcd : standardCenterDistance {gn "₁"} {gn "₂"} = ({cd} : ℝ) := by
    norm_num [standardCenterDistance, {gn "₁"}, {gn "₂"}, g₁, g₂]
  rw [hcd]
  refine contactRatio_lt_one_of_bounds {gn "₁"} {gn "₂"} {cd} α
    (A₁ := {fmtR (v.approachHi v.z1 v.x1)}) (A₂ := {fmtR (v.approachHi v.z2 v.x2)})
    (P := {fmtR v.basePitchLo}) (S := {slo}) (AL := {cd})
    ?_ ?_ hα_sin_lo (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  · refine approachLength_le_of_sq_le {gn "₁"} (by norm_num) ?_
    rw [hrb₁, hra₁]; nlinarith [hα_cos_lo, hα_cos_hi]
  · refine approachLength_le_of_sq_le {gn "₂"} (by norm_num) ?_
    rw [hrb₂, hra₂]; nlinarith [hα_cos_lo, hα_cos_hi]
  · exact le_basePitch_of_bounds {gn "₁"} (Q := 3.141592) (C := {clo})
      (by linarith [Real.pi_gt_d6]) (by norm_num) hα_cos_lo (by norm_num) {gn "₁"}.module_pos
      (by norm_num [{gn "₁"}, g₁])"
        ok := false
        detail := s!"ε = {fmtR p.contactRatio}（L_a ≤ {fmtR (v.approachHi v.z1 v.x1 +
          v.approachHi v.z2 v.x2 - v.centerDist * v.sinLo)} < p_b：接触が途切れることを証明）"
        fix := "歯数を増やすか圧力角を下げる" }
    else
      { label := "かみあい率", statement := "1 ≤ ε"
        src := "", ok := p.contactRatio ≥ 1.0
        detail := s!"ε = {fmtR p.contactRatio}（境界に近く Lean で確かめられていない: \
ε ≥ 1 は Float の判定のみ）"
        fix := if p.contactRatio ≥ 1.0 then "歯数を増やして ε を 1 から離す"
          else "歯数を増やすか圧力角を下げる" }
  -- `verified_meshes` が出る条件（半径方向の非干渉が Lean で証明される）
  let radialProved : Bool := (v.standard || v.shiftSumZero) && v.z1 ≥ 17 && v.z2 ≥ 17
  -- トロコイド干渉（歯元干渉）: 接触がフォーム円より内側に入らないこと
  let filletGoals : Array Goal :=
    if v.angleShift then
      (if !v.shortFilletProvable then #[] else
        let c := VerifySpec.angleBounds v.gammaDeg
        #[{ label := "トロコイド干渉なし（角度転位）"
            statement := "接触はフォーム円の外側"
            src := s!"theorem verified_noFilletInterference :
    NoFilletInterference G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw ∧
      NoFilletInterference G₂ G₁ (workingCenterDistance G₁ G₂ αw) αw := by
  have hsw : ({fmtR c.sinLo} : ℝ) ≤ Real.sin αw :=
    le_trans hγ_sin_lo (sin_le_sin_of_le_of_le_pi_div_two hγ_pos.le hαw_lb hαw.1.2.le)
  have hαU : G₂.pressureAngle = α := rfl
  rw [haw_G]
  constructor
  · refine noFilletInterference_of_bounds' G₁ G₂ (workingCenterDistance g₁' g₂' αw) αw
      (A₂ := {fmtR (v.shortApproachHi v.z2 v.x2)}) (F₁ := {fmtR (v.formPosHi v.z1 v.x1)})
      (S := {fmtR c.sinLo}) (AL := {fmtR v.workingCdLo})
      ?_ ?_ hsw (by norm_num) haw_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le G₂ (by norm_num) ?_
      have hsq : addendumRadius G₂ ^ 2 ≤ ({fmtR (v.shortTipRadHi v.z2 v.x2)} : ℝ) ^ 2 := by
        nlinarith [hRa₂_hi, hRa₂_lo]
      rw [hRb₂]
      nlinarith [hsq, hα_cos_lo]
    · exact formPos_le_of_bounds G₁ (SH := {fmtR v.alphaB.sinHi}) hα_sin_hi
        (by norm_num [G₁, g₁', g₁]) (by norm_num [pitchRadius, G₁, g₁', g₁])
  · refine noFilletInterference_of_bounds' G₂ G₁ (workingCenterDistance g₁' g₂' αw) αw
      (A₂ := {fmtR (v.shortApproachHi v.z1 v.x1)}) (F₁ := {fmtR (v.formPosHi v.z2 v.x2)})
      (S := {fmtR c.sinLo}) (AL := {fmtR v.workingCdLo})
      ?_ ?_ hsw (by norm_num) haw_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le G₁ (by norm_num) ?_
      have hsq : addendumRadius G₁ ^ 2 ≤ ({fmtR (v.shortTipRadHi v.z1 v.x1)} : ℝ) ^ 2 := by
        nlinarith [hRa₁_hi, hRa₁_lo]
      rw [hRb₁]
      nlinarith [hsq, hα_cos_lo]
    · refine formPos_le_of_bounds G₂ (SH := {fmtR v.alphaB.sinHi}) ?_
        (by norm_num [G₂, g₂', g₂]) (by norm_num [pitchRadius, G₂, g₂', g₂])
      rw [hαU]; exact hα_sin_hi"
            ok := true
            detail := s!"フォーム点 {fmtR (v.formPosHi v.z1 v.x1)} / {fmtR (v.formPosHi v.z2 v.x2)} mm（和 ≤ a_w sin α_w = {fmtR (v.workingCdLo * c.sinLo)}）"
            fix := "" }])
    else #[
    if v.filletProvable then
      { label := "トロコイド干渉なし", statement := "接触はフォーム円の外側"
        src := s!"theorem verified_noFilletInterference :
    NoFilletInterference {gn "₁"} {gn "₂"} (standardCenterDistance {gn "₁"} {gn "₂"}) α ∧
      NoFilletInterference {gn "₂"} {gn "₁"} (standardCenterDistance {gn "₁"} {gn "₂"}) α := by
  have hcd : standardCenterDistance {gn "₁"} {gn "₂"} = ({cd} : ℝ) := by
    norm_num [standardCenterDistance, {gn "₁"}, {gn "₂"}, g₁, g₂]
  have hαU : {gn "₂"}.pressureAngle = α := rfl
  rw [hcd]
  constructor
  · refine noFilletInterference_of_bounds {gn "₁"} {gn "₂"} {cd} α
      (A₂ := {fmtR (v.approachHi v.z2 v.x2)}) (F₁ := {fmtR (v.formPosHi v.z1 v.x1)})
      (S := {slo}) ?_ ?_ hα_sin_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le {gn "₂"} (by norm_num) ?_
      rw [hrb₂, hra₂]; nlinarith [hα_cos_lo, hα_cos_hi]
    · exact formPos_le_of_bounds {gn "₁"} (SH := {fmtR v.alphaB.sinHi}) hα_sin_hi
        (by norm_num [{gn "₁"}, g₁]) (by norm_num [pitchRadius, {gn "₁"}, g₁])
  · refine noFilletInterference_of_bounds {gn "₂"} {gn "₁"} {cd} α
      (A₂ := {fmtR (v.approachHi v.z1 v.x1)}) (F₁ := {fmtR (v.formPosHi v.z2 v.x2)})
      (S := {slo}) ?_ ?_ hα_sin_lo (by norm_num) (by norm_num)
    · refine approachLength_le_of_sq_le {gn "₁"} (by norm_num) ?_
      rw [hrb₁, hra₁]; nlinarith [hα_cos_lo, hα_cos_hi]
    · refine formPos_le_of_bounds {gn "₂"} (SH := {fmtR v.alphaB.sinHi}) ?_
        (by norm_num [{gn "₂"}, g₂]) (by norm_num [pitchRadius, {gn "₂"}, g₂])
      rw [hαU]; exact hα_sin_hi"
        ok := true
        detail := s!"フォーム点 {fmtR (v.formPosHi v.z1 v.x1)} / {fmtR (v.formPosHi v.z2 v.x2)} mm、相手の歯先 {fmtR (v.approachHi v.z2 v.x2)} / {fmtR (v.approachHi v.z1 v.x1)} mm（和 ≤ a sinα = {fmtR (v.centerDist * v.sinLo)}）"
        fix := "" }
    else
      { label := "トロコイド干渉なし", statement := "接触はフォーム円の外側"
        src := "", ok := v.approachHi v.z2 v.x2 + v.formPosHi v.z1 v.x1
            ≤ v.centerDist * v.sinLo &&
          v.approachHi v.z1 v.x1 + v.formPosHi v.z2 v.x2 ≤ v.centerDist * v.sinLo
        detail := "Lean で確かめられていない（境界に近い）"
        fix := "歯数を増やすか転位を増やして、相手の歯先をフォーム点より手前で終わらせる" }]
  -- 強いほうの `Meshes`（半径方向の非干渉 ∧ ε ≥ 1）。両方の証明が揃ったときだけ
  let meshesGoal : Array Goal :=
    if v.angleShift then
      (if !v.shortRatioProvable || v.betaDeg.isNone then #[] else #[
        { label := "かみ合う（角度転位）", statement := "Meshes G₁ G₂ a_w α_w"
          src := "theorem verified_meshes_strong :
    Meshes G₁ G₂ (workingCenterDistance G₁ G₂ αw) αw :=
  ⟨verified_meshes_shifted, verified_contactRatio⟩"
          ok := true
          detail := "半径方向の非干渉と ε ≥ 1 の両方"
          fix := "" }])
    else if !v.ratioProvable || !radialProved then #[] else #[
      { label := "かみ合う", statement := "Meshes g₁ g₂ a₀ α"
        src := s!"theorem verified_meshes_strong :
    Meshes {gn "₁"} {gn "₂"} (standardCenterDistance {gn "₁"} {gn "₂"}) α :=
  ⟨verified_meshes, verified_contactRatio⟩"
        ok := true
        detail := "半径方向の非干渉と ε ≥ 1 の両方"
        fix := "" }]
  -- 角度転位（`x₁ + x₂ > 0`）: 作用圧力角の存在・作用中心距離・頂隙・かみ合い
  let shiftNote : Array Goal :=
    if v.standard || v.shiftSumZero then #[]
    else match v.betaDeg with
    | none =>
      let tanHiRef0 := if v.x1 + v.x2 ≥ 0.0 then "hα_tan_hi" else "hα_tan_lo"
      #[
      { label := "作用圧力角の存在", statement := "∃ α_w, inv α_w = inv α + 2Σx tanα/Σz"
        src := if v.workingInvHi < 0.0 then
            s!"theorem verified_no_workingPressureAngle :
    ¬ ∃ αw, IsWorkingPressureAngle g₁' g₂' αw := by
  rintro ⟨αw, hmem, heq⟩
  have h0 := involuteFunction_nonneg hmem.1 hmem.2
  have hαg : g₁'.pressureAngle = α := rfl
  rw [hαg, hteeth_sum, hshift_sum] at heq
  linarith [hα_inv_hi, {tanHiRef0}]"
          else ""
        ok := false
        detail := s!"x₁ = {x1}, x₂ = {x2}（和 {fmtR (v.x1 + v.x2)}）、\
inv α_w の目標値 ≤ {fmtR v.workingInvHi}"
        fix := if v.workingInvHi < 0.0 then
            "負の転位が大きすぎて、どの作用圧力角でもかみ合わない（inv α_w < 0 になる）。\
転位量の和を増やすか歯数を増やす"
          else "転位量の和を小さくする（α_w の探索範囲 57° に届かなかった）" }]
    | some bd => #[
      { label := "作用圧力角の存在", statement := "∃ α_w ∈ [0, β], inv α_w = inv α + 2Σx tanα/Σz"
        src := "theorem verified_workingPressureAngle :
    ∃ αw, IsWorkingPressureAngle g₁' g₂' αw ∧ αw ∈ Set.Icc 0 β := hαw_exists"
        ok := true
        detail := s!"α_w = {fmtR (p.workingPressureAngle * 180.0 / pi)}° \
（γ = {fmtR v.gammaDeg}° ≤ α_w ≤ β = {fmtR bd}°）"
        fix := "" },
      { label := "作用中心距離", statement := "a_w の上下界"
        src := s!"theorem verified_workingCenterDistance :
    ({fmtR v.workingCdLo} : ℝ) ≤ workingCenterDistance g₁' g₂' αw ∧
      workingCenterDistance g₁' g₂' αw ≤ ({fmtR v.workingCdHi} : ℝ) := ⟨haw_lo, haw_hi⟩"
        ok := true
        detail := s!"a₀ = {cd} → a_w ∈ [{fmtR v.workingCdLo}, {fmtR v.workingCdHi}] mm"
        fix := "" },
      { label := "頂隙（角度転位）", statement := "頂隙 = 0.25 m"
        src := s!"theorem verified_radialGap_shifted :
    radialGap G₁ G₂ (workingCenterDistance G₁ G₂ αw) = 0.25 * ({m} : ℝ) := by
  have hpair : ShiftedPair G₁ G₂ αw :=
    shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hαw hk₁ hk₂
      (by have h := hΔy_hi
          have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₁'.profileShift = {fmtR v.x1} := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
      (by have h := hΔy_hi
          have hm : g₂'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₂'.profileShift = {xArg2 v} := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
  rw [radialGap_shifted G₁ G₂ αw hpair rfl rfl]
  norm_num [G₁, g₁', g₁]"
        ok := true
        detail := s!"Δy ∈ [{fmtR v.shiftAngleDyLo}, {fmtR v.shiftAngleDyHi}]（歯末のたけ減少）"
        fix := "" },
      { label := "半径方向の非干渉（角度転位）", statement := "NoRadialInterference g₁ g₂ a_w"
        src := s!"theorem verified_meshes_shifted :
    NoRadialInterference G₁ G₂ (workingCenterDistance G₁ G₂ αw) :=
  noRadialInterference_shifted G₁ G₂ αw
    (shiftedPair_withAddendumShortening g₁' g₂' rfl rfl hαw hk₁ hk₂
      (by have h := hΔy_hi
          have hm : g₁'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₁'.profileShift = {fmtR v.x1} := rfl
          have ho : g₁'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)
      (by have h := hΔy_hi
          have hm : g₂'.module = ({fmtR v.module} : ℝ) := rfl
          have hx : g₂'.profileShift = {xArg2 v} := rfl
          have ho : g₂'.addendumOffset = (0 : ℝ) := rfl
          rw [hm, hx, ho]; linarith)) rfl rfl rfl rfl"
        ok := true
        detail := s!"頂隙 {fmtR p.radialGap} / {fmtR p.radialGap'} mm", fix := "" }]
  { prelude := prelude.map withOpens
    goals := (fun (gs : Array Goal) => gs.map (fun g => { g with src := withOpens g.src })) <|
      sameDesign ++ #[teethGoal v.z1 "₁", teethGoal v.z2 "₂"] ++ shiftNote ++ meshGoals ++ cosGoal ++
        closedGoal v.z1 "₁" v.x1 ++ closedGoal v.z2 "₂" v.x2 ++
        #[undercutGoal v.z1 "₁" v.x1 p.gear1, undercutGoal v.z2 "₂" v.x2 p.gear2,
          tipGoal v.z1 p.gear1 "₁" v.x1, tipGoal v.z2 p.gear2 "₂" v.x2, ratioGoal,
] ++ filletGoals ++ meshesGoal ++
        toleranceGoals }

/-- 検証用 Lean ファイルを生成する。 -/
def verifyFile (v : VerifySpec) : String :=
  let pl := plan v
  let body := (pl.prelude.map (· ++ "\n\n")).foldl (· ++ ·) "" ++
    (pl.goals.filterMap (fun g =>
      if g.src.isEmpty then none
      else some s!"-- {g.label}: `{g.statement}`\n{g.src}\n\n")).foldl (· ++ ·) ""
  let pr := v.process
  let procLine :=
    if v.hasProcess then
      s!"\n工程: `Δs₁ = {fmtR v.thinning1}`, `Δs₂ = {fmtR v.thinning2}`,
`L_radial = {fmtR pr.lRadial}`, `L_profile = {fmtR pr.lProfile1}` / `{fmtR pr.lProfile2}`,
`Δa_min = {fmtD pr.deltaAMin}`（実効 `{fmtD v.effDeltaAMin}`）, `f_p = {fmtR pr.fp1}` / `{fmtR pr.fp2}`\n"
    else ""
  let notes := (pl.goals.filterMap (fun g =>
      if g.ok && g.fix.isEmpty then none
      else some s!"-- {if g.ok then "・" else "⚠"} {g.label}: {g.detail}{if g.fix.isEmpty then "" else s!" → {g.fix}"}\n")).foldl (· ++ ·) ""
s!"import GearMesh2D

/-!
# gearcad verify が生成した検証ファイル

パラメータ: `m = {fmtR v.module}`, `z₁ = {v.z1}`, `z₂ = {v.z2}`, `α = {fmtR v.degrees}°`
{procLine}
`GearMesh2D` の定理で、このパラメータの歯車ペアが本当にかみ合うことを検証する。
このファイルがコンパイルできること自体が証明になっている。

Float 側の計算値（参考、証明ではない）:
```
{pairReport v.pair}
```
-/

namespace GearCadVerified

open GearMesh2D GearProfile

{body}{notes}
end GearCadVerified
"

end GearCad
