import GearCad.Spec

/-!
# 歯形のサンプリング

`GearMesh2D.ClosedTooth`（近似版の歯元）と `GearMesh2D.ClosedToothFillet`
（トロコイド歯元）に対応する点列を生成する。
-/

namespace GearCad

/-- involute 上の点（`involutePoint`）。 -/
def involutePt (rb t : Float) : Pt :=
  ⟨rb * (t.cos + t * t.sin), rb * (t.sin - t * t.cos)⟩

/-- 歯元トロコイド（`filletTrochoid`）: 深さ `h` の工具コーナーの軌跡。 -/
def filletPt (g : GearSpec) (h φ : Float) : Pt :=
  Pt.rotate (-φ) ⟨g.pitchRadius - h, -(h * g.alpha.tan) + g.pitchRadius * φ⟩

/-- 歯元の作り方。 -/
inductive RootStyle where
  /-- 半径方向の線分＋歯底円アーク（`closedToothCurve`）。 -/
  | radial
  /-- ラック創成が作るトロコイド（`closedToothFilletCurve`）。 -/
  | trochoid
  deriving Repr, DecidableEq, Inhabited

/-- `[t0, t1]` を `n` 等分してサンプリングする。 -/
def sample (n : Nat) (t0 t1 : Float) (f : Float → Pt) : Array Pt :=
  let n := max n 1
  (Array.range (n + 1)).map fun i =>
    f (t0 + (t1 - t0) * i.toFloat / n.toFloat)

/-- 歯元弧の根元の極角（`filletRootAngle` / 近似版では `ψ`）。 -/
def rootHalfAngle (g : GearSpec) (style : RootStyle) : Float :=
  match style with
  | .radial => g.toothHalfAngle
  | .trochoid => pi / (2.0 * g.z) + g.filletMinRollAngle g.rackTipDepth

/-- 左半分（歯底 → フォーム点 → 歯先）の点列。極角は増加方向。 -/
def leftHalf (g : GearSpec) (style : RootStyle) (nFlank nFillet : Nat) : Array Pt :=
  let ψ := g.toothHalfAngle
  let tM := g.involuteTMax
  match style with
  | .radial =>
    let root : Array Pt := #[Pt.polar g.dedendumRadius (-ψ), Pt.polar g.baseRadius (-ψ)]
    let flank := sample nFlank 0.0 tM fun t => Pt.rotate (-ψ) (involutePt g.baseRadius t)
    root ++ flank
  | .trochoid =>
    let h := g.rackTipDepth
    let φmin := g.filletMinRollAngle h
    let φc := g.cornerContactRollAngle h
    let tF := max (g.formParam h) 0.0
    let fillet := sample nFillet φmin φc fun φ =>
      Pt.rotate (-(pi / (2.0 * g.z))) (filletPt g h φ)
    let flank := sample nFlank tF tM fun t => Pt.rotate (-ψ) (involutePt g.baseRadius t)
    fillet ++ flank

/-- 歯頂アーク（`-ψ_a` から `+ψ_a`）。 -/
def tipArc (g : GearSpec) (n : Nat) : Array Pt :=
  let ψa := g.tipHalfAngle
  sample n (-ψa) ψa fun θ => Pt.polar g.addendumRadius θ

/-- 1 歯分の輪郭（左歯底 → 歯先 → 右歯底）。反時計回り。 -/
def toothProfile (g : GearSpec) (style : RootStyle)
    (nFlank nFillet nTip : Nat) : Array Pt :=
  let left := leftHalf g style nFlank nFillet
  let right := (left.map Pt.mirror).reverse
  left ++ tipArc g nTip ++ right

/-- 歯底の隙間をつなぐアーク（歯 `k` の右端から歯 `k+1` の左端へ）。 -/
def rootGapArc (g : GearSpec) (style : RootStyle) (n : Nat) (k : Nat) : Array Pt :=
  let ρ := rootHalfAngle g style
  let pitch := 2.0 * pi / g.z
  let θ0 := k.toFloat * pitch + ρ
  let θ1 := (k.toFloat + 1.0) * pitch - ρ
  sample n θ0 θ1 fun θ => Pt.polar g.dedendumRadius θ

/-- 全歯外郭（閉じた点列）。 -/
def gearOutline (g : GearSpec) (style : RootStyle)
    (nFlank nFillet nTip nRoot : Nat) : Array Pt :=
  let tooth := toothProfile g style nFlank nFillet nTip
  let pitch := 2.0 * pi / g.z
  (Array.range g.teeth).foldl (init := #[]) fun acc k =>
    acc ++ tooth.map (Pt.rotate (k.toFloat * pitch)) ++ rootGapArc g style nRoot k

/-- 円のサンプリング（補助線用）。 -/
def circlePts (r : Float) (n : Nat) : Array Pt :=
  sample n 0.0 (2.0 * pi) fun θ => Pt.polar r θ

/-! ## ペアの配置 -/

/-- 歯車 1 の外郭（回転角 `θ`）。 -/
def pairOutline1 (p : PairSpec) (style : RootStyle) (nF nFi nT nR : Nat) : Array Pt :=
  (gearOutline p.gear1 style nF nFi nT nR).map (Pt.rotate p.theta)

/-- 歯車 2 の外郭（中心 `(a, 0)`、逆回転）。 -/
def pairOutline2 (p : PairSpec) (style : RootStyle) (nF nFi nT nR : Nat) : Array Pt :=
  (gearOutline p.gear2 style nF nFi nT nR).map fun q =>
    Pt.add (Pt.rotate p.theta2 q) ⟨p.a, 0.0⟩

/-- 作用線の線分（両基円の接点を結ぶ部分）。 -/
def lineOfActionSegment (p : PairSpec) : Pt × Pt :=
  let αw := p.gear1.alpha
  let f1 := Pt.polar p.gear1.baseRadius (-αw)
  let d : Pt := ⟨αw.sin, αw.cos⟩
  (f1, Pt.add f1 (Pt.smul (p.a * αw.sin) d))

/-- 実際に接触が起こる区間（`flankRange₁ ∩ flankRange₂`）。 -/
def contactSegment (p : PairSpec) : Pt × Pt :=
  let αw := p.gear1.alpha
  let f1 := Pt.polar p.gear1.baseRadius (-αw)
  let d : Pt := ⟨αw.sin, αw.cos⟩
  let lo := max 0.0 (p.a * αw.sin - p.gear2.approachLength)
  let hi := min p.gear1.approachLength (p.a * αw.sin)
  (Pt.add f1 (Pt.smul lo d), Pt.add f1 (Pt.smul hi d))

/-- ピッチ点。 -/
def pitchPoint (p : PairSpec) : Pt :=
  ⟨p.a * p.gear1.z / (p.gear1.z + p.gear2.z), 0.0⟩

end GearCad
