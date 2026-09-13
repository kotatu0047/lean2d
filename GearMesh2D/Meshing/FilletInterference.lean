import GearMesh2D.Geometry.RackGeneration
import GearMesh2D.Meshing.ContactInterval

/-!
# トロコイド干渉（歯元干渉）

`Geometry/RackGeneration.lean` で、ラック創成が involute 歯面を作るのは
フォーム円（半径 `formRadius`）より外側だけで、その内側は歯元のトロコイドに
なることを見た。したがって、相手歯車の歯先がフォーム円より内側の領域に
届くと、involute でない歯元と当たってしまう。これがトロコイド干渉（歯元干渉）。

作用線上の位置を基円の接点から測ると、フォーム点は `formPos g`、接触区間の
下端は `max 0 (a sin α_w - approachLength g₂)` なので、干渉しない条件は

`formPos g₁ ≤ max 0 (a sin α_w - approachLength g₂)`

と書ける。`Meshing/ContactInterval.lean` の
「作用線上の位置 `s` での半径は `√(r_b² + s²)`」と合わせると、これは
**接触が常にフォーム円の外側で起こる** ことと同値になる。
-/

namespace GearMesh2D

open GearProfile RigidTransform

/-- 接触区間の下端（作用線上、基円との接点から測る）。 -/
noncomputable def contactStartPos (g₂ : GearProfile) (a αw : ℝ) : ℝ :=
  max 0 (a * Real.sin αw - approachLength g₂)

theorem contactStartPos_nonneg (g₂ : GearProfile) (a αw : ℝ) :
    0 ≤ contactStartPos g₂ a αw := le_max_left _ _

/-- 接触区間の下端は `flankRange₁ ∩ flankRange₂` の左端。 -/
theorem flankRange_inter_eq_Icc (g₁ g₂ : GearProfile) (a αw : ℝ) :
    flankRange₁ g₁ ∩ flankRange₂ g₂ a αw =
      Set.Icc (contactStartPos g₂ a αw) (min (approachLength g₁) (a * Real.sin αw)) :=
  flankRange_inter g₁ g₂ a αw

/-- **トロコイド干渉がない**: 接触の開始位置がフォーム点より外側。 -/
def NoFilletInterference (g₁ g₂ : GearProfile) (a αw : ℝ) : Prop :=
  formPos g₁ ≤ contactStartPos g₂ a αw

/-- フォーム点における半径はフォーム円半径。 -/
theorem dist_lineOfActionPoint_formPos (g : GearProfile) (αw : ℝ) :
    dist2D (lineOfActionPoint (baseRadius g) αw (formPos g)) origin = formRadius g := by
  rw [dist_lineOfActionPoint_origin, formRadius_eq]

/-- 作用線上の半径は位置について（`s ≥ 0` で）単調増加。 -/
theorem dist_lineOfActionPoint_mono (g : GearProfile) (αw : ℝ) {s₁ s₂ : ℝ}
    (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    dist2D (lineOfActionPoint (baseRadius g) αw s₁) origin ≤
      dist2D (lineOfActionPoint (baseRadius g) αw s₂) origin := by
  rw [dist_lineOfActionPoint_origin, dist_lineOfActionPoint_origin]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **トロコイド干渉がなければ、接触は常にフォーム円の外側で起こる。**

つまり接触点は必ず involute 歯面の上にあり、歯元のトロコイドには当たらない。 -/
theorem formRadius_le_dist_of_noFilletInterference (g₁ g₂ : GearProfile) (a αw : ℝ)
    (hu : NoUndercut g₁) (h : NoFilletInterference g₁ g₂ a αw)
    {s : ℝ} (hs : s ∈ flankRange₁ g₁ ∩ flankRange₂ g₂ a αw) :
    formRadius g₁ ≤ dist2D (lineOfActionPoint (baseRadius g₁) αw s) origin := by
  rw [flankRange_inter_eq_Icc] at hs
  rw [← dist_lineOfActionPoint_formPos g₁ αw]
  exact dist_lineOfActionPoint_mono g₁ αw (formPos_nonneg g₁ hu) (le_trans h hs.1)

/-- 逆に、接触の開始点でフォーム円の外側なら干渉はない。 -/
theorem noFilletInterference_of_formRadius_le (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : formRadius g₁ ≤
      dist2D (lineOfActionPoint (baseRadius g₁) αw (contactStartPos g₂ a αw)) origin) :
    NoFilletInterference g₁ g₂ a αw := by
  have h0 := contactStartPos_nonneg g₂ a αw
  rw [dist_lineOfActionPoint_origin, formRadius_eq] at h
  have hsq : formPos g₁ ^ 2 ≤ contactStartPos g₂ a αw ^ 2 := by
    have hnn : (0 : ℝ) ≤ baseRadius g₁ ^ 2 + formPos g₁ ^ 2 := by positivity
    nlinarith [Real.sq_sqrt hnn,
      Real.sq_sqrt (show (0 : ℝ) ≤ baseRadius g₁ ^ 2 + contactStartPos g₂ a αw ^ 2 by positivity),
      Real.sqrt_nonneg (baseRadius g₁ ^ 2 + formPos g₁ ^ 2),
      Real.sqrt_nonneg (baseRadius g₁ ^ 2 + contactStartPos g₂ a αw ^ 2), h]
  unfold NoFilletInterference
  nlinarith [hsq, h0, sq_nonneg (formPos g₁ - contactStartPos g₂ a αw)]

/-- **相手の歯先が浅ければトロコイド干渉は起きない。**

`a sin α_w - approachLength g₂ ≥ formPos g₁`、すなわち相手の歯先円が
作用線上でフォーム点より手前で終わること。 -/
theorem noFilletInterference_of_approachLength_le (g₁ g₂ : GearProfile) (a αw : ℝ)
    (h : approachLength g₂ ≤ a * Real.sin αw - formPos g₁) :
    NoFilletInterference g₁ g₂ a αw := by
  unfold NoFilletInterference contactStartPos
  exact le_max_of_le_right (by linarith)

end GearMesh2D
