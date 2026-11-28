import Elements.Book11.Prop37

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Between the parallels `L`, `M`, with `ao` on `L` equal to `ph` on `M` and `a`, `h` on
either side of `op`: the midpoint `u` of `op` is the midpoint of `ah`. The alternate
angles at `o`, `p` are equal [Prop. 1.29], so the triangles `oau`, `phu` [Prop. 1.4], and
`auh` is a straight line [Props. 1.13, 1.14]. -/
theorem half_join : ∀ (a o u p h : Point) (L M N : Line),
    a.onLine L ∧ o.onLine L ∧ p.onLine M ∧ h.onLine M ∧ o.onLine N ∧ u.onLine N ∧
    p.onLine N ∧ ¬ L.intersectsLine M ∧ a ≠ o ∧ a.opposingSides h N ∧
    |(a─o)| = |(p─h)| ∧ between o u p ∧ |(o─u)| = |(u─p)| →
    between a u h ∧ |(a─u)| = |(u─h)| := by
  euclid_intros
  have k₁ := Elements.Book1.proposition_29_alternate a h o p L M N (by euclid_finish)
  euclid_apply line_from_points u a as UA
  euclid_apply line_from_points u h as UH
  have k₂ := Elements.Book1.proposition_4 o a u p h u L UA N M UH N (by euclid_finish)
  have k₃ := Elements.Book1.proposition_13 a u o p UA N (by euclid_finish)
  have k₄ := Elements.Book1.proposition_14 p u a h N UA UH (by euclid_finish)
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- In the parallelogram `adhe` of the plane `ψ`, with `o`, `p` the midpoints of `ad`,
`eh`: the midpoint `u` of `op` is the midpoint of the diagonal `ah` [`half_join`, Prop.
1.34]. -/
theorem face_center : ∀ (a d h e o p u : Space.Point) (AD EH AE DH : Space.Line)
    (ψ : Space.Plane),
    AD.inPlane ψ ∧ EH.inPlane ψ ∧ AE.inPlane ψ ∧ DH.inPlane ψ ∧ a.onLine AD ∧
    d.onLine AD ∧ e.onLine EH ∧ h.onLine EH ∧ a.onLine AE ∧ e.onLine AE ∧ d.onLine DH ∧
    h.onLine DH ∧ (∀ x : Space.Point, x.onLine AD → ¬ x.onLine EH) ∧
    (∀ x : Space.Point, x.onLine AE → ¬ x.onLine DH) ∧ Space.between a o d ∧
    Space.dist a o = Space.dist o d ∧ Space.between e p h ∧
    Space.dist e p = Space.dist p h ∧ Space.between o u p ∧
    Space.dist o u = Space.dist u p →
    Space.between a u h ∧ Space.dist a u = Space.dist u h := by
  rintro a d h e o p u AD EH AE DH ψ ⟨hAD, hEH, hAE, hDH, aAD, dAD, eEH, hEH', aAE, eAE,
    dDH, hDH', p₁, p₂, b₁, l₁, b₂, l₂, b₃, l₃⟩
  have := p₁ a aAD
  have := p₁ d dAD
  have := p₂ a aAE
  have := p₂ e eAE
  obtain ⟨a', oa⟩ := Space.pull_point a ψ (by euclid_finish)
  obtain ⟨d', od⟩ := Space.pull_point d ψ (by euclid_finish)
  obtain ⟨h', oh⟩ := Space.pull_point h ψ (by euclid_finish)
  obtain ⟨e', oe⟩ := Space.pull_point e ψ (by euclid_finish)
  obtain ⟨o', oo⟩ := Space.pull_point o ψ (by euclid_finish)
  obtain ⟨p', op⟩ := Space.pull_point p ψ (by euclid_finish)
  obtain ⟨u', ou⟩ := Space.pull_point u ψ (by euclid_finish)
  obtain ⟨AD', oAD⟩ := Space.pull_line AD ψ hAD
  obtain ⟨EH', oEH⟩ := Space.pull_line EH ψ hEH
  obtain ⟨AE', oAE⟩ := Space.pull_line AE ψ hAE
  obtain ⟨DH', oDH⟩ := Space.pull_line DH ψ hDH
  have := pull_parallel AD EH AD' EH' ψ ⟨oAD, oEH, p₁⟩
  have := pull_parallel AE DH AE' DH' ψ ⟨oAE, oDH, p₂⟩
  have dψ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : ψ.over x₀ x)
    (hy : ψ.over y₀ y) => Space.over_dist ψ x₀ y₀ x y ⟨hx, hy⟩
  have := Space.over_between' ψ a' o' d' a o d ⟨oa, oo, od, b₁⟩
  have := Space.over_between' ψ e' p' h' e p h ⟨oe, op, oh, b₂⟩
  have := Space.over_between' ψ o' u' p' o u p ⟨oo, ou, op, b₃⟩
  rw [dψ _ _ _ _ oa oo, dψ _ _ _ _ oo od] at l₁
  rw [dψ _ _ _ _ oe op, dψ _ _ _ _ op oh] at l₂
  rw [dψ _ _ _ _ oo ou, dψ _ _ _ _ ou op] at l₃
  -- the opposite sides `ad`, `eh` are equal [Prop. 1.34]
  have k₁ := Elements.Book1.proposition_34' a' d' e' h' AD' EH' AE' DH' (by euclid_finish)
  -- the midpoint `t` of `ah` is the midpoint of `op` [`half_join`], so it is `u`
  euclid_apply line_from_points a' h' as AH'
  obtain ⟨t, ht, ht'⟩ := Elements.Book1.proposition_10 a' h' AH' (by euclid_finish)
  obtain ⟨k₂, k₃⟩ := half_join o' a' t h' p' AD' EH' AH' (by euclid_finish)
  have htu : t = u' := by
    by_contra hne
    euclid_apply line_from_points o' p' as OP'
    rcases between_points o' t u' OP' (by euclid_finish) with hb | hb |
      hb <;> euclid_finish
  subst htu
  refine ⟨Space.over_between ψ _ _ _ _ _ _ ⟨oa, ou, oh, ht⟩, ?_⟩
  rw [dψ _ _ _ _ oa ou, dψ _ _ _ _ ou oh]
  exact ht'

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- In the parallelogram `abgh`, with `u`, `s` the midpoints of the opposite sides `ah`,
`bg`: the midpoint `t` of the diagonal `ag` is the midpoint of `us` [`half_join`]. -/
theorem diagonal_center : ∀ (a b g h u s t : Point) (AH BG AB HG AG : Line),
    a.onLine AH ∧ h.onLine AH ∧ b.onLine BG ∧ g.onLine BG ∧ a.onLine AB ∧ b.onLine AB ∧
    h.onLine HG ∧ g.onLine HG ∧ a.onLine AG ∧ g.onLine AG ∧ ¬ AH.intersectsLine BG ∧
    ¬ AB.intersectsLine HG ∧ ¬ b.onLine AH ∧ a ≠ h ∧ between a u h ∧ |(a─u)| = |(u─h)| ∧
    between b s g ∧ |(b─s)| = |(s─g)| ∧ |(a─h)| = |(b─g)| ∧ between a t g ∧
    |(a─t)| = |(t─g)| → between u t s ∧ |(u─t)| = |(t─s)| := by
  euclid_intros
  have hgAH : ¬ g.onLine AH := by euclid_finish
  have hbAG : ¬ b.onLine AG := by euclid_finish
  have : ¬ u.onLine AG := by
    intro h'
    have := two_points_determine_line a u AH AG (by euclid_finish)
    exact hgAH (this ▸ ‹g.onLine AG›)
  have : ¬ s.onLine AG := by
    intro h'
    have := two_points_determine_line g s BG AG (by euclid_finish)
    exact hbAG (this ▸ ‹b.onLine BG›)
  exact half_join u a t g s AH BG AG (by euclid_finish)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- If the sides of the opposite faces `adhe`, `bcgf` of a cube are cut in half, at `o`,
`p` and `q`, `r`, and planes are produced through the pieces, the common section `us` of
the planes and the diameter `ag` of the cube cut one another in half. Euclid: `u`, `s` are
the midpoints of `ah`, `bg` [Props. 1.29, 1.4, 1.14, `face_center`]; `ah`, `bg` are
equal and parallel [Props. 11.9, 1.33], so the triangles at `t` [Props. 1.29, 1.15, 1.26,
`half_join`]. That the lines `ag`, `us` meet is missed by Euclid: `t` is the midpoint of
`ag`. The cube is not needed: any parallelepiped is cut so. -/
theorem proposition_38 : ∀ (a b c d e f g h o p u q r s : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ Space.between a o d ∧
    Space.dist a o = Space.dist o d ∧ Space.between e p h ∧
    Space.dist e p = Space.dist p h ∧ Space.between o u p ∧
    Space.dist o u = Space.dist u p ∧ Space.between b q c ∧
    Space.dist b q = Space.dist q c ∧ Space.between f r g ∧
    Space.dist f r = Space.dist r g ∧ Space.between q s r ∧
    Space.dist q s = Space.dist s r →
    ∃ t : Space.Point, Space.between a t g ∧ Space.between u t s ∧
      Space.dist a t = Space.dist t g ∧ Space.dist u t = Space.dist t s := by
  rintro a b c d e f g h o p u q r s π₁ π₂ σ₁ σ₂ τ₁ τ₂ ⟨P, b₁, l₁, b₂, l₂, b₃, l₃, b₄, l₄,
    b₅, l₅, b₆, l₆⟩
  have P₀ := P
  obtain ⟨hπ, hσ, hτ, a₁, b₁', c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P₀
  have := hπ a a₁
  have := hπ b b₁'
  have := hπ c c₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hσ e eσ
  have := hσ f fσ
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ'
  -- `u`, `s` are the midpoints of `ah`, `bg`
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨EH, eEH, hEH⟩ := Space.line_from_points e h (by euclid_finish)
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨DH, dDH, hDH⟩ := Space.line_from_points d h (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨FG, fFG, gFG⟩ := Space.line_from_points f g (by euclid_finish)
  obtain ⟨BF, bBF, fBF⟩ := Space.line_from_points b f (by euclid_finish)
  obtain ⟨CG, cCG, gCG⟩ := Space.line_from_points c g (by euclid_finish)
  obtain ⟨_, _, _, q₁⟩ := proposition_16 AD EH π₁ π₂ τ₁ ⟨hπ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, q₂⟩ := proposition_16 AE DH σ₁ σ₂ τ₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, q₃⟩ := proposition_16 BC FG π₁ π₂ τ₂ ⟨hπ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, q₄⟩ := proposition_16 BF CG σ₁ σ₂ τ₂ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨m₁, n₁⟩ := face_center a d h e o p u AD EH AE DH τ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAD, dAD, eEH, hEH, aAE, eAE,
    dDH, hDH, q₁, q₂, b₁, l₁, b₂, l₂, b₃, l₃⟩
  obtain ⟨m₂, n₂⟩ := face_center b c g f q r s BC FG BF CG τ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, bBC, cBC, fFG, gFG, bBF, fBF,
    cCG, gCG, q₃, q₄, b₄, l₄, b₅, l₅, b₆, l₆⟩
  -- `ah`, `bg` in one plane `ψ` [Props. 11.9, 11.16], equal [Prop. 1.34]
  obtain ⟨⟨ψ, aψ, hψ, gψ, bψ⟩, hah, -⟩ := P.turn₂.turn₁.diag
  obtain ⟨AH, aAH, hAH⟩ := Space.line_from_points a h (by euclid_finish)
  obtain ⟨BG, bBG, gBG⟩ := Space.line_from_points b g (by euclid_finish)
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨HG, hHG, gHG⟩ := Space.line_from_points h g (by euclid_finish)
  obtain ⟨AG, aAG, gAG⟩ := Space.line_from_points a g (by euclid_finish)
  obtain ⟨_, _, _, q₅⟩ := proposition_16 AH BG τ₁ τ₂ ψ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, q₆⟩ := proposition_16 AB HG σ₁ σ₂ ψ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have := q₅ a aAH
  have := q₅ h hAH
  have := q₆ a aAB
  have := q₆ b bAB
  have uAH : u.onLine AH := by euclid_finish
  have sBG : s.onLine BG := by euclid_finish
  obtain ⟨a', oa⟩ := Space.pull_point a ψ aψ
  obtain ⟨b', ob⟩ := Space.pull_point b ψ bψ
  obtain ⟨g', og⟩ := Space.pull_point g ψ gψ
  obtain ⟨h', oh⟩ := Space.pull_point h ψ hψ
  obtain ⟨u', ou⟩ := Space.pull_point u ψ (by euclid_finish)
  obtain ⟨s', os⟩ := Space.pull_point s ψ (by euclid_finish)
  obtain ⟨AH', oAH⟩ := Space.pull_line AH ψ (by euclid_finish)
  obtain ⟨BG', oBG⟩ := Space.pull_line BG ψ (by euclid_finish)
  obtain ⟨AB', oAB⟩ := Space.pull_line AB ψ (by euclid_finish)
  obtain ⟨HG', oHG⟩ := Space.pull_line HG ψ (by euclid_finish)
  obtain ⟨AG', oAG⟩ := Space.pull_line AG ψ (by euclid_finish)
  have := pull_parallel AH BG AH' BG' ψ ⟨oAH, oBG, q₅⟩
  have := pull_parallel AB HG AB' HG' ψ ⟨oAB, oHG, q₆⟩
  have dψ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : ψ.over x₀ x)
    (hy : ψ.over y₀ y) => Space.over_dist ψ x₀ y₀ x y ⟨hx, hy⟩
  have := Space.over_between' ψ a' u' h' a u h ⟨oa, ou, oh, m₁⟩
  have := Space.over_between' ψ b' s' g' b s g ⟨ob, os, og, m₂⟩
  rw [dψ _ _ _ _ oa ou, dψ _ _ _ _ ou oh] at n₁
  rw [dψ _ _ _ _ ob os, dψ _ _ _ _ os og] at n₂
  rw [dψ _ _ _ _ oa oh, dψ _ _ _ _ ob og] at hah
  have on := fun (x : Space.Point) (x' : Point) (L : Space.Line) (L' : Line)
    (hx : ψ.over x' x) (hL : ψ.overLine L' L) (h : x.onLine L) =>
    Space.over_on_line' ψ x' L' x L ⟨hx, hL, h⟩
  -- the midpoint `t` of `ag` is the midpoint of `us` [`half_join`]. Missed by Euclid.
  obtain ⟨t', ht, ht'⟩ := Elements.Book1.proposition_10 a' g' AG' ⟨on _ _ _ _ oa oAG aAG,
    on _ _ _ _ og oAG gAG, Space.over_ne ψ a' g' a g ⟨oa, og, by euclid_finish⟩⟩
  have hah₀ : a' ≠ h' := Space.over_ne ψ a' h' a h ⟨oa, oh, by euclid_finish⟩
  obtain ⟨k₁, k₂⟩ := diagonal_center a' b' g' h' u' s' t' AH' BG' AB' HG' AG'
    ⟨on _ _ _ _ oa oAH aAH, on _ _ _ _ oh oAH hAH, on _ _ _ _ ob oBG bBG,
      on _ _ _ _ og oBG gBG, on _ _ _ _ oa oAB aAB, on _ _ _ _ ob oAB bAB,
      on _ _ _ _ oh oHG hHG, on _ _ _ _ og oHG gHG, on _ _ _ _ oa oAG aAG,
      on _ _ _ _ og oAG gAG, ‹_›, ‹_›,
      fun h' => q₅ b (Space.over_on_line ψ b' AH' b AH ⟨ob, oAH, h'⟩) bBG, hah₀, ‹_›, n₁,
        ‹_›, n₂, hah, ht, ht'⟩
  obtain ⟨t, ot⟩ := Space.push_point t' ψ
  refine ⟨t, Space.over_between ψ _ _ _ _ _ _ ⟨oa, ot, og, ht⟩,
    Space.over_between ψ _ _ _ _ _ _ ⟨ou, ot, os, k₁⟩, ?_, ?_⟩
  · rw [dψ _ _ _ _ oa ot, dψ _ _ _ _ ot og]; exact ht'
  · rw [dψ _ _ _ _ ou ot, dψ _ _ _ _ ot os]; exact k₂

end Elements.Book11
