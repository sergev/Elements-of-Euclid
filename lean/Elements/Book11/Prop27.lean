import Elements.Book11.Prop25

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The angles of the face `abcd`: opposite angles equal [Prop. 1.34], and two at a side
make two right angles [Prop. 1.29]. -/
theorem Parallelepiped.base_angles {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.angle b c d = Space.angle d a b ∧ Space.angle c d a = Space.angle a b c ∧
    Space.angle d a b + Space.angle a b c = ∟ + ∟ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hτ a aτ
  have := hτ d dτ
  have := hσ a aσ
  have := hσ b bσ
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AD, hA', hD'⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, hB', hC'⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have := p₁ a hA
  have := p₂ a hA'
  have := p₂ d hD'
  obtain ⟨a', oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨b', ob⟩ := Space.pull_point b π₁ b₁
  obtain ⟨c', oc⟩ := Space.pull_point c π₁ c₁
  obtain ⟨d', od⟩ := Space.pull_point d π₁ d₁
  obtain ⟨AB', oAB⟩ := Space.pull_line AB π₁ (by euclid_finish)
  obtain ⟨DC', oDC⟩ := Space.pull_line DC π₁ (by euclid_finish)
  obtain ⟨AD', oAD⟩ := Space.pull_line AD π₁ (by euclid_finish)
  obtain ⟨BC', oBC⟩ := Space.pull_line BC π₁ (by euclid_finish)
  have := pull_parallel AB DC AB' DC' π₁ ⟨oAB, oDC, p₁⟩
  have := pull_parallel AD BC AD' BC' π₁ ⟨oAD, oBC, p₂⟩
  euclid_apply line_from_points b' d' as BD'
  obtain ⟨-, -, h₁, h₂, -⟩ :=
    Elements.Book1.proposition_34 a' b' d' c' AB' DC' AD' BC' BD' (by euclid_finish)
  euclid_apply extend_point AD' d' a' as x'
  euclid_apply extend_point BC' c' b' as y'
  euclid_apply extend_point AB' b' a' as z'
  obtain ⟨-, -, h₃⟩ :=
    Elements.Book1.proposition_29' x' d' y' c' z' a' b' AD' BC' AB' (by euclid_finish)
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The angle at `e` of the opposite face is the angle at `a` [Prop. 11.10]. -/
theorem Parallelepiped.top_angle {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.angle h e f = Space.angle d a b := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hτ a aτ
  have := hτ e eτ
  have := hσ a aσ
  have := hσ e eσ
  have := hπ a a₁
  obtain ⟨AD, hA, hD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨AB, hA', hB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨EH, hE, hH⟩ := Space.line_from_points e h (by euclid_finish)
  obtain ⟨EF, hE', hF⟩ := Space.line_from_points e f (by euclid_finish)
  exact (proposition_10 d a b h e f AD AB EH EF τ₁ σ₁ ⟨hD, hA, hA', hB, hH, hE, hE', hF,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    fun p h₁ h₂ => hπ p (by euclid_finish) (by euclid_finish),
    fun p h₁ h₂ => hπ p (by euclid_finish) (by euclid_finish),
    same_side_of_parallel d h σ₁ σ₂ ⟨hσ, dσ, hσ'⟩,
    same_side_of_parallel b f τ₁ τ₂ ⟨hτ, bτ, fτ⟩⟩).symm

/-- The faces `abcd`, `a'b'c'd'` are similar when the angles at `a`, `a'` are equal and
the sides about them proportional: the other angles follow [Props. 1.29, 1.34], and the
other sides are the opposite ones [Prop. 1.34]. -/
theorem Parallelepiped.base_similar
    {a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂)
    (P' : Parallelepiped a' b' c' d' e' f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂')
    (hA : Space.angle d a b = Space.angle d' a' b')
    (hR : seg a b ∶ seg a d ∷ seg a' b' ∶ seg a' d') : SimilarPgrams a b c d a'
      b' c' d' := by
  obtain ⟨k₁, k₂, k₃⟩ := P.base_angles
  obtain ⟨k₁', k₂', k₃'⟩ := P'.base_angles
  obtain ⟨l₁, l₂⟩ := P.face
  obtain ⟨l₁', l₂'⟩ := P'.face
  have s := Space.dist_symm
  refine ⟨hA, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · exact Proportional.of_size hR.inv (s a d) rfl (s a' d') rfl
  · exact Proportional.of_size hR rfl l₂ rfl l₂'
  · exact Proportional.of_size hR.inv l₂ (l₁.trans (s d c)) l₂' (l₁'.trans (s d' c'))
  · exact Proportional.of_size hR (l₁.trans (s d c)) (s a d)
      (l₁'.trans (s d' c')) (s a' d')

/-- Parallelepipeds `abcd`-`efgh`, `a'b'c'd'`-`e'f'g'h'` with the plane angles at `a`,
`a'` equal and the edges about them proportional are similar (Def. 11.9): the three faces
at `a` are similar to those at `a'`, and the opposite faces are equal and similar to them
[Prop. 11.24]. -/
theorem Parallelepiped.similar {a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂)
    (P' : Parallelepiped a' b' c' d' e' f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂')
    (hA₁ : Space.angle d a b = Space.angle d' a' b')
    (hA₂ : Space.angle e a b = Space.angle e' a' b')
    (hA₃ : Space.angle e a d = Space.angle e' a' d')
    (hR₁ : seg a b ∶ seg a d ∷ seg a' b' ∶ seg a' d')
    (hR₂ : seg a b ∶ seg a e ∷ seg a' b' ∶ seg a' e') :
    SimilarSolids a b c d e f g h a' b' c' d' e' f' g' h' := by
  have hR₃ := Proportional.exAequali hR₁.inv hR₂
  -- the edges of the opposite faces [Prop. 1.34]
  obtain ⟨m₁, -⟩ := P.turn₁.face
  obtain ⟨m₁', -⟩ := P'.turn₁.face
  obtain ⟨m₂, m₃⟩ := P.turn₂.turn₁.face
  obtain ⟨m₂', m₃'⟩ := P'.turn₂.turn₁.face
  obtain ⟨m₄, m₅⟩ := P.face
  obtain ⟨m₄', m₅'⟩ := P'.face
  obtain ⟨-, m₆⟩ := P.turn₁.face
  obtain ⟨-, m₆'⟩ := P'.turn₁.face
  refine ⟨P.base_similar P' hA₁ hR₁, P.flip.base_similar P'.flip ?_ ?_,
    P.turn₁.base_similar P'.turn₁ hA₂ hR₂, P.turn₁.flip.base_similar P'.turn₁.flip ?_ ?_,
    P.turn₂.turn₁.base_similar P'.turn₂.turn₁ hA₃ hR₃,
    P.turn₂.turn₁.flip.base_similar P'.turn₂.turn₁.flip ?_ ?_⟩
  · rw [P.top_angle, P'.top_angle, hA₁]
  · exact Proportional.of_size hR₁ m₁ m₂ m₁' m₂'
  · rw [P.turn₁.top_angle, P'.turn₁.top_angle, hA₂]
  · exact Proportional.of_size hR₂ m₄ m₃ m₄' m₃'
  · rw [P.turn₂.turn₁.top_angle, P'.turn₂.turn₁.top_angle, hA₃]
  · exact Proportional.of_size hR₃ m₅ m₆ m₅' m₆'

/-- Two straight lines in two planes through a common point are one line. -/
theorem line_of_planes : ∀ (L M : Space.Line) (π σ : Space.Plane) (x c : Space.Point),
    L.inPlane π ∧ L.inPlane σ ∧ M.inPlane π ∧ M.inPlane σ ∧ x.onLine L ∧ x.onLine M ∧
    c.onPlane π ∧ ¬ c.onPlane σ → L = M := by
  rintro L M π σ x c ⟨hLπ, hLσ, hMπ, hMσ, hxL, hxM, hc, hcσ⟩
  obtain ⟨l, hl, hlx⟩ := exists_point_ne L x
  obtain ⟨m, hm, hmx⟩ := exists_point_ne M x
  by_contra hLM
  have hmL : ¬ m.onLine L := fun h =>
    hLM (Space.line_unique x m L M ⟨hmx.symm, hxL, h, hxM, hm⟩)
  have := Space.plane_unique x l m L π σ ⟨hlx.symm, hxL, hl, hmL, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish⟩
  exact hcσ (this ▸ hc)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- To complete the parallelepiped on the straight lines `ab`, `ad`, `ae` of a solid angle
at `a`: through each, the plane parallel to the plane of the other two [`parallel_plane`];
the other vertices are where these planes meet [`meets_parallel_plane`]. -/
theorem complete_solid : ∀ (a b d e : Space.Point), SolidAngle a b d e →
    ∃ (c f g h : Space.Point) (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
      Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ := by
  intro a b d e hS
  have hab := hS.ne
  have had := hS.swap₁.ne
  have hae := hS.swap₂.swap₁.ne
  obtain ⟨π₁, a₁, b₁, d₁⟩ := Space.plane_from_points a b d
  obtain ⟨σ₁, aσ, bσ, eσ⟩ := Space.plane_from_points a b e
  obtain ⟨τ₁, aτ, dτ, eτ⟩ := Space.plane_from_points a d e
  have he₁ : ¬ e.onPlane π₁ := hS π₁ a₁ b₁ d₁
  have hdσ : ¬ d.onPlane σ₁ := hS.swap₂ σ₁ aσ bσ eσ
  have hbτ : ¬ b.onPlane τ₁ := hS.swap₁.swap₂ τ₁ aτ dτ eτ
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b hab
  obtain ⟨AD, hA', hD⟩ := Space.line_from_points a d had
  obtain ⟨AE, hA'', hE⟩ := Space.line_from_points a e hae
  have hdAB := hS.off_line AB hA hB
  have heAB := hS.swap₂.off_line AB hA hB
  have heAD := hS.swap₁.swap₂.off_line AD hA' hD
  have hAB : AB ≠ AD := fun h => hdAB (h ▸ hD)
  have hAE : AB ≠ AE := fun h => heAB (h ▸ hE)
  have hDE : AD ≠ AE := fun h => heAD (h ▸ hE)
  -- the planes through `e`, `d`, `b` parallel to `abd`, `abe`, `ade`
  obtain ⟨π₂, e₂, hπ⟩ := parallel_plane e a b d AB AD π₁ ⟨hA, hB, hA', hD, hab, had, hAB,
    by euclid_finish, by euclid_finish, he₁⟩
  obtain ⟨σ₂, dσ₂, hσ⟩ := parallel_plane d a b e AB AE σ₁ ⟨hA, hB, hA'', hE, hab, hae,
    hAE, by euclid_finish, by euclid_finish, hdσ⟩
  obtain ⟨τ₂, bτ₂, hτ⟩ := parallel_plane b a d e AD AE τ₁ ⟨hA', hD, hA'', hE, had, hae,
    hDE, by euclid_finish, by euclid_finish, hbτ⟩
  have ha₂ : ¬ a.onPlane π₂ := fun h => hπ a h a₁
  have haσ₂ : ¬ a.onPlane σ₂ := fun h => hσ a h aσ
  have haτ₂ : ¬ a.onPlane τ₂ := fun h => hτ a h aτ
  have hdτ₂ : ¬ d.onPlane τ₂ := fun h => hτ d h dτ
  -- `c` on the common section of `σ₂`, `π₁`, and on `τ₂`
  obtain ⟨M, hMσ, hMπ, hM⟩ := proposition_3 d σ₂ π₁ ⟨fun h => haσ₂ (h ▸ a₁), dσ₂, d₁⟩
  have hdM := hM d dσ₂ d₁
  obtain ⟨c, hcM, cτ₂⟩ := meets_parallel_plane d b M π₁ τ₁ τ₂ ⟨hMπ, hdM, dτ, fun h =>
    haσ₂ (by
      have := line_of_planes AD M π₁ τ₁ d b ⟨by euclid_finish, by euclid_finish, hMπ, h,
        hD, hdM, b₁, hbτ⟩
      euclid_finish), hτ, b₁, bτ₂⟩
  -- `f` on the common section of `σ₁`, `τ₂`, and on `π₂`
  obtain ⟨N, hNσ, hNτ, hN⟩ := proposition_3 b σ₁ τ₂ ⟨fun h => haτ₂ (h ▸ aσ), bσ, bτ₂⟩
  have hbN := hN b bσ bτ₂
  obtain ⟨f, hfN, f₂⟩ := meets_parallel_plane b e N σ₁ π₁ π₂ ⟨hNσ, hbN, b₁, fun h =>
    haτ₂ (by
      have := line_of_planes AB N π₁ σ₁ b d ⟨by euclid_finish, by euclid_finish, h, hNσ,
        hB, hbN, d₁, hdσ⟩
      euclid_finish), hπ, eσ, e₂⟩
  -- `h` on the common section of `σ₂`, `τ₁`, and on `π₂`
  obtain ⟨K, hKσ, hKτ, hK⟩ := proposition_3 d σ₂ τ₁ ⟨fun h => haσ₂ (h ▸ aτ), dσ₂, dτ⟩
  have hdK := hK d dσ₂ dτ
  obtain ⟨h, hhK, h₂⟩ := meets_parallel_plane d e K τ₁ π₁ π₂ ⟨hKτ, hdK, d₁, fun h =>
    haσ₂ (by
      have := line_of_planes AD K π₁ τ₁ d b ⟨by euclid_finish, by euclid_finish, h, hKτ,
        hD, hdK, b₁, hbτ⟩
      euclid_finish), hπ, eτ, e₂⟩
  -- `g` on the common section of `σ₂`, `τ₂`, and on `π₂`
  have cσ₂ : c.onPlane σ₂ := by euclid_finish
  have c₁ : c.onPlane π₁ := by euclid_finish
  obtain ⟨J, hJσ, hJτ, hJ⟩ := proposition_3 c σ₂ τ₂ ⟨fun h => hdτ₂ (h ▸ dσ₂), cσ₂, cτ₂⟩
  have hcJ := hJ c cσ₂ cτ₂
  obtain ⟨g, hgJ, g₂⟩ := meets_parallel_plane c h J σ₂ π₁ π₂ ⟨hJσ, hcJ, c₁, fun h' =>
    hdτ₂ (by
      have := line_of_planes M J π₁ σ₂ c a ⟨hMπ, hMσ, h', hJσ, hcM, hcJ, a₁, haσ₂⟩
      euclid_finish), hπ, by euclid_finish, h₂⟩
  exact ⟨c, f, g, h, π₁, π₂, σ₁, σ₂, τ₁, τ₂, fun p h₁ h₂ => hπ p h₂ h₁,
    fun p h₁ h₂ => hσ p h₂ h₁, fun p h₁ h₂ => hτ p h₂ h₁, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂,
    aσ, bσ, by euclid_finish, eσ, dσ₂, cσ₂, by euclid_finish, by euclid_finish, aτ, dτ,
    by euclid_finish, eτ, bτ₂, cτ₂, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- On the ray from `p` through `l`, a point `s` with `ab : cd :: pq : ps` [Prop. 6.12].
-/
theorem fourth_on_ray : ∀ (p l q a b c d : Space.Point) (PL : Space.Line),
    p.onLine PL ∧ l.onLine PL ∧ p ≠ l ∧ p ≠ q ∧ a ≠ b ∧ c ≠ d →
    ∃ s : Space.Point, s.onLine PL ∧ s ≠ p ∧ ¬ Space.between s p l ∧
      seg a b ∶ seg c d ∷ seg p q ∶ seg p s := by
  rintro p l q a b c d PL ⟨hp, hl, hpl, hpq, hab, hcd⟩
  obtain ⟨ψ, pψ, lψ, qψ⟩ := Space.plane_from_points p l q
  obtain ⟨π, aπ, bπ, -⟩ := Space.plane_from_points a b a
  obtain ⟨χ, cχ, dχ, -⟩ := Space.plane_from_points c d c
  obtain ⟨p', op⟩ := Space.pull_point p ψ pψ
  obtain ⟨l', ol⟩ := Space.pull_point l ψ lψ
  obtain ⟨q', oq⟩ := Space.pull_point q ψ qψ
  obtain ⟨a', oa⟩ := Space.pull_point a π aπ
  obtain ⟨b', ob⟩ := Space.pull_point b π bπ
  obtain ⟨c', oc⟩ := Space.pull_point c χ cχ
  obtain ⟨d', od⟩ := Space.pull_point d χ dχ
  obtain ⟨PL', oPL⟩ := Space.pull_line PL ψ (by euclid_finish)
  obtain ⟨x, y, hxy⟩ := Elements.Book6.proposition_12 a' b' c' d' p' q' (by euclid_finish)
  have : x ≠ y := size_segment_pos.mp hxy.2.2.2.1
  obtain ⟨s', hs', hsp, hb, hd⟩ := Elements.Book6.lay_on_ray p' l' x y PL'
    ⟨⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, this⟩
  obtain ⟨s, os⟩ := Space.push_point s' ψ
  refine ⟨s, by euclid_finish, by euclid_finish, fun h => hb
    (Space.over_between' ψ _ _ _ _ _ _
    ⟨os, op, ol, h⟩), Proportional.of_size hxy ?_ ?_ ?_ ?_⟩
  · exact (Space.over_dist π a' b' a b ⟨oa, ob⟩).symm
  · exact (Space.over_dist χ c' d' c d ⟨oc, od⟩).symm
  · exact (Space.over_dist ψ p' q' p q ⟨op, oq⟩).symm
  · rw [size_seg, Space.over_dist ψ p' s' p s ⟨op, os⟩, size_segment, hd]

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- To describe on a given straight line `pq` a parallelepiped similar, and similarly laid
out, to a given parallelepiped `abcd`-`efgh`: at `p` a solid angle equal to that at `a`
[Prop. 11.26], its straight lines `pq`, `ps`, `pt` in the ratios of `ab`, `ad`, `ae`
[Props. 6.12, 5.22], and the solid completed; its faces are similar to the faces of the
given solid (Def. 11.9). -/
theorem proposition_27 : ∀ (p q a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
    p ≠ q ∧ Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    ∃ (r s t u v w : Space.Point) (π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane),
      Parallelepiped p q r s t u v w π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧
      SimilarSolids p q r s t u v w a b c d e f g h := by
  rintro p q a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ⟨hpq, P⟩
  have P' := P
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P'
  have := hτ a aτ
  have := hσ a aσ
  have := hπ a a₁
  have hab : a ≠ b := by euclid_finish
  have had : a ≠ d := by euclid_finish
  have hae : a ≠ e := by euclid_finish
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b hab
  have hdAB : ¬ d.onLine AB := fun h' => hσ d (by euclid_finish) dσ
  -- the solid angle at `a`
  have hS : SolidAngle a b d e := fun ψ ha hb hd he => hπ e (by
    have := Space.plane_unique a b d AB ψ π₁ ⟨hab, hA, hB, hdAB, ha, hb, hd, a₁, b₁, d₁⟩
    exact this ▸ he) e₂
  -- an equal one at `p` on `pq` [Prop. 11.26]
  obtain ⟨l, k, hS', h₁, h₂, h₃⟩ := proposition_26 p q a b d e ⟨hpq, hS⟩
  have hpl := hS'.swap₁.ne
  have hpk := hS'.swap₂.swap₁.ne
  obtain ⟨PL, hp, hl⟩ := Space.line_from_points p l hpl
  obtain ⟨PK, hp', hk⟩ := Space.line_from_points p k hpk
  have hqPL := hS'.swap₁.off_line PL hp hl
  have hqPK := hS'.swap₂.swap₁.off_line PK hp' hk
  have hkPL := hS'.swap₁.swap₂.off_line PL hp hl
  -- `ps`, `pt` with `ab : ad :: pq : ps`, `ab : ae :: pq : pt` [Prop. 6.12]
  obtain ⟨s, hs, hsp, hbs, hR₁⟩ := fourth_on_ray p l q a b a d PL
    ⟨hp, hl, hpl, hpq, hab, had⟩
  obtain ⟨t, ht, htp, hbt, hR₂⟩ := fourth_on_ray p k q a b a e PK
    ⟨hp', hk, hpk, hpq, hab, hae⟩
  have htPL : ¬ t.onLine PL := fun h' => hkPL (by
    have := Space.line_unique p t PL PK ⟨htp.symm, hp, h', hp', ht⟩
    exact this ▸ hk)
  have hlPK : ¬ l.onLine PK := fun h' => hkPL (by
    have := Space.line_unique p l PL PK ⟨hpl, hp, hl, hp', h'⟩
    exact this ▸ hk)
  -- the angles at `p` are those at `a`
  have k₁ := angle_same_ray q p s l PL ⟨hp, hs, hl, hsp, hpl.symm, hbs, hqPL⟩
  have k₂ := angle_same_ray q p t k PK ⟨hp', ht, hk, htp, hpk.symm, hbt, hqPK⟩
  have k₃ := angle_same_ray t p s l PL ⟨hp, hs, hl, hsp, hpl.symm, hbs, htPL⟩
  have k₄ := angle_same_ray l p t k PK ⟨hp', ht, hk, htp, hpk.symm, hbt, hlPK⟩
  have hS'' : SolidAngle p q s t := fun ψ hpψ hqψ hsψ htψ => hS' ψ hpψ hqψ
    (by euclid_finish) (by euclid_finish)
  -- complete the solid
  obtain ⟨r, u, v, w, π₁', π₂', σ₁', σ₂', τ₁', τ₂', Q⟩ := complete_solid p q s t hS''
  refine ⟨r, s, t, u, v, w, π₁', π₂', σ₁', σ₂', τ₁', τ₂', Q,
    Q.similar P ?_ ?_ ?_ hR₁.symm hR₂.symm⟩
  · have := Space.angle_symm s p q ⟨hsp, hpq.symm⟩
    have := Space.angle_symm b a d ⟨hab.symm, had.symm⟩
    linarith
  · have := Space.angle_symm t p q ⟨htp, hpq.symm⟩
    have := Space.angle_symm b a e ⟨hab.symm, hae.symm⟩
    linarith
  · have := Space.angle_symm t p l ⟨htp, hpl.symm⟩
    have := Space.angle_symm k p l ⟨hpk.symm, hpl.symm⟩
    linarith

end Elements.Book11
