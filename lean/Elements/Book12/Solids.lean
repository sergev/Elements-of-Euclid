import Elements.Book12.Prop09

/-
Cones and upright solids on the figures of a plane (`coneOver`, `columnOver`): they are
bounded, a cut of the base by a straight line is a cut of the solid by a plane, and on a
triangle they are Book 11's pyramid and prism. So the solids on the figures of one plane
have what `AreaLike` asks, and the exhaustion of the circle is that of the cone and the
cylinder.
-/

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! Distances -/

/-- Prop. 1.20 for any three points: `ac` is not greater than `ab`, `bc` together. -/
theorem dist_le : ∀ (a b c : Point), |(a─c)| ≤ |(a─b)| + |(b─c)| := by
  intro a b c
  have n₁ := segment_gte_zero (a─b)
  have n₂ := segment_gte_zero (b─c)
  by_cases hab : a = b
  · subst hab; linarith
  by_cases hbc : b = c
  · subst hbc; linarith
  by_cases hac : a = c
  · subst hac
    have := zero_segment_onlyif a a rfl
    linarith
  obtain ⟨AB, hAB⟩ := line_from_points a b hab
  by_cases hc : c.onLine AB
  · rcases between_points a b c AB ⟨hab, hbc, fun h => hac h.symm, hAB.1, hAB.2, hc⟩
      with h | h | h <;> euclid_finish
  · obtain ⟨BC, hBC⟩ := line_from_points b c hbc
    obtain ⟨AC, hAC⟩ := line_from_points a c hac
    have := Elements.Book1.proposition_20 b a c AB AC BC (by euclid_finish)
    euclid_finish

/-- The same in space. -/
theorem sdist_le (a b c : Space.Point) :
    Space.dist a c ≤ Space.dist a b + Space.dist b c := by
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  obtain ⟨c', oc⟩ := Space.pull_point c π hc
  rw [Space.over_dist π a' c' a c ⟨oa, oc⟩, Space.over_dist π a' b' a b ⟨oa, ob⟩,
    Space.over_dist π b' c' b c ⟨ob, oc⟩]
  exact dist_le a' b' c'

/-- The points of a circle are no further from the centre than the radius. -/
theorem disc_dist : ∀ (o e p : Point) (α : Circle),
    o.isCentre α ∧ e.onCircle α ∧ p ∈ disc α → |(o─p)| ≤ |(o─e)| := by
  rintro o e p α ⟨ho, he, hp | hp⟩ <;> euclid_finish

/-! The solids are bounded -/

/-- The cone on a bounded figure is bounded. -/
theorem sbounded_coneOver {R : Set Point} (hR : Bounded R) (t : Space.Point)
    (π : Space.Plane) : SBounded (coneOver t π R) := by
  obtain ⟨α, o', ho, hα⟩ := hR
  obtain ⟨e', he⟩ := exists_point_on_circle α
  obtain ⟨o, oo⟩ := Space.push_point o' π
  refine ⟨t, Space.dist t o + |(o'─e')|, ?_⟩
  have h₀ := Space.dist_nonneg t o
  have h₁ : (0 : ℝ) ≤ |(o'─e')| := by euclid_finish
  rintro p (rfl | ⟨q, ⟨q', hq', oq⟩, hpq⟩)
  · show Space.dist p p ≤ _
    rw [Space.dist_self]; linarith
  · have h₂ := disc_dist o' e' q' α ⟨ho, he, hα hq'⟩
    have h₃ := Space.over_dist π o' q' o q ⟨oo, oq⟩
    have h₄ := sdist_le t o q
    show Space.dist t p ≤ _
    rcases hpq with rfl | hpq
    · linarith
    · have := dist_between t p q hpq
      have := Space.dist_nonneg p q
      linarith

/-- The upright solid on a bounded figure is bounded. -/
theorem sbounded_columnOver {R : Set Point} (hR : Bounded R) (π : Space.Plane)
    (s : Space.Point) (h : ℝ) : SBounded (columnOver π s h R) := by
  obtain ⟨α, o', ho, hα⟩ := hR
  obtain ⟨e', he⟩ := exists_point_on_circle α
  obtain ⟨o, oo⟩ := Space.push_point o' π
  refine ⟨o, |(o'─e')| + max h 0, ?_⟩
  rintro p ⟨q, ⟨q', hq', oq⟩, hpq⟩
  have h₂ := disc_dist o' e' q' α ⟨ho, he, hα hq'⟩
  have h₃ := Space.over_dist π o' q' o q ⟨oo, oq⟩
  have h₅ := le_max_right h 0
  have h₆ := le_max_left h 0
  show Space.dist o p ≤ _
  rcases hpq with rfl | ⟨-, -, hpq⟩
  · linarith
  · have := sdist_le o q p
    have := Space.dist_symm p q
    linarith

/-! Planes through a straight line of the base -/

/-- The straight line joining points on one side of `L` does not meet `L`. -/
theorem no_cross : ∀ (p q x : Point) (L : Line),
    p.sameSide q L ∧ between p x q → ¬ x.onLine L := by
  rintro p q x L ⟨h, hb⟩
  euclid_finish

section
variable {π σ : Space.Plane} {L' : Line} {L : Space.Line}

/-- A point common to the plane `π` and another plane `σ` through its straight line `L`
is on `L` [Prop. 11.3]. -/
theorem on_section (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {z : Space.Point} (zπ : z.onPlane π) (zσ : z.onPlane σ) : z.onLine L := by
  by_contra hz
  obtain ⟨a', ha'⟩ := line_nonempty L'
  obtain ⟨b', hb'⟩ := exists_distincts_points_on_line L' a'
  obtain ⟨a, oa⟩ := Space.push_point a' π
  obtain ⟨b, ob⟩ := Space.push_point b' π
  have aL := Space.over_on_line π a' L' a L ⟨oa, oL, ha'⟩
  have bL := Space.over_on_line π b' L' b L ⟨ob, oL, hb'.2⟩
  have hab : a ≠ b := fun h => hb'.1 (Space.over_inj π a' b' b ⟨h ▸ oa, ob⟩)
  have hπ := Space.over_line_in_plane π L' L oL
  exact hne (Space.plane_unique a b z L π σ ⟨hab, aL, bL, hz,
    Space.on_plane_of_in_plane a L π ⟨aL, hπ⟩, Space.on_plane_of_in_plane b L π ⟨bL, hπ⟩,
    zπ, Space.on_plane_of_in_plane a L σ ⟨aL, hσ⟩,
    Space.on_plane_of_in_plane b L σ ⟨bL, hσ⟩, zσ⟩)

/-- Points of `π` on one side of its straight line `L` are on one side of another plane
`σ` through `L`: the converse of `pull_same_side`. -/
theorem push_same_side (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {p' q' : Point} {p q : Space.Point} (op : π.over p' p) (oq : π.over q' q)
    (h : p'.sameSide q' L') : p.sameSide q σ := by
  have pπ := Space.over_on_plane π p' p op
  have qπ := Space.over_on_plane π q' q oq
  have hp : ¬ p.onPlane σ := fun hp => off_of_sameSide p' q' L' h
    (Space.over_on_line' π p' L' p L ⟨op, oL, on_section oL hσ hne pπ hp⟩)
  have hq : ¬ q.onPlane σ := fun hq => off_of_sameSide q' p' L' (by euclid_finish)
    (Space.over_on_line' π q' L' q L ⟨oq, oL, on_section oL hσ hne qπ hq⟩)
  by_contra hs
  obtain ⟨x, xσ, hx⟩ := Space.cross_plane p q σ ⟨hp, hq, hs⟩
  have xπ := Space.between_on_plane p x q π ⟨hx, pπ, qπ⟩
  obtain ⟨x', ox⟩ := Space.pull_point x π xπ
  exact no_cross p' q' x' L' ⟨h, Space.over_between' π p' x' q' p x q ⟨op, ox, oq, hx⟩⟩
    (Space.over_on_line' π x' L' x L ⟨ox, oL, on_section oL hσ hne xπ xσ⟩)

/-- A point of `π` is on the side of `x` of the plane `σ` through `L`, or in it, just
when it is so of `L` in `π`. -/
theorem halfSpace_iff (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {q' x' : Point} {q x : Space.Point} (oq : π.over q' q) (ox : π.over x' x) :
    q ∈ halfSpace σ x ↔ q' ∈ halfPlane L' x' := by
  have qπ := Space.over_on_plane π q' q oq
  constructor
  · rintro (h | h)
    · exact Or.inl (Space.over_on_line' π q' L' q L ⟨oq, oL, on_section oL hσ hne qπ h⟩)
    · exact Or.inr (pull_same_side q x L q' x' L' π σ ⟨oq, ox, oL, hσ, h⟩)
  · rintro (h | h)
    · exact Or.inl (Space.on_plane_of_in_plane q L σ
        ⟨Space.over_on_line π q' L' q L ⟨oq, oL, h⟩, hσ⟩)
    · exact Or.inr (push_same_side oL hσ hne oq ox h)

end

/-- A straight line from a point `t` of a plane `σ` has its points on the side of `σ` of
its end, or in `σ` with it. -/
theorem ray_halfSpace {t p q x : Space.Point} {σ : Space.Plane} (tσ : t.onPlane σ)
    (h : Space.between t p q) : p ∈ halfSpace σ x ↔ q ∈ halfSpace σ x := by
  by_cases hq : q.onPlane σ
  · have hp := Space.between_on_plane t p q σ ⟨h, tσ, hq⟩
    exact ⟨fun _ => Or.inl hq, fun _ => Or.inl hp⟩
  · have hs := Space.ray_same_side t p q σ ⟨h, tσ, hq⟩
    have hp := (Space.same_side_not_on p q σ hs).1
    constructor
    · rintro (h' | h')
      · exact absurd h' hp
      · exact Or.inr (Space.same_side_trans q p x σ ⟨Space.same_side_symm p q σ hs, h'⟩)
    · rintro (h' | h')
      · exact absurd h' hq
      · exact Or.inr (Space.same_side_trans p q x σ ⟨hs, h'⟩)

/-! The cone cut by a plane through its apex -/

/-- The cone on a figure cut by a straight line `L'` is the cone cut by the plane `σ`
through the apex and the straight line. -/
theorem coneOver_inter {t x : Space.Point} {π σ : Space.Plane} {R : Set Point} {L' : Line}
    {L : Space.Line} {x' : Point} (ht : ¬ t.onPlane π) (oL : π.overLine L' L)
    (hσ : L.inPlane σ) (tσ : t.onPlane σ) (ox : π.over x' x) :
    coneOver t π (R ∩ halfPlane L' x') = coneOver t π R ∩ halfSpace σ x := by
  have hne : π ≠ σ := fun h => ht (h ▸ tσ)
  ext p
  constructor
  · rintro (rfl | ⟨q, ⟨q', ⟨hR, hH⟩, oq⟩, hpq⟩)
    · exact ⟨Or.inl rfl, Or.inl tσ⟩
    · refine ⟨Or.inr ⟨q, ⟨q', hR, oq⟩, hpq⟩, ?_⟩
      have hq := (halfSpace_iff oL hσ hne oq ox).mpr hH
      rcases hpq with rfl | hpq
      · exact hq
      · exact (ray_halfSpace tσ hpq).mpr hq
  · rintro ⟨rfl | ⟨q, ⟨q', hR, oq⟩, hpq⟩, hH⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨q, ⟨q', ⟨hR, (halfSpace_iff oL hσ hne oq ox).mp ?_⟩, oq⟩, hpq⟩
      rcases hpq with rfl | hpq
      · exact hH
      · exact (ray_halfSpace tσ hpq).mp hH

/-- C.N. 2 for cones: the cone on a figure cut by a straight line is the cones on the
parts together (`volume_cut`, by the plane through the apex). -/
theorem coneOver_cut {t : Space.Point} {π : Space.Plane} {R : Set Point} {L' : Line}
    {x' y' : Point} (hR : Bounded R) (ht : ¬ t.onPlane π) (h : x'.opposingSides y' L') :
    volumeOf (coneOver t π R) = volumeOf (coneOver t π (R ∩ halfPlane L' x')) +
      volumeOf (coneOver t π (R ∩ halfPlane L' y')) := by
  obtain ⟨L, oL⟩ := Space.push_line L' π
  obtain ⟨σ, hσ, tσ⟩ := Space.plane_from_line L t
  obtain ⟨x, ox⟩ := Space.push_point x' π
  obtain ⟨y, oy⟩ := Space.push_point y' π
  have hne : π ≠ σ := fun h => ht (h ▸ tσ)
  have hx : ¬ x.onPlane σ := fun hx => h.1 (Space.over_on_line' π x' L' x L
    ⟨ox, oL, on_section oL hσ hne (Space.over_on_plane π x' x ox) hx⟩)
  have hy : ¬ y.onPlane σ := fun hy => h.2.1 (Space.over_on_line' π y' L' y L
    ⟨oy, oL, on_section oL hσ hne (Space.over_on_plane π y' y oy) hy⟩)
  have hxy : ¬ x.sameSide y σ := fun hs =>
    h.2.2 (pull_same_side x y L x' y' L' π σ ⟨ox, oy, oL, hσ, hs⟩)
  rw [coneOver_inter ht oL hσ tσ ox, coneOver_inter ht oL hσ tσ oy]
  exact volume_cut _ σ x y (sbounded_coneOver hR t π) hx hy hxy

/-! Planes at right angles to the base -/

/-- The plane through a straight line `L` of `π` at right angles to `π`: it has the
perpendiculars to `π` from the points of `L` [Prop. 11.6], and no others. -/
theorem upright_plane {π : Space.Plane} {L' : Line} {L : Space.Line}
    (oL : π.overLine L' L) : ∃ σ : Space.Plane, L.inPlane σ ∧ π ≠ σ ∧
      ∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine L) := by
  obtain ⟨u', hu'⟩ := line_nonempty L'
  obtain ⟨u, ou⟩ := Space.push_point u' π
  have uL := Space.over_on_line π u' L' u L ⟨ou, oL, hu'⟩
  have hπ := Space.over_line_in_plane π L' L oL
  have uπ := Space.over_on_plane π u' u ou
  obtain ⟨u₁, R₁⟩ := Elements.Book11.proposition_12 u π uπ
  obtain ⟨σ, hσ, u₁σ⟩ := Space.plane_from_line L u₁
  have uσ := Space.on_plane_of_in_plane u L σ ⟨uL, hσ⟩
  have hne : π ≠ σ := fun h => R₁.2.1 (h ▸ u₁σ)
  have hu₁ : u₁ ≠ u := fun h => R₁.2.1 (h ▸ uπ)
  obtain ⟨U, u₁U, uU⟩ := Space.line_from_points u₁ u hu₁
  have hU := Space.line_in_plane u₁ u U σ ⟨hu₁, u₁U, uU, u₁σ, uσ⟩
  have u₁L : ¬ u₁.onLine L := fun h => R₁.2.1 (Space.on_plane_of_in_plane u₁ L π ⟨h, hπ⟩)
  -- a perpendicular from another point `q` is parallel to that from `u`
  have key : ∀ p q : Space.Point, RightToPlane p q π → q ≠ u →
      ∃ ψ : Space.Plane, p.onPlane ψ ∧ q.onPlane ψ ∧ u.onPlane ψ ∧ u₁.onPlane ψ ∧
        ¬ p.onLine U := by
    intro p q R hq
    have hpq : p ≠ q := fun h => R.2.1 (h ▸ R.1)
    obtain ⟨Q, pQ, qQ⟩ := Space.line_from_points p q hpq
    obtain ⟨ψ, hQ, hU', hpar⟩ := Elements.Book11.proposition_6 p q u₁ u Q U π
      ⟨R, R₁, hq, pQ, qQ, u₁U, uU⟩
    exact ⟨ψ, Space.on_plane_of_in_plane p Q ψ ⟨pQ, hQ⟩,
      Space.on_plane_of_in_plane q Q ψ ⟨qQ, hQ⟩,
      Space.on_plane_of_in_plane u U ψ ⟨uU, hU'⟩,
      Space.on_plane_of_in_plane u₁ U ψ ⟨u₁U, hU'⟩, hpar p pQ⟩
  refine ⟨σ, hσ, hne, fun p q R => ⟨fun pσ => ?_, fun qL => ?_⟩⟩
  · by_contra hq
    have hqu : q ≠ u := fun h => hq (h ▸ uL)
    obtain ⟨ψ, pψ, qψ, uψ, u₁ψ, pU⟩ := key p q R hqu
    have := Space.plane_unique u₁ u p U ψ σ ⟨hu₁, u₁U, uU, pU, u₁ψ, uψ, pψ, u₁σ, uσ, pσ⟩
    exact hq (on_section oL hσ hne R.1 (this ▸ qψ))
  · by_cases hqu : q = u
    · subst hqu
      -- two perpendiculars at one point are in a straight line [Prop. 11.13]
      by_cases hs : p.sameSide u₁ π
      · have := Elements.Book11.proposition_13 q u₁ p U π
          ⟨R₁, R, Space.same_side_symm p u₁ π hs, uU, u₁U⟩
        exact Space.on_plane_of_in_plane p U σ ⟨this, hU⟩
      · have hpq : p ≠ q := fun h => R.2.1 (h ▸ R.1)
        obtain ⟨Q, pQ, qQ⟩ := Space.line_from_points p q hpq
        obtain ⟨p₂, p₂Q, hp₂, -⟩ := beyond_space p q p q Q ⟨pQ, qQ, hpq, hpq⟩
        have hp₂q : p₂ ≠ q := fun h => (Space.between_symm p q p₂ hp₂).2.2.2.1 h.symm
        have R₂ := RightToPlane.of_on_line p q p₂ Q π ⟨R, pQ, qQ, p₂Q, hp₂q⟩
        have h₁ : ¬ p.sameSide p₂ π := Space.between_opposite p q p₂ π ⟨hp₂, R.1, R.2.1⟩
        have h₂ : u₁.sameSide p₂ π := Space.same_side_two u₁ p p₂ π
          ⟨R₁.2.1, R.2.1, R₂.2.1, fun h => hs (Space.same_side_symm u₁ p π h), h₁⟩
        have := Elements.Book11.proposition_13 q u₁ p₂ U π ⟨R₁, R₂, h₂, uU, u₁U⟩
        have hQU := Space.line_unique p₂ q Q U ⟨hp₂q, p₂Q, qQ, this, uU⟩
        exact Space.on_plane_of_in_plane p U σ ⟨hQU ▸ pQ, hU⟩
    · obtain ⟨ψ, pψ, qψ, uψ, u₁ψ, -⟩ := key p q R hqu
      have := Space.plane_unique q u u₁ L ψ σ ⟨hqu, qL, uL, u₁L, qψ, uψ, u₁ψ,
        Space.on_plane_of_in_plane q L σ ⟨qL, hσ⟩, uσ, u₁σ⟩
      exact this ▸ pψ

/-- A point above `q`, off the upright plane `σ` on `L`, is on the side of `σ` of `q`. -/
theorem upright_side {π σ : Space.Plane} {L' : Line} {L : Space.Line}
    (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    (V : ∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine L))
    {p q x : Space.Point} (R : RightToPlane p q π) :
    p ∈ halfSpace σ x ↔ q ∈ halfSpace σ x := by
  by_cases hq : q.onLine L
  · exact ⟨fun _ => Or.inl (Space.on_plane_of_in_plane q L σ ⟨hq, hσ⟩),
      fun _ => Or.inl ((V p q R).mpr hq)⟩
  · have hp : ¬ p.onPlane σ := fun h => hq ((V p q R).mp h)
    have hq' : ¬ q.onPlane σ := fun h => hq (on_section oL hσ hne R.1 h)
    have hs : p.sameSide q σ := by
      by_contra hs
      obtain ⟨z, zσ, hz⟩ := Space.cross_plane p q σ ⟨hp, hq', hs⟩
      have hpq : p ≠ q := fun h => R.2.1 (h ▸ R.1)
      obtain ⟨Q, pQ, qQ⟩ := Space.line_from_points p q hpq
      have zQ := Space.between_on_line_1 p z q Q ⟨hz, pQ, qQ⟩
      have hzq : z ≠ q := (Space.between_symm p z q hz).2.2.2.1
      have := RightToPlane.of_on_line p q z Q π ⟨R, pQ, qQ, zQ, hzq⟩
      exact hq ((V z q this).mp zσ)
    constructor
    · rintro (h | h)
      · exact absurd h hp
      · exact Or.inr (Space.same_side_trans q p x σ ⟨Space.same_side_symm p q σ hs, h⟩)
    · rintro (h | h)
      · exact absurd h hq'
      · exact Or.inr (Space.same_side_trans p q x σ ⟨hs, h⟩)

/-- C.N. 2 for upright solids: that on a figure cut by a straight line is those on the
parts together (`volume_cut`, by the plane on the straight line at right angles to the
base). -/
theorem columnOver_cut {π : Space.Plane} {s : Space.Point} {h : ℝ} {R : Set Point}
    {L' : Line} {x' y' : Point} (hR : Bounded R) (hxy : x'.opposingSides y' L') :
    volumeOf (columnOver π s h R) = volumeOf (columnOver π s h (R ∩ halfPlane L' x')) +
      volumeOf (columnOver π s h (R ∩ halfPlane L' y')) := by
  obtain ⟨L, oL⟩ := Space.push_line L' π
  obtain ⟨σ, hσ, hne, V⟩ := upright_plane oL
  obtain ⟨x, ox⟩ := Space.push_point x' π
  obtain ⟨y, oy⟩ := Space.push_point y' π
  have inter : ∀ (z' : Point) (z : Space.Point), π.over z' z →
      columnOver π s h (R ∩ halfPlane L' z') = columnOver π s h R ∩ halfSpace σ z := by
    intro z' z oz
    ext p
    constructor
    · rintro ⟨q, ⟨q', ⟨hq, hH⟩, oq⟩, hpq⟩
      refine ⟨⟨q, ⟨q', hq, oq⟩, hpq⟩, ?_⟩
      have := (halfSpace_iff oL hσ hne oq oz).mpr hH
      rcases hpq with rfl | ⟨R', -⟩
      · exact this
      · exact (upright_side oL hσ hne V R').mpr this
    · rintro ⟨⟨q, ⟨q', hq, oq⟩, hpq⟩, hH⟩
      refine ⟨q, ⟨q', ⟨hq, (halfSpace_iff oL hσ hne oq oz).mp ?_⟩, oq⟩, hpq⟩
      rcases hpq with rfl | ⟨R', -⟩
      · exact hH
      · exact (upright_side oL hσ hne V R').mp hH
  have hx : ¬ x.onPlane σ := fun hx => hxy.1 (Space.over_on_line' π x' L' x L
    ⟨ox, oL, on_section oL hσ hne (Space.over_on_plane π x' x ox) hx⟩)
  have hy : ¬ y.onPlane σ := fun hy => hxy.2.1 (Space.over_on_line' π y' L' y L
    ⟨oy, oL, on_section oL hσ hne (Space.over_on_plane π y' y oy) hy⟩)
  have hs : ¬ x.sameSide y σ := fun hs =>
    hxy.2.2 (pull_same_side x y L x' y' L' π σ ⟨ox, oy, oL, hσ, hs⟩)
  rw [inter x' x ox, inter y' y oy]
  exact volume_cut _ σ x y (sbounded_columnOver hR π s h) hx hy hs

/-! The upright plane on a straight line, as System E's plane -/

/-- Straight lines `fc`, `pq` at right angles to a straight line `M` do not meet
[Prop. 1.28], and `p` is on the side of `q` of `fc`. -/
theorem perp_parallel : ∀ (c q f p : Point) (M FC PQ : Line),
    c.onLine M ∧ q.onLine M ∧ c ≠ q ∧ ¬ f.onLine M ∧ ¬ p.onLine M ∧ ∠ f:c:q = ∟ ∧
    ∠ p:q:c = ∟ ∧
    distinctPointsOnLine f c FC ∧ distinctPointsOnLine p q PQ →
    ¬ PQ.intersectsLine FC ∧ p.sameSide q FC := by
  rintro c q f p M FC PQ ⟨hc, hq, hcq, hf, hp, a₁, a₂, hFC, hPQ⟩
  have par : ¬ PQ.intersectsLine FC := by
    by_contra h
    obtain ⟨x, hx⟩ := intersection_lines PQ FC h
    have hxc : x ≠ c := by euclid_finish
    have hxq : x ≠ q := by euclid_finish
    have b₁ := right_angle_on_lines f c q x q FC M (by euclid_finish)
    have b₂ := right_angle_on_lines p q c x c PQ M (by euclid_finish)
    obtain ⟨XC, hXC⟩ := line_from_points x c hxc
    have := Elements.Book1.proposition_17 x c q FC M PQ (by euclid_finish)
    euclid_finish
  exact ⟨par, by euclid_finish⟩

/-- Two straight lines at right angles to `M` at one point `z` are one [Prop. 1.11]. -/
theorem perp_unique : ∀ (z c p w : Point) (M ZP ZW : Line),
    z.onLine M ∧ c.onLine M ∧ z ≠ c ∧ ¬ p.onLine M ∧ ¬ w.onLine M ∧ ∠ p:z:c = ∟ ∧
    ∠ w:z:c = ∟ ∧ distinctPointsOnLine p z ZP ∧ distinctPointsOnLine w z ZW →
    ZP = ZW := by
  rintro z c p w M ZP ZW ⟨hz, hc, hzc, hp, hw, a₁, a₂, hZP, hZW⟩
  obtain ⟨f, hf, a₃⟩ := Elements.Book1.proposition_11_end c z M ⟨hc, hz, hzc.symm⟩
  have hfc : f ≠ c := by euclid_finish
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  obtain ⟨par₁, -⟩ := perp_parallel c z f p M FC ZP
    ⟨hc, hz, hzc.symm, hf, hp, a₃, a₁, hFC, hZP⟩
  obtain ⟨par₂, -⟩ := perp_parallel c z f w M FC ZW
    ⟨hc, hz, hzc.symm, hf, hw, a₃, a₂, hFC, hZW⟩
  exact parallel_line_unique z FC ZP ZW (by euclid_finish)

/-- In a triangle `fcz` right-angled at `c`, a point `p` above `q` of `cz`, on the side
of `c` of `fz` or on it: the straight line from `f` through `p` meets `cz` at `y`. -/
theorem ray_to_base : ∀ (c z f p q : Point) (M FC FZ : Line),
    c.onLine M ∧ z.onLine M ∧ c ≠ z ∧ ¬ f.onLine M ∧ ∠ f:c:z = ∟ ∧
    (q = z ∨ between c q z) ∧ ∠ p:q:c = ∟ ∧ p.sameSide f M ∧
    distinctPointsOnLine f c FC ∧ distinctPointsOnLine f z FZ ∧
    (p.onLine FZ ∨ p.sameSide c FZ) →
    ∃ y : Point, (y = c ∨ y = z ∨ between c y z) ∧ between f p y := by
  rintro c z f p q M FC FZ ⟨hc, hz, hcz, hf, a₁, hq, a₂, hs, hFC, hFZ, hp⟩
  have hqM : q.onLine M := by rcases hq with rfl | hq <;> euclid_finish
  have hcq : c ≠ q := by rcases hq with rfl | hq <;> euclid_finish
  have hpM : ¬ p.onLine M := by euclid_finish
  have hpq : p ≠ q := by euclid_finish
  obtain ⟨PQ, hPQ⟩ := line_from_points p q hpq
  have hPQ : distinctPointsOnLine p q PQ := ⟨hPQ.1, hPQ.2, hpq⟩
  have a₃ : ∠ f:c:q = ∟ := right_angle_on_lines f c z f q FC M (by euclid_finish)
  obtain ⟨-, h₁⟩ := perp_parallel c q f p M FC PQ ⟨hc, hqM, hcq, hf, hpM, a₃, a₂, hFC, hPQ⟩
  have h₂ : p.sameSide z FC := by rcases hq with rfl | hq <;> euclid_finish
  have T : formTriangle f c z FC M FZ := by euclid_finish
  have hpf : p ≠ f := by
    rintro rfl
    rcases hq with rfl | hq <;> euclid_finish
  obtain ⟨y, hy, hpy⟩ := triangle_ray f c z p FC M FZ ⟨T, Or.inr h₂, Or.inr hs, hp, hpf⟩
  refine ⟨y, hy, ?_⟩
  rcases hpy with rfl | hpy
  · exfalso
    rcases hy with rfl | rfl | hy <;> euclid_finish
  · exact hpy

/-- The height of a point `p` above `q` of `M` is not greater than that of `f` above `c`
just when `p` is on the parallel `N` to `M` through `f`, or on the side of `M` of it
[Prop. 1.34]. -/
theorem height_side : ∀ (c q f p : Point) (M N : Line),
    c.onLine M ∧ q.onLine M ∧ c ≠ q ∧ ¬ f.onLine M ∧ ∠ f:c:q = ∟ ∧ ∠ p:q:c = ∟ ∧
    p.sameSide f M ∧ f.onLine N ∧ ¬ N.intersectsLine M →
    (|(p─q)| ≤ |(f─c)| ↔ p.onLine N ∨ p.sameSide c N) := by
  rintro c q f p M N ⟨hc, hq, hcq, hf, a₁, a₂, hs, hfN, hN⟩
  have hpM : ¬ p.onLine M := by euclid_finish
  have hfc : f ≠ c := by euclid_finish
  have hpq : p ≠ q := by euclid_finish
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  obtain ⟨PQ, hPQ⟩ := line_from_points p q hpq
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  have hPQ : distinctPointsOnLine p q PQ := ⟨hPQ.1, hPQ.2, hpq⟩
  obtain ⟨par, h₁⟩ := perp_parallel c q f p M FC PQ ⟨hc, hq, hcq, hf, hpM, a₁, a₂, hFC, hPQ⟩
  have hm := parallel_meets f PQ FC N ⟨par, hFC.1, hfN, by euclid_finish⟩
  obtain ⟨p₂, hp₂⟩ := intersection_lines PQ N hm
  have P : formParallelogram f p₂ c q N M FC PQ := by euclid_finish
  obtain ⟨-, e, -⟩ := Elements.Book1.proposition_34' f p₂ c q N M FC PQ P
  have hp₂s : p₂.sameSide f M := by euclid_finish
  have hcN : c.sameSide q N := by euclid_finish
  by_cases hpp : p = p₂
  · subst hpp
    exact ⟨fun _ => Or.inl hp₂.2, fun _ => by linarith⟩
  have hb : ¬ between p q p₂ := by euclid_finish
  rcases between_points p p₂ q PQ ⟨hpp, by euclid_finish, by euclid_finish, hPQ.1, hp₂.1,
    hPQ.2.1⟩ with h | h | h
  · -- `p₂` between `p` and `q`: higher, and beyond `N`
    have key : |(p─q)| > |(f─c)| := by euclid_finish
    constructor
    · intro h'
      linarith
    · rintro (h' | h') <;> euclid_finish
  · constructor
    · intro _
      exact Or.inr (by euclid_finish)
    · intro _
      have key : |(p─q)| < |(f─c)| := by euclid_finish
      linarith
  · exact absurd h hb

/-- In a rectangle `czz₂f`, a point `p` above `q` of `cz`, no higher than `f`, beyond the
diagonal `fz` from `c` or on it: the straight line from `f` through `p` meets `zz₂` at
`y`. -/
theorem ray_to_side : ∀ (c z f z₂ p q : Point) (M FZ : Line),
    c.onLine M ∧ z.onLine M ∧ c ≠ z ∧ ¬ f.onLine M ∧ ∠ f:c:z = ∟ ∧ ∠ z₂:z:c = ∟ ∧
    z₂.sameSide f M ∧ |(z₂─z)| = |(f─c)| ∧ (q = z ∨ between c q z) ∧ ∠ p:q:c = ∟ ∧
    p.sameSide f M ∧ |(p─q)| ≤ |(f─c)| ∧ distinctPointsOnLine f z FZ ∧
    (p.onLine FZ ∨ p.sameSide z₂ FZ) ∧ p ≠ f →
    ∃ y : Point, (y = z ∨ y = z₂ ∨ between z y z₂) ∧ (p = y ∨ between f p y) := by
  rintro c z f z₂ p q M FZ
    ⟨hc, hz, hcz, hf, a₁, a₂, hz₂, e, hq, a₃, hs, hle, hFZ, hp, hpf⟩
  have hqM : q.onLine M := by rcases hq with rfl | hq <;> euclid_finish
  have hcq : c ≠ q := by rcases hq with rfl | hq <;> euclid_finish
  have hpM : ¬ p.onLine M := by euclid_finish
  have hz₂M : ¬ z₂.onLine M := by euclid_finish
  have hfc : f ≠ c := by euclid_finish
  have hzz : z₂ ≠ z := by euclid_finish
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  have hfz₂ : f ≠ z₂ := by
    rintro rfl
    have := Elements.Book1.proposition_17 f c z FC M FZ (by euclid_finish)
    have := angle_symm f z c ⟨by euclid_finish, by euclid_finish⟩
    linarith
  obtain ⟨ZZ, hZZ⟩ := line_from_points z₂ z hzz
  obtain ⟨N, hN⟩ := line_from_points f z₂ hfz₂
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  have hZZ : distinctPointsOnLine z₂ z ZZ := ⟨hZZ.1, hZZ.2, hzz⟩
  -- the rectangle [Props. 1.28, 1.33]
  obtain ⟨par, s₁⟩ := perp_parallel c z f z₂ M FC ZZ
    ⟨hc, hz, hcz, hf, hz₂M, a₁, a₂, hFC, hZZ⟩
  have hNM : ¬ N.intersectsLine M :=
    (Elements.Book1.proposition_33 f c z₂ z FC ZZ N M (by euclid_finish)).2.1
  have a₄ : ∠ f:c:q = ∟ := right_angle_on_lines f c z f q FC M (by euclid_finish)
  have top := (height_side c q f p M N ⟨hc, hqM, hcq, hf, a₄, a₃, hs, hN.1, hNM⟩).mp hle
  have h₃ : p.onLine N ∨ p.sameSide z N := by
    rcases top with h | h
    · exact Or.inl h
    · exact Or.inr (by euclid_finish)
  have h₂ : p.onLine ZZ ∨ p.sameSide f ZZ := by
    rcases hq with rfl | hq
    · -- `p` and `z₂` both at right angles at `q`
      have hpq : p ≠ q := by euclid_finish
      obtain ⟨PQ, hPQ⟩ := line_from_points p q hpq
      have := perp_unique q c p z₂ M PQ ZZ
        ⟨hz, hc, hcz.symm, hpM, hz₂M, a₃, a₂, ⟨hPQ.1, hPQ.2, hpq⟩, hZZ⟩
      exact Or.inl (this ▸ hPQ.1)
    · have hpq : p ≠ q := by euclid_finish
      obtain ⟨PQ, hPQ⟩ := line_from_points p q hpq
      have a₅ : ∠ z₂:z:q = ∟ := right_angle_on_lines z₂ z c z₂ q ZZ M (by euclid_finish)
      have a₆ : ∠ p:q:z = ∟ := right_angle_on_lines p q c p z PQ M (by euclid_finish)
      obtain ⟨-, s₂⟩ := perp_parallel z q z₂ p M ZZ PQ
        ⟨hz, hqM, by euclid_finish, hz₂M, hpM, a₅, a₆, hZZ, ⟨hPQ.1, hPQ.2, hpq⟩⟩
      exact Or.inr (by euclid_finish)
  have T : formTriangle f z z₂ FZ ZZ N := by euclid_finish
  exact triangle_ray f z z₂ p FZ ZZ N ⟨T, hp, h₂, h₃, hpf⟩

/-- A point `p` between `f`, above `c`, and `y`, at `g` of `M` or above it no higher than
`f`: `p` is above a point `m` between `c` and `g`, no higher than `f`. -/
theorem star_foot : ∀ (c g f y p : Point) (M : Line),
    c.onLine M ∧ g.onLine M ∧ c ≠ g ∧ ¬ f.onLine M ∧ ∠ f:c:g = ∟ ∧
    (y = g ∨ (∠ y:g:c = ∟ ∧ y.sameSide f M ∧ |(y─g)| ≤ |(f─c)|)) ∧ between f p y →
    ∃ m : Point, between c m g ∧ ∠ p:m:c = ∟ ∧ p.sameSide f M ∧
      |(p─m)| ≤ |(f─c)| := by
  rintro c g f y p M ⟨hc, hg, hcg, hf, a₁, hy, hp⟩
  have hfc : f ≠ c := by euclid_finish
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  have hs : p.sameSide f M := by rcases hy with rfl | ⟨-, hy, -⟩ <;> euclid_finish
  have hpM : ¬ p.onLine M := by euclid_finish
  -- the parallel to `M` through `f`
  obtain ⟨N, fN, hN⟩ := Elements.Book1.proposition_31 f c g M ⟨⟨hc, hg, hcg⟩, hf⟩
  -- `y` is not on `fc`
  have hyFC : ¬ y.onLine FC := by
    rcases hy with rfl | ⟨a₂, hy, -⟩
    · euclid_finish
    · have hyg : y ≠ g := by euclid_finish
      obtain ⟨YG, hYG⟩ := line_from_points y g hyg
      obtain ⟨par, -⟩ := perp_parallel c g f y M FC YG
        ⟨hc, hg, hcg, hf, by euclid_finish, a₁, a₂, hFC, ⟨hYG.1, hYG.2, hyg⟩⟩
      euclid_finish
  have hpFC : ¬ p.onLine FC := by euclid_finish
  -- the perpendicular from `p` [Prop. 1.12]
  obtain ⟨m, mM, hm⟩ := Elements.Book1.proposition_12 c g p M ⟨⟨hc, hg, hcg⟩, hpM⟩
  have hpm : p ≠ m := by euclid_finish
  obtain ⟨PM, hPM⟩ := line_from_points p m hpm
  have hPM : distinctPointsOnLine p m PM := ⟨hPM.1, hPM.2, hpm⟩
  have hmc : m ≠ c := by
    rintro rfl
    rcases hm with ⟨h, -⟩ | ⟨-, a⟩
    · exact h rfl
    · have a' := angle_symm g m p ⟨hcg.symm, hpm.symm⟩
      have := perp_unique m g p f M PM FC
        ⟨hc, hg, hcg, hpM, hf, by linarith, a₁, hPM, hFC⟩
      exact hpFC (this ▸ hPM.1)
  have a₃ : ∠ p:m:c = ∟ := by
    rcases hm with ⟨-, a⟩ | ⟨h, a⟩
    · have := angle_symm c m p ⟨hmc.symm, hpm.symm⟩
      linarith
    · have := right_angle_on_lines g m p c p M PM (by euclid_finish)
      have := angle_symm c m p ⟨hmc.symm, hpm.symm⟩
      linarith
  have a₄ : ∠ f:c:m = ∟ := right_angle_on_lines f c g f m FC M (by euclid_finish)
  obtain ⟨par, s₁⟩ := perp_parallel c m f p M FC PM
    ⟨hc, mM, hmc.symm, hf, hpM, a₄, a₃, hFC, hPM⟩
  -- `c` and `g` are on opposite sides of `pm`
  have hcPM : c.sameSide f PM := by euclid_finish
  have hfy : f.opposingSides y PM := by euclid_finish
  have hgy : g = y ∨ g.sameSide y PM := by
    rcases hy with rfl | ⟨a₂, hy, -⟩
    · exact Or.inl rfl
    · have hyg : y ≠ g := by euclid_finish
      obtain ⟨YG, hYG⟩ := line_from_points y g hyg
      have hgm : g ≠ m := by
        rintro rfl
        have := perp_unique g c y p M YG PM
          ⟨hg, hc, hcg.symm, by euclid_finish, hpM, a₂, a₃, ⟨hYG.1, hYG.2, hyg⟩, hPM⟩
        have : y.onLine PM := this ▸ hYG.1
        euclid_finish
      have a₅ : ∠ p:m:g = ∟ := right_angle_on_lines p m c p g PM M (by euclid_finish)
      have a₆ : ∠ y:g:m = ∟ := right_angle_on_lines y g c y m YG M (by euclid_finish)
      obtain ⟨par', -⟩ := perp_parallel m g p y M PM YG
        ⟨mM, hg, hgm.symm, hpM, by euclid_finish, a₅, a₆, hPM, ⟨hYG.1, hYG.2, hyg⟩⟩
      exact Or.inr (by euclid_finish)
  have hcg' : c.opposingSides g PM := by
    rcases hgy with rfl | h <;> euclid_finish
  have hb := between_of_opposite c m g PM M ⟨hPM.2.1, hc, mM, hg, hcg'⟩
  refine ⟨m, hb, a₃, hs, ?_⟩
  -- no higher than `f`: on the side of `M` of the parallel through `f`
  have hy' : y.onLine N ∨ y.sameSide c N := by
    rcases hy with rfl | ⟨a₂, hy, hle⟩
    · exact Or.inr (by euclid_finish)
    · exact (height_side c g f y M N ⟨hc, hg, hcg, hf, a₁, a₂, hy, fN, hN⟩).mp hle
  have hp' := between_side f y p c N ⟨Or.inl fN, hy', hp⟩
  exact (height_side c m f p M N ⟨hc, mM, hmc.symm, hf, a₄, a₃, hs, fN, hN⟩).mpr hp'

end Elements.Book12
