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
  obtain ⟨-, h₁⟩ := perp_parallel c q f p M FC PQ
    ⟨hc, hqM, hcq, hf, hpM, a₃, a₂, hFC, hPQ⟩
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
  obtain ⟨par, h₁⟩ := perp_parallel c q f p M FC PQ
    ⟨hc, hq, hcq, hf, hpM, a₁, a₂, hFC, hPQ⟩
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

/-- A point between two of a straight line is no further from a point `o` of the line,
not between them, than one of them. -/
theorem on_ray_le : ∀ (o x y p : Point) (L : Line),
    o.onLine L ∧ x.onLine L ∧ y.onLine L ∧ between x p y ∧ ¬ between x o y →
    |(o─p)| ≤ |(o─x)| ∨ |(o─p)| ≤ |(o─y)| := by
  rintro o x y p L ⟨ho, hx, hy, hp, ho'⟩
  by_cases h₁ : o = x
  · subst h₁; exact Or.inr (by euclid_finish)
  by_cases h₂ : o = y
  · subst h₂; exact Or.inl (by euclid_finish)
  rcases between_points o x y L ⟨h₁, by euclid_finish, fun h => h₂ h.symm, ho, hx, hy⟩
    with h | h | h
  · exact Or.inr (by euclid_finish)
  · exact absurd h ho'
  · exact Or.inl (by euclid_finish)

set_option maxHeartbeats 1600000 in
/-- The upright solid of the height `h` on a convex figure has, with a point `x` at the
height `h` above the figure and any point `y` of it, the straight line joining them. -/
theorem column_star {π : Space.Plane} {s x x₀ : Space.Point} {h : ℝ} {R : Set Point}
    (hR : Convex R) {x₀' : Point} (ox : π.over x₀' x₀) (hx₀ : x₀' ∈ R)
    (Rx : RightToPlane x x₀ π) (hx : Space.dist x x₀ = h) (sx : x.sameSide s π)
    {y p : Space.Point} (hy : y ∈ columnOver π s h R) (hp : Space.between x p y) :
    p ∈ columnOver π s h R := by
  obtain ⟨g, ⟨g', hg', og⟩, hyg⟩ := hy
  have x₀π := Rx.1
  have hxx : x ≠ x₀ := fun e => Rx.2.1 (e ▸ x₀π)
  have gπ := Space.over_on_plane π g' g og
  by_cases hgx : g = x₀
  · subst hgx
    obtain ⟨X, xX, x₀X⟩ := Space.line_from_points x g hxx
    have key : ∀ q : Space.Point, q.onLine X → q.sameSide x π → Space.dist q g ≤ h →
        q ∈ columnOver π s h R := fun q qX qs qh =>
      ⟨g, ⟨g', hg', og⟩, Or.inr ⟨RightToPlane.of_on_line x g q X π ⟨Rx, xX, x₀X, qX,
        fun e => (Space.same_side_not_on q x π qs).1 (e ▸ gπ)⟩,
        Space.same_side_trans q x s π ⟨qs, sx⟩, qh⟩⟩
    rcases hyg with rfl | ⟨Ry, sy, hy⟩
    · -- `p` between `x` and its foot
      have h₁ := Space.ray_same_side y p x π
        ⟨(Space.between_symm x p y hp).1, x₀π, Rx.2.1⟩
      have h₂ := dist_between x p y hp
      have := Space.dist_nonneg x p
      exact key p (Space.between_on_line_1 x p y X ⟨hp, xX, x₀X⟩) h₁ (by linarith)
    · -- `y` above the same point: in a straight line with `x` [Prop. 11.13]
      have sxy : x.sameSide y π :=
        Space.same_side_trans x s y π ⟨sx, Space.same_side_symm y s π sy⟩
      have yX := Elements.Book11.proposition_13 g x y X π ⟨Rx, Ry, sxy, x₀X, xX⟩
      have pX := Space.between_on_line_1 x p y X ⟨hp, xX, yX⟩
      have ps := Space.same_side_symm x p π (Space.between_same_side x p y π ⟨hp, sxy⟩)
      refine key p pX ps ?_
      -- on the straight line, as System E's
      obtain ⟨ψ, hX, -⟩ := Space.plane_from_line X x
      have on := fun (q : Space.Point) (hq : q.onLine X) =>
        Space.on_plane_of_in_plane q X ψ ⟨hq, hX⟩
      obtain ⟨g₁, og₁⟩ := Space.pull_point g ψ (on g x₀X)
      obtain ⟨x₁, ox₁⟩ := Space.pull_point x ψ (on x xX)
      obtain ⟨y₁, oy₁⟩ := Space.pull_point y ψ (on y yX)
      obtain ⟨p₁, op₁⟩ := Space.pull_point p ψ (on p pX)
      obtain ⟨X₁, oX₁⟩ := Space.pull_line X ψ hX
      have hb : ¬ Space.between x g y := fun hb =>
        Space.between_opposite x g y π ⟨hb, x₀π, Rx.2.1⟩ sxy
      have := on_ray_le g₁ x₁ y₁ p₁ X₁ ⟨Space.over_on_line' ψ g₁ X₁ g X ⟨og₁, oX₁, x₀X⟩,
        Space.over_on_line' ψ x₁ X₁ x X ⟨ox₁, oX₁, xX⟩,
        Space.over_on_line' ψ y₁ X₁ y X ⟨oy₁, oX₁, yX⟩,
        Space.over_between' ψ x₁ p₁ y₁ x p y ⟨ox₁, op₁, oy₁, hp⟩,
        fun hb' => hb (Space.over_between ψ x₁ g₁ y₁ x g y ⟨ox₁, og₁, oy₁, hb'⟩)⟩
      rw [← Space.over_dist ψ g₁ p₁ g p ⟨og₁, op₁⟩,
        ← Space.over_dist ψ g₁ x₁ g x ⟨og₁, ox₁⟩,
        ← Space.over_dist ψ g₁ y₁ g y ⟨og₁, oy₁⟩] at this
      have e₁ := Space.dist_symm g p
      have e₂ := Space.dist_symm g x
      have e₃ := Space.dist_symm g y
      rcases this with h' | h' <;> linarith
  · -- the upright plane on the straight line joining the feet
    obtain ⟨M, x₀M, gM⟩ := Space.line_from_points x₀ g (Ne.symm hgx)
    have hM := Space.line_in_plane x₀ g M π ⟨Ne.symm hgx, x₀M, gM, x₀π, gπ⟩
    obtain ⟨M', oM⟩ := Space.pull_line M π hM
    obtain ⟨χ, hχ, hne, V⟩ := upright_plane oM
    have xχ := (V x x₀ Rx).mpr x₀M
    have x₀χ := Space.on_plane_of_in_plane x₀ M χ ⟨x₀M, hχ⟩
    have gχ := Space.on_plane_of_in_plane g M χ ⟨gM, hχ⟩
    have yχ : y.onPlane χ := by
      rcases hyg with rfl | ⟨Ry, -⟩
      · exact gχ
      · exact (V y g Ry).mpr gM
    have pχ := Space.between_on_plane x p y χ ⟨hp, xχ, yχ⟩
    obtain ⟨c₁, oc⟩ := Space.pull_point x₀ χ x₀χ
    obtain ⟨g₁, og₁⟩ := Space.pull_point g χ gχ
    obtain ⟨f₁, of₁⟩ := Space.pull_point x χ xχ
    obtain ⟨y₁, oy₁⟩ := Space.pull_point y χ yχ
    obtain ⟨p₁, op₁⟩ := Space.pull_point p χ pχ
    obtain ⟨M₁, oM₁⟩ := Space.pull_line M χ hχ
    have cM₁ := Space.over_on_line' χ c₁ M₁ x₀ M ⟨oc, oM₁, x₀M⟩
    have gM₁ := Space.over_on_line' χ g₁ M₁ g M ⟨og₁, oM₁, gM⟩
    have hcg : c₁ ≠ g₁ := fun e => hgx (Space.over_unique χ g₁ g x₀ ⟨og₁, e ▸ oc⟩)
    have hf₁ : ¬ f₁.onLine M₁ := fun e => Rx.2.1 (Space.on_plane_of_in_plane x M π
      ⟨Space.over_on_line χ f₁ M₁ x M ⟨of₁, oM₁, e⟩, hM⟩)
    have a₁ : ∠ f₁:c₁:g₁ = ∟ := by
      rw [← Space.over_angle χ f₁ c₁ g₁ x x₀ g ⟨of₁, oc, og₁⟩]
      exact Rx.2.2 g gπ hgx
    have hy₁ : y₁ = g₁ ∨
        (∠ y₁:g₁:c₁ = ∟ ∧ y₁.sameSide f₁ M₁ ∧ |(y₁─g₁)| ≤ |(f₁─c₁)|) := by
      rcases hyg with rfl | ⟨Ry, sy, hy⟩
      · exact Or.inl (Space.over_inj χ y₁ g₁ y ⟨oy₁, og₁⟩)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [← Space.over_angle χ y₁ g₁ c₁ y g x₀ ⟨oy₁, og₁, oc⟩]
          exact Ry.2.2 x₀ x₀π (Ne.symm hgx)
        · exact pull_same_side y x M y₁ f₁ M₁ χ π ⟨oy₁, of₁, oM₁, hM,
            Space.same_side_trans y s x π ⟨sy, Space.same_side_symm x s π sx⟩⟩
        · rw [← Space.over_dist χ y₁ g₁ y g ⟨oy₁, og₁⟩,
            ← Space.over_dist χ f₁ c₁ x x₀ ⟨of₁, oc⟩, hx]
          exact hy
    obtain ⟨m₁, hm, a₂, hs, hle⟩ := star_foot c₁ g₁ f₁ y₁ p₁ M₁ ⟨cM₁, gM₁, hcg, hf₁, a₁,
      hy₁, Space.over_between' χ f₁ p₁ y₁ x p y ⟨of₁, op₁, oy₁, hp⟩⟩
    have mM₁ : m₁.onLine M₁ := by euclid_finish
    obtain ⟨m, om⟩ := Space.push_point m₁ χ
    have mM := Space.over_on_line χ m₁ M₁ m M ⟨om, oM₁, mM₁⟩
    have mπ := Space.on_plane_of_in_plane m M π ⟨mM, hM⟩
    have mχ := Space.over_on_plane χ m₁ m om
    obtain ⟨m', om'⟩ := Space.pull_point m π mπ
    have hb := Space.over_between' π x₀' m' g' x₀ m g
      ⟨ox, om', og, Space.over_between χ c₁ m₁ g₁ x₀ m g ⟨oc, om, og₁, hm⟩⟩
    have hmx : m ≠ x₀ := (Space.between_symm x₀ m g
      (Space.over_between χ c₁ m₁ g₁ x₀ m g ⟨oc, om, og₁, hm⟩)).2.1.symm
    have ps : p.sameSide x π := push_same_side oM₁ hM (Ne.symm hne) op₁ of₁ hs
    have Rp : RightToPlane p m π :=
      (Elements.Book11.proposition_18 x x₀ π χ ⟨Rx, xχ, x₀χ⟩).2 p m x₀ pχ mχ mπ x₀χ x₀π
        hmx (Space.same_side_not_on p x π ps).1 (by
          rw [Space.over_angle χ p₁ m₁ c₁ p m x₀ ⟨op₁, om, oc⟩]; exact a₂)
    refine ⟨m, ⟨m', hR x₀' g' m' hx₀ hg' hb, om'⟩, Or.inr ⟨Rp,
      Space.same_side_trans p x s π ⟨ps, sx⟩, ?_⟩⟩
    rw [Space.over_dist χ p₁ m₁ p m ⟨op₁, om⟩, ← hx,
      Space.over_dist χ f₁ c₁ x x₀ ⟨of₁, oc⟩]
    exact hle

/-- As `ray_to_side`, the rectangle being drawn: the straight line from `f` through `p`
meets the perpendicular at `z` at `y`, no higher than `f`. -/
theorem ray_to_wall : ∀ (c z f p q : Point) (M FZ : Line),
    c.onLine M ∧ z.onLine M ∧ c ≠ z ∧ ¬ f.onLine M ∧ ∠ f:c:z = ∟ ∧
    (q = z ∨ between c q z) ∧ ∠ p:q:c = ∟ ∧ p.sameSide f M ∧ |(p─q)| ≤ |(f─c)| ∧
    distinctPointsOnLine f z FZ ∧ ¬ p.sameSide c FZ ∧ p ≠ f →
    ∃ y : Point, (y = z ∨ (∠ y:z:c = ∟ ∧ y.sameSide f M ∧ |(y─z)| ≤ |(f─c)|)) ∧
      (p = y ∨ between f p y) := by
  rintro c z f p q M FZ ⟨hc, hz, hcz, hf, a₁, hq, a₃, hs, hle, hFZ, hp, hpf⟩
  have hfc : f ≠ c := by euclid_finish
  -- `zz₂` at right angles to `M`, equal to `fc` [Props. 1.11, 1.3]
  obtain ⟨w, hw⟩ := extend_point M c z (by euclid_finish)
  obtain ⟨u, hu, a₄⟩ := Elements.Book1.proposition_11' c w z f M (by euclid_finish)
  have huz : u ≠ z := by euclid_finish
  obtain ⟨ZZ, hZZ⟩ := line_from_points z u huz.symm
  obtain ⟨z₂, z₂Z, hz₂z, hb, e⟩ := lay_on_ray z u f c ZZ ⟨⟨hZZ.1, hZZ.2, huz.symm⟩, hfc⟩
  have hz₂ : z₂.sameSide f M := by euclid_finish
  have a₅ : ∠ u:z:c = ∟ := by
    have := angle_symm c z u ⟨hcz, huz.symm⟩
    linarith
  have a₂ : ∠ z₂:z:c = ∟ := right_angle_on_lines u z c z₂ c ZZ M (by euclid_finish)
  have e' : |(z₂─z)| = |(f─c)| := by euclid_finish
  have hz₂M : ¬ z₂.onLine M := by euclid_finish
  -- `c`, `z₂` are on opposite sides of the diagonal `fz`
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  have hZZ' : distinctPointsOnLine z₂ z ZZ := ⟨z₂Z, hZZ.1, hz₂z⟩
  obtain ⟨par, s₁⟩ := perp_parallel c z f z₂ M FC ZZ
    ⟨hc, hz, hcz, hf, hz₂M, a₁, a₂, hFC, hZZ'⟩
  have hfz₂ : f ≠ z₂ := by euclid_finish
  obtain ⟨N, hN⟩ := line_from_points f z₂ hfz₂
  have hNM : ¬ N.intersectsLine M :=
    (Elements.Book1.proposition_33 f c z₂ z FC ZZ N M (by euclid_finish)).2.1
  obtain ⟨o, ho₁, ho₂⟩ := pgram_cross c z f z₂ M N FC ZZ (by euclid_finish)
  have opp : c.opposingSides z₂ FZ := by euclid_finish
  have hp' : p.onLine FZ ∨ p.sameSide z₂ FZ := by
    by_cases h : p.onLine FZ
    · exact Or.inl h
    · exact Or.inr (by euclid_finish)
  obtain ⟨y, hy, hpy⟩ := ray_to_side c z f z₂ p q M FZ
    ⟨hc, hz, hcz, hf, a₁, a₂, hz₂, e', hq, a₃, hs, hle, hFZ, hp', hpf⟩
  refine ⟨y, ?_, hpy⟩
  rcases hy with rfl | rfl | hy
  · exact Or.inl rfl
  · exact Or.inr ⟨a₂, hz₂, by linarith⟩
  · exact Or.inr ⟨right_angle_on_lines z₂ z c y c ZZ M (by euclid_finish),
      by euclid_finish, by euclid_finish⟩

/-- A point `y` at `z` of the side `ab` of a rectangle `abed`, or above it no higher than
`d`, is in the rectangle. -/
theorem wall_mem : ∀ (a b d e z y : Point) (AB BE ED DA : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b e BE ∧
    distinctPointsOnLine e d ED ∧ distinctPointsOnLine d a DA ∧ ¬ d.onLine AB ∧
    ∠ d:a:b = ∟ ∧ ∠ e:b:a = ∟ ∧ d.sameSide e AB ∧ |(d─a)| = |(e─b)| ∧
    (z = a ∨ z = b ∨ between a z b) ∧
    (y = z ∨ ((z ≠ a → ∠ y:z:a = ∟) ∧ (z ≠ b → ∠ y:z:b = ∟) ∧ y.sameSide d AB ∧
      |(y─z)| ≤ |(d─a)|)) →
    y ∈ quadrangle a b e d AB BE ED DA := by
  rintro a b d e z y AB BE ED DA ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁, hz, hy⟩
  have he : ¬ e.onLine AB := by euclid_finish
  have hzAB : z.onLine AB := by rcases hz with rfl | rfl | hz <;> euclid_finish
  -- the rectangle [Props. 1.28, 1.33]
  obtain ⟨par, s₁⟩ := perp_parallel a b d e AB DA BE
    ⟨hAB.1, hAB.2.1, hAB.2.2, hd, he, a₁, a₂, hDA, ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩⟩
  have hNM : ¬ ED.intersectsLine AB := by
    have := (Elements.Book1.proposition_33 d a e b DA BE ED AB (by euclid_finish)).2.1
    euclid_finish
  rcases hy with rfl | ⟨b₁, b₂, hs, hle⟩
  · -- on the side `ab`
    refine ⟨⟨⟨Or.inl hzAB, ?_⟩, Or.inr (by euclid_finish)⟩, ?_⟩
    · rcases hz with rfl | rfl | hz
      · exact Or.inr (by euclid_finish)
      · exact Or.inl hBE.1
      · exact Or.inr (by euclid_finish)
    · rcases hz with rfl | rfl | hz
      · exact Or.inl hDA.2.1
      · exact Or.inr (by euclid_finish)
      · exact Or.inr (by euclid_finish)
  · have hyAB : ¬ y.onLine AB := by euclid_finish
    have hyz : y ≠ z := by euclid_finish
    obtain ⟨YZ, hYZ⟩ := line_from_points y z hyz
    have hYZ : distinctPointsOnLine y z YZ := ⟨hYZ.1, hYZ.2, hyz⟩
    refine ⟨⟨⟨Or.inr (by euclid_finish), ?_⟩, ?_⟩, ?_⟩
    · -- of `be`
      by_cases hzb : z = b
      · subst hzb
        have := perp_unique z a y e AB YZ BE ⟨hzAB, hAB.1, hAB.2.2.symm, hyAB, he,
          b₁ hAB.2.2.symm, a₂, hYZ, ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩⟩
        exact Or.inl (this ▸ hYZ.1)
      · have a₃ : ∠ e:b:z = ∟ := right_angle_on_lines e b a e z BE AB (by euclid_finish)
        obtain ⟨-, s₂⟩ := perp_parallel b z e y AB BE YZ
          ⟨hAB.2.1, hzAB, fun h => hzb h.symm, he, hyAB, a₃, b₂ hzb,
            ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩, hYZ⟩
        exact Or.inr (by rcases hz with rfl | rfl | hz <;> euclid_finish)
    · -- of the opposite side `ed`
      by_cases hza : z = a
      · subst hza
        have a₃ : ∠ e:b:z = ∟ := a₂
        have := (height_side b z e y AB ED ⟨hAB.2.1, hzAB, hAB.2.2.symm, he, a₃,
          b₂ hAB.2.2, by euclid_finish, hED.1, hNM⟩).mp (by linarith)
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by euclid_finish)
      · have a₃ : ∠ d:a:z = ∟ := right_angle_on_lines d a b d z DA AB (by euclid_finish)
        exact (height_side a z d y AB ED ⟨hAB.1, hzAB, fun h => hza h.symm, hd, a₃,
          b₁ hza, hs, hED.2.1, hNM⟩).mp hle
    · -- of `da`
      by_cases hza : z = a
      · subst hza
        have := perp_unique z b y d AB YZ DA ⟨hzAB, hAB.2.1, hAB.2.2, hyAB, hd,
          b₂ hAB.2.2, a₁, hYZ, hDA⟩
        exact Or.inl (this ▸ hYZ.1)
      · have a₃ : ∠ d:a:z = ∟ := right_angle_on_lines d a b d z DA AB (by euclid_finish)
        obtain ⟨-, s₂⟩ := perp_parallel a z d y AB DA YZ
          ⟨hAB.1, hzAB, fun h => hza h.symm, hd, hyAB, a₃, b₁ hza, hDA, hYZ⟩
        exact Or.inr (by rcases hz with rfl | rfl | hz <;> euclid_finish)

/-! The upright prism on a triangle -/

/-- A point of a straight line from `c`, on the side of `f`, no further than `f`, is `f`
or between `f` and `c`. -/
theorem on_ray_between : ∀ (c f p : Point) (L : Line),
    c.onLine L ∧ f.onLine L ∧ p.onLine L ∧ c ≠ f ∧ p ≠ c ∧ ¬ between p c f ∧
    |(p─c)| ≤ |(f─c)| → p = f ∨ between f p c := by
  rintro c f p L ⟨hc, hf, hp, hcf, hpc, hb, hle⟩
  by_cases hpf : p = f
  · exact Or.inl hpf
  rcases between_points p c f L ⟨hpc, hcf, fun h => hpf h.symm, hp, hc, hf⟩ with h | h | h
  · exact absurd h hb
  · euclid_finish
  · exact Or.inr (by euclid_finish)

/-- A point above `x₀` on the side of `x`, no higher than `x`, is `x` or between `x` and
`x₀` [Prop. 11.13]. -/
theorem above_le {π : Space.Plane} {x x₀ p : Space.Point} (Rx : RightToPlane x x₀ π)
    (Rp : RightToPlane p x₀ π) (hs : p.sameSide x π)
    (hle : Space.dist p x₀ ≤ Space.dist x x₀) : p = x ∨ Space.between x p x₀ := by
  have hxx : x ≠ x₀ := fun e => Rx.2.1 (e ▸ Rx.1)
  have hpx : p ≠ x₀ := fun e => Rp.2.1 (e ▸ Rp.1)
  obtain ⟨X, xX, x₀X⟩ := Space.line_from_points x x₀ hxx
  have pX := Elements.Book11.proposition_13 x₀ x p X π
    ⟨Rx, Rp, Space.same_side_symm p x π hs, x₀X, xX⟩
  obtain ⟨ψ, hX, -⟩ := Space.plane_from_line X x
  have on := fun (q : Space.Point) (hq : q.onLine X) =>
    Space.on_plane_of_in_plane q X ψ ⟨hq, hX⟩
  obtain ⟨c₁, oc⟩ := Space.pull_point x₀ ψ (on x₀ x₀X)
  obtain ⟨f₁, of₁⟩ := Space.pull_point x ψ (on x xX)
  obtain ⟨p₁, op₁⟩ := Space.pull_point p ψ (on p pX)
  obtain ⟨X₁, oX₁⟩ := Space.pull_line X ψ hX
  have hb : ¬ between p₁ c₁ f₁ := fun hb =>
    Space.between_opposite p x₀ x π ⟨Space.over_between ψ p₁ c₁ f₁ p x₀ x
      ⟨op₁, oc, of₁, hb⟩, Rx.1, Rp.2.1⟩ hs
  have := on_ray_between c₁ f₁ p₁ X₁ ⟨Space.over_on_line' ψ c₁ X₁ x₀ X ⟨oc, oX₁, x₀X⟩,
    Space.over_on_line' ψ f₁ X₁ x X ⟨of₁, oX₁, xX⟩,
    Space.over_on_line' ψ p₁ X₁ p X ⟨op₁, oX₁, pX⟩,
    fun e => hxx (Space.over_unique ψ f₁ x x₀ ⟨of₁, e ▸ oc⟩),
    fun e => hpx (Space.over_unique ψ p₁ p x₀ ⟨op₁, e ▸ oc⟩), hb, by
      rw [← Space.over_dist ψ p₁ c₁ p x₀ ⟨op₁, oc⟩,
        ← Space.over_dist ψ f₁ c₁ x x₀ ⟨of₁, oc⟩]
      exact hle⟩
  rcases this with e | h
  · exact Or.inl (Space.over_unique ψ p₁ p x ⟨op₁, e ▸ of₁⟩)
  · exact Or.inr (Space.over_between ψ f₁ p₁ c₁ x p x₀ ⟨of₁, op₁, oc, h⟩)

/-- An upright prism: the triangle `a'b'c'` of System E's plane placed at `abc` on `π`,
and `d`, `e`, `f` above `a`, `b`, `c` at the height `h`, on the side of `s`. -/
structure Upright (π : Space.Plane) (s : Space.Point) (h : ℝ) (a' b' c' : Point)
    (AB BC CA : Line) (a b c d e f : Space.Point) : Prop where
  T : formTriangle a' b' c' AB BC CA
  oa : π.over a' a
  ob : π.over b' b
  oc : π.over c' c
  Rd : RightToPlane d a π
  Re : RightToPlane e b π
  Rf : RightToPlane f c π
  hd : Space.dist d a = h
  he : Space.dist e b = h
  hf : Space.dist f c = h
  sd : d.sameSide s π
  se : e.sameSide s π
  sf : f.sameSide s π

section
variable {π : Space.Plane} {s : Space.Point} {h : ℝ} {a' b' c' : Point} {AB BC CA : Line}
  {a b c d e f : Space.Point}

set_option maxHeartbeats 1600000 in
/-- The upright plane through `fc` and a point `p` of the prism above `q`, as System E's
plane: `z` is where `cq` meets `ab`. -/
theorem Upright.picture (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    {p q : Space.Point} {q' : Point} (hq' : q' ∈ triangle a' b' c' AB BC CA)
    (oq : π.over q' q) (hqc : q ≠ c) (R : RightToPlane p q π) (sp : p.sameSide s π)
    (hpq : Space.dist p q ≤ h) :
    ∃ (z : Space.Point) (z' : Point) (χ : Space.Plane) (M : Space.Line)
      (c₁ z₁ f₁ p₁ q₁ : Point) (M₁ : Line),
      π.over z' z ∧ (z' = a' ∨ z' = b' ∨ between a' z' b') ∧ z ≠ c ∧ c.onLine M ∧
      z.onLine M ∧ M.inPlane π ∧ M.inPlane χ ∧ PlaneRightToPlane χ π ∧ f.onPlane χ ∧
      χ.over c₁ c ∧ χ.over z₁ z ∧ χ.over f₁ f ∧ χ.over p₁ p ∧ χ.over q₁ q ∧
      χ.overLine M₁ M ∧ c₁.onLine M₁ ∧ z₁.onLine M₁ ∧ c₁ ≠ z₁ ∧ ¬ f₁.onLine M₁ ∧
      ∠ f₁:c₁:z₁ = ∟ ∧ (q₁ = z₁ ∨ between c₁ q₁ z₁) ∧ ∠ p₁:q₁:c₁ = ∟ ∧
      p₁.sameSide f₁ M₁ ∧ |(p₁─q₁)| ≤ |(f₁─c₁)| := by
  have T := U.T
  have cπ := U.Rf.1
  have hq'c : q' ≠ c' := fun e => hqc (Space.over_unique π c' q c ⟨e ▸ oq, U.oc⟩)
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hq'
  obtain ⟨z', hz', hqz⟩ := triangle_ray c' a' b' q' CA AB BC
    ⟨by euclid_finish, h₃, h₁, h₂, hq'c⟩
  obtain ⟨z, oz⟩ := Space.push_point z' π
  have hz'c : z' ≠ c' := by rcases hz' with rfl | rfl | hz' <;> euclid_finish
  have hzc : z ≠ c := fun e => hz'c (Space.over_inj π z' c' c ⟨e ▸ oz, U.oc⟩)
  have zπ := Space.over_on_plane π z' z oz
  obtain ⟨M, cM, zM⟩ := Space.line_from_points c z (Ne.symm hzc)
  have hM := Space.line_in_plane c z M π ⟨Ne.symm hzc, cM, zM, cπ, zπ⟩
  obtain ⟨M', oM⟩ := Space.pull_line M π hM
  obtain ⟨χ, hχ, hne, V⟩ := upright_plane oM
  have fχ := (V f c U.Rf).mpr cM
  have cχ := Space.on_plane_of_in_plane c M χ ⟨cM, hχ⟩
  have zχ := Space.on_plane_of_in_plane z M χ ⟨zM, hχ⟩
  have hcqz : q = z ∨ Space.between c q z := by
    rcases hqz with e | hb
    · exact Or.inl (Space.over_unique π z' q z ⟨e ▸ oq, oz⟩)
    · exact Or.inr (Space.over_between π c' q' z' c q z ⟨U.oc, oq, oz, hb⟩)
  have qM : q.onLine M := by
    rcases hcqz with rfl | hb
    · exact zM
    · exact Space.between_on_line_1 c q z M ⟨hb, cM, zM⟩
  have qχ := Space.on_plane_of_in_plane q M χ ⟨qM, hχ⟩
  have pχ := (V p q R).mpr qM
  obtain ⟨c₁, oc₁⟩ := Space.pull_point c χ cχ
  obtain ⟨z₁, oz₁⟩ := Space.pull_point z χ zχ
  obtain ⟨f₁, of₁⟩ := Space.pull_point f χ fχ
  obtain ⟨p₁, op₁⟩ := Space.pull_point p χ pχ
  obtain ⟨q₁, oq₁⟩ := Space.pull_point q χ qχ
  obtain ⟨M₁, oM₁⟩ := Space.pull_line M χ hχ
  refine ⟨z, z', χ, M, c₁, z₁, f₁, p₁, q₁, M₁, oz, hz', hzc, cM, zM, hM, hχ,
    Elements.Book11.proposition_18 f c π χ ⟨U.Rf, fχ, cχ⟩, fχ, oc₁, oz₁, of₁, op₁, oq₁,
    oM₁, Space.over_on_line' χ c₁ M₁ c M ⟨oc₁, oM₁, cM⟩,
    Space.over_on_line' χ z₁ M₁ z M ⟨oz₁, oM₁, zM⟩,
    fun e => hzc (Space.over_unique χ z₁ z c ⟨oz₁, e ▸ oc₁⟩),
    fun e => U.Rf.2.1 (Space.on_plane_of_in_plane f M π
      ⟨Space.over_on_line χ f₁ M₁ f M ⟨of₁, oM₁, e⟩, hM⟩), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Space.over_angle χ f₁ c₁ z₁ f c z ⟨of₁, oc₁, oz₁⟩]
    exact U.Rf.2.2 z zπ hzc
  · rcases hcqz with e | hb
    · exact Or.inl (Space.over_inj χ q₁ z₁ z ⟨e ▸ oq₁, oz₁⟩)
    · exact Or.inr (Space.over_between' χ c₁ q₁ z₁ c q z ⟨oc₁, oq₁, oz₁, hb⟩)
  · rw [← Space.over_angle χ p₁ q₁ c₁ p q c ⟨op₁, oq₁, oc₁⟩]
    exact R.2.2 c cπ (Ne.symm hqc)
  · exact pull_same_side p f M p₁ f₁ M₁ χ π ⟨op₁, of₁, oM₁, hM,
      Space.same_side_trans p s f π ⟨sp, Space.same_side_symm f s π U.sf⟩⟩
  · rw [← Space.over_dist χ p₁ q₁ p q ⟨op₁, oq₁⟩,
      ← Space.over_dist χ f₁ c₁ f c ⟨of₁, oc₁⟩,
      U.hf]
    exact hpq

/-- The plane `ψ` through `a`, `b`, `f` does not have `c`. -/
theorem Upright.c_off (U : Upright π s h a' b' c' AB BC CA a b c d e f) {ψ : Space.Plane}
    (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) (fψ : f.onPlane ψ) : ¬ c.onPlane ψ := by
  have T := U.T
  obtain ⟨L, oL⟩ := Space.push_line AB π
  have aL := Space.over_on_line π a' AB a L ⟨U.oa, oL, by euclid_finish⟩
  have bL := Space.over_on_line π b' AB b L ⟨U.ob, oL, by euclid_finish⟩
  have cL : ¬ c.onLine L := fun hc =>
    absurd (Space.over_on_line' π c' AB c L ⟨U.oc, oL, hc⟩) (by euclid_finish)
  have hab : a ≠ b := fun e =>
    absurd (Space.over_inj π a' b' b ⟨e ▸ U.oa, U.ob⟩) (by euclid_finish)
  exact fun cψ => U.Rf.2.1 (Space.plane_unique a b c L ψ π ⟨hab, aL, bL, cL, aψ, bψ, cψ,
    Space.over_on_plane π a' a U.oa, Space.over_on_plane π b' b U.ob, U.Rf.1⟩ ▸ fψ)

/-- A point of the side `ab` is in the plane through `a`, `b`. -/
theorem Upright.side_on (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    {ψ : Space.Plane} (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) {z : Space.Point} {z' : Point}
    (oz : π.over z' z) (hz' : z' = a' ∨ z' = b' ∨ between a' z' b') : z.onPlane ψ := by
  rcases hz' with e | e | hb
  · rw [Space.over_unique π z' z a ⟨oz, e ▸ U.oa⟩]; exact aψ
  · rw [Space.over_unique π z' z b ⟨oz, e ▸ U.ob⟩]; exact bψ
  · exact Space.between_on_plane a z b ψ
      ⟨Space.over_between π a' z' b' a z b ⟨U.oa, oz, U.ob, hb⟩, aψ, bψ⟩

set_option maxHeartbeats 1600000 in
/-- The prism on the side of `c` of the plane `ψ` through `a`, `b`, `f` is in the
pyramid `abcf`: the straight line from `f` through a point of it meets the base. -/
theorem Upright.base (U : Upright π s h a' b' c' AB BC CA a b c d e f) {ψ : Space.Plane}
    (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) (fψ : f.onPlane ψ) {p : Space.Point}
    (hp : p ∈ columnOver π s h (triangle a' b' c' AB BC CA)) (hH : p ∈ halfSpace ψ c) :
    p ∈ coneOver f π (triangle a' b' c' AB BC CA) := by
  have T := U.T
  obtain ⟨aT, bT, cT⟩ := mem_triangle a' b' c' AB BC CA T
  obtain ⟨q, ⟨q', hq', oq⟩, hpq⟩ := hp
  rcases hpq with rfl | ⟨R, sp, hle⟩
  · exact Or.inr ⟨p, ⟨q', hq', oq⟩, Or.inl rfl⟩
  have spf : p.sameSide f π :=
    Space.same_side_trans p s f π ⟨sp, Space.same_side_symm f s π U.sf⟩
  by_cases hqc : q = c
  · subst hqc
    rcases above_le U.Rf R spf (by rw [U.hf]; exact hle) with rfl | hb
    · exact Or.inl rfl
    · exact Or.inr ⟨q, ⟨c', cT, U.oc⟩, Or.inr hb⟩
  obtain ⟨z, z', χ, M, c₁, z₁, f₁, p₁, q₁, M₁, oz, hz', hzc, cM, zM, hM, hχ, -, fχ, oc₁,
    oz₁, of₁, op₁, oq₁, oM₁, cM₁, zM₁, hcz, hf₁, a₁, hq₁, a₂, hs, -⟩ :=
    U.picture hq' oq hqc R sp hle
  have cχ := Space.on_plane_of_in_plane c M χ ⟨cM, hχ⟩
  have zχ := Space.on_plane_of_in_plane z M χ ⟨zM, hχ⟩
  have zπ := Space.over_on_plane π z' z oz
  -- the section of `ψ`: the straight line `fz`
  have zψ := U.side_on aψ bψ oz hz'
  have hfz : f ≠ z := fun e => U.Rf.2.1 (e ▸ zπ)
  obtain ⟨FZ, fFZ, zFZ⟩ := Space.line_from_points f z hfz
  have hFZχ := Space.line_in_plane f z FZ χ ⟨hfz, fFZ, zFZ, fχ, zχ⟩
  have hFZψ := Space.line_in_plane f z FZ ψ ⟨hfz, fFZ, zFZ, fψ, zψ⟩
  obtain ⟨FZ₁, oFZ⟩ := Space.pull_line FZ χ hFZχ
  have hneψ : χ ≠ ψ := fun e => U.c_off aψ bψ fψ (e ▸ cχ)
  have side := (halfSpace_iff oFZ hFZψ hneψ op₁ oc₁).mp hH
  have hfc₁ : f₁ ≠ c₁ := fun e => hf₁ (e ▸ cM₁)
  have hfz₁ : f₁ ≠ z₁ := fun e => hf₁ (e ▸ zM₁)
  obtain ⟨FC₁, hFC₁⟩ := line_from_points f₁ c₁ hfc₁
  obtain ⟨y₁, hy₁, hb⟩ := ray_to_base c₁ z₁ f₁ p₁ q₁ M₁ FC₁ FZ₁ ⟨cM₁, zM₁, hcz, hf₁, a₁,
    hq₁, a₂, hs, ⟨hFC₁.1, hFC₁.2, hfc₁⟩,
      ⟨Space.over_on_line' χ f₁ FZ₁ f FZ ⟨of₁, oFZ, fFZ⟩,
      Space.over_on_line' χ z₁ FZ₁ z FZ ⟨oz₁, oFZ, zFZ⟩, hfz₁⟩, side⟩
  obtain ⟨y, oy⟩ := Space.push_point y₁ χ
  have hby := Space.over_between χ f₁ p₁ y₁ f p y ⟨of₁, op₁, oy, hb⟩
  -- `y` is in the triangle
  have zT : z' ∈ triangle a' b' c' AB BC CA := by
    rcases hz' with e | e | hb'
    · rw [e]; exact aT
    · rw [e]; exact bT
    · exact convex_triangle a' b' c' AB BC CA a' b' z' aT bT hb'
  have hyT : ∃ y', y' ∈ triangle a' b' c' AB BC CA ∧ π.over y' y := by
    rcases hy₁ with e | e | hb'
    · have : y = c := Space.over_unique χ y₁ y c ⟨oy, e ▸ oc₁⟩
      exact ⟨c', cT, by rw [this]; exact U.oc⟩
    · have : y = z := Space.over_unique χ y₁ y z ⟨oy, e ▸ oz₁⟩
      exact ⟨z', zT, by rw [this]; exact oz⟩
    · have hb'' := Space.over_between χ c₁ y₁ z₁ c y z ⟨oc₁, oy, oz₁, hb'⟩
      have yM := Space.between_on_line_1 c y z M ⟨hb'', cM, zM⟩
      obtain ⟨y', oy'⟩ := Space.pull_point y π (Space.on_plane_of_in_plane y M π ⟨yM, hM⟩)
      exact ⟨y', convex_triangle a' b' c' AB BC CA c' z' y' cT zT
        (Space.over_between' π c' y' z' c y z ⟨U.oc, oy', oz, hb''⟩), oy'⟩
  obtain ⟨y', hy'T, oy'⟩ := hyT
  exact Or.inr ⟨y, ⟨y', hy'T, oy'⟩, Or.inr hby⟩

/-- The upright plane `σ` on the side `ab` of the base, as System E's plane: the
rectangle `abed` is `a₂b₂e₂d₂`. -/
structure Wall (π σ : Space.Plane) (L : Space.Line) (a b d e : Space.Point)
    (a₂ b₂ d₂ e₂ : Point) (AB₂ BE₂ ED₂ DA₂ : Line) : Prop where
  hLπ : L.inPlane π
  hL : L.inPlane σ
  aL : a.onLine L
  bL : b.onLine L
  hne : π ≠ σ
  V : ∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine L)
  oa : σ.over a₂ a
  ob : σ.over b₂ b
  od : σ.over d₂ d
  oe : σ.over e₂ e
  oAB : σ.overLine AB₂ L
  hAB : distinctPointsOnLine a₂ b₂ AB₂
  hBE : distinctPointsOnLine b₂ e₂ BE₂
  hED : distinctPointsOnLine e₂ d₂ ED₂
  hDA : distinctPointsOnLine d₂ a₂ DA₂

theorem Upright.ne_ab (U : Upright π s h a' b' c' AB BC CA a b c d e f) : a ≠ b := by
  have T := U.T
  exact fun e => absurd (Space.over_inj π a' b' b ⟨e ▸ U.oa, U.ob⟩) (by euclid_finish)

/-- The upright plane on `ab` and its rectangle. -/
theorem Upright.exists_wall (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    ∃ (σ : Space.Plane) (L : Space.Line) (a₂ b₂ d₂ e₂ : Point) (AB₂ BE₂ ED₂ DA₂ : Line),
      π.overLine AB L ∧ Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ := by
  have T := U.T
  have hab := U.ne_ab
  obtain ⟨L, oL⟩ := Space.push_line AB π
  obtain ⟨σ, hσ, hne, V⟩ := upright_plane oL
  have aL := Space.over_on_line π a' AB a L ⟨U.oa, oL, by euclid_finish⟩
  have bL := Space.over_on_line π b' AB b L ⟨U.ob, oL, by euclid_finish⟩
  have hLπ := Space.over_line_in_plane π AB L oL
  have aσ := Space.on_plane_of_in_plane a L σ ⟨aL, hσ⟩
  have bσ := Space.on_plane_of_in_plane b L σ ⟨bL, hσ⟩
  have dσ := (V d a U.Rd).mpr aL
  have eσ := (V e b U.Re).mpr bL
  obtain ⟨a₂, oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b₂, ob⟩ := Space.pull_point b σ bσ
  obtain ⟨d₂, od⟩ := Space.pull_point d σ dσ
  obtain ⟨e₂, oe⟩ := Space.pull_point e σ eσ
  obtain ⟨AB₂, oAB⟩ := Space.pull_line L σ hσ
  have hda : d ≠ a := fun h => U.Rd.2.1 (h ▸ U.Rd.1)
  have heb : e ≠ b := fun h => U.Re.2.1 (h ▸ U.Re.1)
  have hed : e ≠ d := by
    obtain ⟨D, dD, aD⟩ := Space.line_from_points d a hda
    obtain ⟨E, eE, bE⟩ := Space.line_from_points e b heb
    obtain ⟨-, -, -, hpar⟩ := Elements.Book11.proposition_6 d a e b D E π
      ⟨U.Rd, U.Re, hab, dD, aD, eE, bE⟩
    exact fun h => hpar d dD (h ▸ eE)
  have n₁ : a₂ ≠ b₂ := fun h => hab (Space.over_unique σ a₂ a b ⟨oa, h ▸ ob⟩)
  have n₂ : b₂ ≠ e₂ := fun h => heb (Space.over_unique σ e₂ e b ⟨oe, h ▸ ob⟩)
  have n₃ : e₂ ≠ d₂ := fun h => hed (Space.over_unique σ e₂ e d ⟨oe, h ▸ od⟩)
  have n₄ : d₂ ≠ a₂ := fun h => hda (Space.over_unique σ d₂ d a ⟨od, h ▸ oa⟩)
  obtain ⟨BE₂, hBE⟩ := line_from_points b₂ e₂ n₂
  obtain ⟨ED₂, hED⟩ := line_from_points e₂ d₂ n₃
  obtain ⟨DA₂, hDA⟩ := line_from_points d₂ a₂ n₄
  exact ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, hLπ, hσ, aL, bL, hne, V, oa, ob,
    od,
    oe, oAB, ⟨Space.over_on_line' σ a₂ AB₂ a L ⟨oa, oAB, aL⟩,
      Space.over_on_line' σ b₂ AB₂ b L ⟨ob, oAB, bL⟩, n₁⟩, ⟨hBE.1, hBE.2, n₂⟩,
    ⟨hED.1, hED.2, n₃⟩, ⟨hDA.1, hDA.2, n₄⟩⟩

variable {σ : Space.Plane} {L : Space.Line} {a₂ b₂ d₂ e₂ : Point} {AB₂ BE₂ ED₂ DA₂ : Line}

set_option maxHeartbeats 1600000 in
/-- A point at `z` of the side `ab`, or above it in the prism, is in the rectangle
`abed` (`wall_mem`). -/
theorem Upright.wall_mem (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    (W : Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂) {z y : Space.Point} {z' : Point}
    (oz : π.over z' z) (hz' : z' = a' ∨ z' = b' ∨ between a' z' b')
    (hy : y = z ∨ (RightToPlane y z π ∧ y.sameSide s π ∧ Space.dist y z ≤ h)) :
    y ∈ placed σ (quadrangle a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂) := by
  have hab := U.ne_ab
  have aπ := U.Rd.1
  have bπ := U.Re.1
  have hz : z = a ∨ z = b ∨ Space.between a z b := by
    rcases hz' with e | e | hb
    · exact Or.inl (Space.over_unique π z' z a ⟨oz, e ▸ U.oa⟩)
    · exact Or.inr (Or.inl (Space.over_unique π z' z b ⟨oz, e ▸ U.ob⟩))
    · exact Or.inr (Or.inr (Space.over_between π a' z' b' a z b ⟨U.oa, oz, U.ob, hb⟩))
  have zL : z.onLine L := by
    rcases hz with e | e | hb
    · rw [e]; exact W.aL
    · rw [e]; exact W.bL
    · exact Space.between_on_line_1 a z b L ⟨hb, W.aL, W.bL⟩
  have zσ := Space.on_plane_of_in_plane z L σ ⟨zL, W.hL⟩
  have yσ : y.onPlane σ := by
    rcases hy with e | ⟨Ry, -⟩
    · rw [e]; exact zσ
    · exact (W.V y z Ry).mpr zL
  obtain ⟨z₂, oz₂⟩ := Space.pull_point z σ zσ
  obtain ⟨y₂, oy₂⟩ := Space.pull_point y σ yσ
  refine ⟨y₂, Elements.Book12.wall_mem a₂ b₂ d₂ e₂ z₂ y₂ AB₂ BE₂ ED₂ DA₂
    ⟨W.hAB, W.hBE, W.hED, W.hDA,
    fun hd => U.Rd.2.1 (Space.on_plane_of_in_plane d L π
      ⟨Space.over_on_line σ d₂ AB₂ d L ⟨W.od, W.oAB, hd⟩, W.hLπ⟩),
      ?_, ?_, ?_, ?_, ?_, ?_⟩,
    oy₂⟩
  · rw [← Space.over_angle σ d₂ a₂ b₂ d a b ⟨W.od, W.oa, W.ob⟩]
    exact U.Rd.2.2 b bπ (Ne.symm hab)
  · rw [← Space.over_angle σ e₂ b₂ a₂ e b a ⟨W.oe, W.ob, W.oa⟩]
    exact U.Re.2.2 a aπ hab
  · exact pull_same_side d e L d₂ e₂ AB₂ σ π ⟨W.od, W.oe, W.oAB, W.hLπ,
      Space.same_side_trans d s e π ⟨U.sd, Space.same_side_symm e s π U.se⟩⟩
  · rw [← Space.over_dist σ d₂ a₂ d a ⟨W.od, W.oa⟩,
      ← Space.over_dist σ e₂ b₂ e b ⟨W.oe, W.ob⟩,
      U.hd, U.he]
  · rcases hz with e | e | hb
    · exact Or.inl (Space.over_inj σ z₂ a₂ a ⟨e ▸ oz₂, W.oa⟩)
    · exact Or.inr (Or.inl (Space.over_inj σ z₂ b₂ b ⟨e ▸ oz₂, W.ob⟩))
    · exact Or.inr (Or.inr (Space.over_between' σ a₂ z₂ b₂ a z b ⟨W.oa, oz₂, W.ob, hb⟩))
  · rcases hy with e | ⟨Ry, sy, hy⟩
    · exact Or.inl (Space.over_inj σ y₂ z₂ z ⟨e ▸ oy₂, oz₂⟩)
    · refine Or.inr ⟨fun hne => ?_, fun hne => ?_, ?_, ?_⟩
      · rw [← Space.over_angle σ y₂ z₂ a₂ y z a ⟨oy₂, oz₂, W.oa⟩]
        exact Ry.2.2 a aπ fun e => hne (Space.over_inj σ z₂ a₂ z ⟨oz₂, e ▸ W.oa⟩)
      · rw [← Space.over_angle σ y₂ z₂ b₂ y z b ⟨oy₂, oz₂, W.ob⟩]
        exact Ry.2.2 b bπ fun e => hne (Space.over_inj σ z₂ b₂ z ⟨oz₂, e ▸ W.ob⟩)
      · exact pull_same_side y d L y₂ d₂ AB₂ σ π ⟨oy₂, W.od, W.oAB, W.hLπ,
          Space.same_side_trans y s d π ⟨sy, Space.same_side_symm d s π U.sd⟩⟩
      · rw [← Space.over_dist σ y₂ z₂ y z ⟨oy₂, oz₂⟩,
          ← Space.over_dist σ d₂ a₂ d a ⟨W.od, W.oa⟩,
          U.hd]
        exact hy

/-- A point of a rectangle `abed` is at a point `z` of the side `ab`, or above it no
higher than `d`: the converse of `wall_mem`. -/
theorem wall_foot : ∀ (a b d e y : Point) (AB BE ED DA : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b e BE ∧
    distinctPointsOnLine e d ED ∧ distinctPointsOnLine d a DA ∧ ¬ d.onLine AB ∧
    ∠ d:a:b = ∟ ∧ ∠ e:b:a = ∟ ∧ d.sameSide e AB ∧ |(d─a)| = |(e─b)| ∧
    y ∈ quadrangle a b e d AB BE ED DA →
    ∃ z : Point, (z = a ∨ z = b ∨ between a z b) ∧
      (y = z ∨ ((z ≠ a → ∠ y:z:a = ∟) ∧ (z ≠ b → ∠ y:z:b = ∟) ∧ y.sameSide d AB ∧
        |(y─z)| ≤ |(d─a)|)) := by
  rintro a b d e y AB BE ED DA
    ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have he : ¬ e.onLine AB := by euclid_finish
  have hEB : distinctPointsOnLine e b BE := ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩
  obtain ⟨par, s₁⟩ := perp_parallel a b d e AB DA BE
    ⟨hAB.1, hAB.2.1, hAB.2.2, hd, he, a₁, a₂, hDA, hEB⟩
  have hNM : ¬ ED.intersectsLine AB := by
    have := (Elements.Book1.proposition_33 d a e b DA BE ED AB (by euclid_finish)).2.1
    euclid_finish
  -- a point of `ab` on the side of `b` of `da` and of `a` of `be` is between them
  have mid : ∀ w : Point, w.onLine AB → w ≠ a → w ≠ b → w.sameSide b DA →
      w.sameSide a BE → between a w b := by
    intro w hw hwa hwb k₁ k₂
    have n₁ : ¬ between w a b := by euclid_finish
    have n₂ : ¬ between a b w := by euclid_finish
    rcases between_points w a b AB ⟨hwa, hAB.2.2, fun h => hwb h.symm, hw, hAB.1, hAB.2.1⟩
      with h | h | h
    · exact absurd h n₁
    · euclid_finish
    · euclid_finish
  have dBE : d.sameSide a BE := by euclid_finish
  by_cases hy : y.onLine AB
  · refine ⟨y, ?_, Or.inl rfl⟩
    by_cases hya : y = a
    · exact Or.inl hya
    by_cases hyb : y = b
    · exact Or.inr (Or.inl hyb)
    have k₁ : y.sameSide b DA := by rcases h₄ with h | h <;> euclid_finish
    have k₂ : y.sameSide a BE := by rcases h₂ with h | h <;> euclid_finish
    exact Or.inr (Or.inr (mid y hy hya hyb k₁ k₂))
  have hs : y.sameSide d AB := by rcases h₁ with h | h <;> euclid_finish
  obtain ⟨z, zAB, hz⟩ := Elements.Book1.proposition_12 a b y AB ⟨hAB, hy⟩
  have hyz : y ≠ z := by euclid_finish
  obtain ⟨YZ, hYZ⟩ := line_from_points y z hyz
  have hYZ : distinctPointsOnLine y z YZ := ⟨hYZ.1, hYZ.2, hyz⟩
  have ang : ∀ w : Point, w.onLine AB → w ≠ z → ∠ y:z:w = ∟ := by
    intro w hw hwz
    have : ∠ w:z:y = ∟ := by
      rcases hz with ⟨h, ha'⟩ | ⟨h, ha'⟩
      · exact right_angle_on_lines a z y w y AB YZ (by euclid_finish)
      · exact right_angle_on_lines b z y w y AB YZ (by euclid_finish)
    have := angle_symm w z y ⟨hwz, hyz.symm⟩
    linarith
  have sa : z ≠ a → z.sameSide b DA := by
    intro hza
    have a₃ : ∠ d:a:z = ∟ := right_angle_on_lines d a b d z DA AB (by euclid_finish)
    obtain ⟨-, s₂⟩ := perp_parallel a z d y AB DA YZ
      ⟨hAB.1, zAB, fun h => hza h.symm, hd, hy, a₃, ang a hAB.1 (fun h => hza h.symm),
        hDA, hYZ⟩
    rcases h₄ with h | h <;> euclid_finish
  have sb : z ≠ b → z.sameSide a BE := by
    intro hzb
    have a₃ : ∠ e:b:z = ∟ := right_angle_on_lines e b a e z BE AB (by euclid_finish)
    obtain ⟨-, s₂⟩ := perp_parallel b z e y AB BE YZ
      ⟨hAB.2.1, zAB, fun h => hzb h.symm, he, hy, a₃, ang b hAB.2.1 (fun h => hzb h.symm),
        hEB, hYZ⟩
    rcases h₂ with h | h <;> euclid_finish
  refine ⟨z, ?_, Or.inr ⟨fun h => ang a hAB.1 (fun h' => h h'.symm),
    fun h => ang b hAB.2.1 (fun h' => h h'.symm), hs, ?_⟩⟩
  · by_cases hza : z = a
    · exact Or.inl hza
    by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    exact Or.inr (Or.inr (mid z zAB hza hzb (sa hza) (sb hzb)))
  · by_cases hza : z = a
    · subst hza
      have hzb : z ≠ b := hAB.2.2
      have h₃' : y.onLine ED ∨ y.sameSide b ED := by
        rcases h₃ with h | h
        · exact Or.inl h
        · exact Or.inr (by euclid_finish)
      have := (height_side b z e y AB ED ⟨hAB.2.1, zAB, hzb.symm, he, a₂,
        ang b hAB.2.1 hzb.symm, by euclid_finish, hED.1, hNM⟩).mpr h₃'
      linarith
    · have a₃ : ∠ d:a:z = ∟ := right_angle_on_lines d a b d z DA AB (by euclid_finish)
      exact (height_side a z d y AB ED ⟨hAB.1, zAB, fun h => hza h.symm, hd, a₃,
        ang a hAB.1 (fun h => hza h.symm), hs, hED.2.1, hNM⟩).mpr h₃

/-- A quadrilateral is bounded. -/
theorem bounded_quadrangle : ∀ (a b c d : Point) (AB BC CD DA : Line),
    quadrilateral a b c d AB BC CD DA → Bounded (quadrangle a b c d AB BC CD DA) := by
  intro a b c d AB BC CD DA Q
  obtain ⟨x, hx⟩ := extend_point_longer AB a b (a─c) (by euclid_finish)
  obtain ⟨y, hy⟩ := extend_point_longer AB a x (a─d) (by euclid_finish)
  obtain ⟨α, hα⟩ := circle_from_points a y (by euclid_finish)
  have h₁ : a.insideCircle α := by euclid_finish
  have h₂ : b.insideCircle α := by
    euclid_apply (between_if a b x)
    euclid_apply (between_if a x y)
    euclid_apply (point_in_circle_if a y b α)
    euclid_finish
  have h₃ : c.insideCircle α := by
    euclid_apply (between_if a b x)
    euclid_apply (between_if a x y)
    euclid_apply (point_in_circle_if a y c α)
    euclid_finish
  have h₄ : d.insideCircle α := by
    euclid_apply (between_if a x y)
    euclid_apply (point_in_circle_if a y d α)
    euclid_finish
  exact ⟨α, a, hα.1, quadrangle_subset a b c d AB BC CD DA (disc α) Q (convex_disc α)
    (Or.inl h₁) (Or.inl h₂) (Or.inl h₃) (Or.inl h₄)⟩

/-- A rectangle is a quadrilateral, with its diagonals crossing. -/
theorem rectangle_quad : ∀ (a b d e : Point) (AB BE ED DA : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b e BE ∧
    distinctPointsOnLine e d ED ∧ distinctPointsOnLine d a DA ∧ ¬ d.onLine AB ∧
    ∠ d:a:b = ∟ ∧ ∠ e:b:a = ∟ ∧ d.sameSide e AB ∧ |(d─a)| = |(e─b)| →
    quadrilateral a b e d AB BE ED DA ∧ ∃ o : Point, between a o e ∧ between b o d := by
  rintro a b d e AB BE ED DA ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁⟩
  have he : ¬ e.onLine AB := by euclid_finish
  have hEB : distinctPointsOnLine e b BE := ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩
  obtain ⟨par, s₁⟩ := perp_parallel a b d e AB DA BE
    ⟨hAB.1, hAB.2.1, hAB.2.2, hd, he, a₁, a₂, hDA, hEB⟩
  have hNM : ¬ ED.intersectsLine AB := by
    have := (Elements.Book1.proposition_33 d a e b DA BE ED AB (by euclid_finish)).2.1
    euclid_finish
  exact ⟨by euclid_finish, pgram_cross a b d e AB ED DA BE (by euclid_finish)⟩

/-- A point of a triangle on its side `ab` is between `a` and `b`, or one of them. -/
theorem triangle_on_side : ∀ (a b c q : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA ∧ q ∈ triangle a b c AB BC CA ∧ q.onLine AB →
    q = a ∨ q = b ∨ between a q b := by
  rintro a b c q AB BC CA ⟨T, ⟨⟨-, h₂⟩, h₃⟩, hq⟩
  by_cases ha : q = a
  · exact Or.inl ha
  by_cases hb : q = b
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr (between_of_sides a b c q AB BC CA ⟨T, hq, ?_, ?_⟩))
  · rcases h₂ with h | h
    · euclid_finish
    · exact h
  · rcases h₃ with h | h
    · euclid_finish
    · exact h

set_option maxHeartbeats 1600000 in
/-- The prism beyond the plane `ψ` through `a`, `b`, `f` from `c` is in the pyramid from
`f` on the rectangle `abed`: the straight line from `f` through a point of it meets the
rectangle. -/
theorem Upright.wall (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    (oL : π.overLine AB L) (W : Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂)
    {ψ : Space.Plane} (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) (fψ : f.onPlane ψ)
    {x : Space.Point} (opp : ¬ c.sameSide x ψ) {p : Space.Point}
    (hp : p ∈ columnOver π s h (triangle a' b' c' AB BC CA)) (hH : p ∈ halfSpace ψ x) :
    p ∈ coneOver f σ (quadrangle a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂) := by
  have T := U.T
  by_cases hpf : p = f
  · exact Or.inl hpf
  have cψ := U.c_off aψ bψ fψ
  have cπ := U.Rf.1
  have hnc : ¬ p.sameSide c ψ := by
    intro hc
    rcases hH with hH | hH
    · exact (Space.same_side_not_on p c ψ hc).1 hH
    · exact opp (Space.same_side_trans c p x ψ ⟨Space.same_side_symm p c ψ hc, hH⟩)
  have hneψ : π ≠ ψ := fun e => U.Rf.2.1 (e ▸ fψ)
  have hLψ := Space.line_in_plane a b L ψ ⟨U.ne_ab, W.aL, W.bL, aψ, bψ⟩
  obtain ⟨q, ⟨q', hq', oq⟩, hpq⟩ := hp
  rcases hpq with rfl | ⟨R, sp, hle⟩
  · -- on the base: on `ab`
    have hqAB : q'.onLine AB := by
      by_contra hq
      have : q'.sameSide c' AB := by
        rcases hq'.1.1 with h | h
        · exact absurd h hq
        · exact h
      exact hnc (push_same_side oL hLψ hneψ oq U.oc this)
    have := triangle_on_side a' b' c' q' AB BC CA ⟨T, hq', hqAB⟩
    exact Or.inr ⟨p, U.wall_mem W oq this (Or.inl rfl), Or.inl rfl⟩
  have spf : p.sameSide f π :=
    Space.same_side_trans p s f π ⟨sp, Space.same_side_symm f s π U.sf⟩
  by_cases hqc : q = c
  · subst hqc
    rcases above_le U.Rf R spf (by rw [U.hf]; exact hle) with e | hb
    · exact absurd e hpf
    · exact absurd (Space.ray_same_side f p q ψ ⟨hb, fψ, cψ⟩) hnc
  obtain ⟨z, z', χ, M, c₁, z₁, f₁, p₁, q₁, M₁, oz, hz', hzc, cM, zM, hM, hχ, PR, fχ, oc₁,
    oz₁, of₁, op₁, oq₁, oM₁, cM₁, zM₁, hcz, hf₁, a₁, hq₁, a₂, hs, hle₁⟩ :=
    U.picture hq' oq hqc R sp hle
  have cχ := Space.on_plane_of_in_plane c M χ ⟨cM, hχ⟩
  have zχ := Space.on_plane_of_in_plane z M χ ⟨zM, hχ⟩
  have zπ := Space.over_on_plane π z' z oz
  have zψ := U.side_on aψ bψ oz hz'
  have hfz : f ≠ z := fun e => U.Rf.2.1 (e ▸ zπ)
  obtain ⟨FZ, fFZ, zFZ⟩ := Space.line_from_points f z hfz
  have hFZχ := Space.line_in_plane f z FZ χ ⟨hfz, fFZ, zFZ, fχ, zχ⟩
  have hFZψ := Space.line_in_plane f z FZ ψ ⟨hfz, fFZ, zFZ, fψ, zψ⟩
  obtain ⟨FZ₁, oFZ⟩ := Space.pull_line FZ χ hFZχ
  have hχψ : χ ≠ ψ := fun e => cψ (e ▸ cχ)
  have hfz₁ : f₁ ≠ z₁ := fun e => hf₁ (e ▸ zM₁)
  obtain ⟨y₁, hy₁, hpy⟩ := ray_to_wall c₁ z₁ f₁ p₁ q₁ M₁ FZ₁ ⟨cM₁, zM₁, hcz, hf₁, a₁, hq₁,
    a₂, hs, hle₁, ⟨Space.over_on_line' χ f₁ FZ₁ f FZ ⟨of₁, oFZ, fFZ⟩,
      Space.over_on_line' χ z₁ FZ₁ z FZ ⟨oz₁, oFZ, zFZ⟩, hfz₁⟩,
    fun h => hnc (push_same_side oFZ hFZψ hχψ op₁ oc₁ h),
    fun e => hpf (Space.over_unique χ p₁ p f ⟨op₁, e ▸ of₁⟩)⟩
  obtain ⟨y, oy⟩ := Space.push_point y₁ χ
  have yχ := Space.over_on_plane χ y₁ y oy
  have hy : y = z ∨ (RightToPlane y z π ∧ y.sameSide s π ∧ Space.dist y z ≤ h) := by
    rcases hy₁ with e | ⟨b₁, b₂, b₃⟩
    · exact Or.inl (Space.over_unique χ y₁ y z ⟨oy, e ▸ oz₁⟩)
    · have ys : y.sameSide f π := push_same_side oM₁ hM PR.1 oy of₁ b₂
      refine Or.inr ⟨PR.2 y z c yχ zχ zπ cχ cπ hzc (Space.same_side_not_on y f π ys).1 ?_,
        Space.same_side_trans y f s π ⟨ys, U.sf⟩, ?_⟩
      · rw [Space.over_angle χ y₁ z₁ c₁ y z c ⟨oy, oz₁, oc₁⟩]; exact b₁
      · rw [Space.over_dist χ y₁ z₁ y z ⟨oy, oz₁⟩, ← U.hf,
          Space.over_dist χ f₁ c₁ f c ⟨of₁, oc₁⟩]
        exact b₃
  have hyW := U.wall_mem W oz hz' hy
  rcases hpy with e | hb
  · exact Or.inr ⟨y, hyW, Or.inl (Space.over_unique χ p₁ p y ⟨op₁, e ▸ oy⟩)⟩
  · exact Or.inr ⟨y, hyW, Or.inr (Space.over_between χ f₁ p₁ y₁ f p y ⟨of₁, op₁, oy, hb⟩)⟩

theorem Upright.ne_ca (U : Upright π s h a' b' c' AB BC CA a b c d e f) : c ≠ a := by
  have T := U.T
  exact fun e => absurd (Space.over_inj π c' a' a ⟨e ▸ U.oc, U.oa⟩) (by euclid_finish)

set_option maxHeartbeats 1600000 in
/-- `c` and `d` are on opposite sides of the plane `ψ` through `a`, `b`, `f`: the
diagonals `cd`, `af` of the rectangle `cadf` cut one another. -/
theorem Upright.opp (U : Upright π s h a' b' c' AB BC CA a b c d e f) {ψ : Space.Plane}
    (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) (fψ : f.onPlane ψ) :
    ¬ c.sameSide d ψ ∧ ¬ d.onPlane ψ := by
  have T := U.T
  have cψ := U.c_off aψ bψ fψ
  have hca := U.ne_ca
  have aπ := U.Rd.1
  have cπ := U.Rf.1
  obtain ⟨K, oK⟩ := Space.push_line CA π
  obtain ⟨τ, hτ, hne, V⟩ := upright_plane oK
  have cK := Space.over_on_line π c' CA c K ⟨U.oc, oK, by euclid_finish⟩
  have aK := Space.over_on_line π a' CA a K ⟨U.oa, oK, by euclid_finish⟩
  have hKπ := Space.over_line_in_plane π CA K oK
  have cτ := Space.on_plane_of_in_plane c K τ ⟨cK, hτ⟩
  have aτ := Space.on_plane_of_in_plane a K τ ⟨aK, hτ⟩
  have fτ := (V f c U.Rf).mpr cK
  have dτ := (V d a U.Rd).mpr aK
  obtain ⟨c₃, oc⟩ := Space.pull_point c τ cτ
  obtain ⟨a₃, oa⟩ := Space.pull_point a τ aτ
  obtain ⟨f₃, of₃⟩ := Space.pull_point f τ fτ
  obtain ⟨d₃, od⟩ := Space.pull_point d τ dτ
  obtain ⟨K₃, oK₃⟩ := Space.pull_line K τ hτ
  have hda : d ≠ a := fun h => U.Rd.2.1 (h ▸ aπ)
  have hfc : f ≠ c := fun h => U.Rf.2.1 (h ▸ cπ)
  have hdf : d ≠ f := by
    obtain ⟨D, dD, aD⟩ := Space.line_from_points d a hda
    obtain ⟨F, fF, cF⟩ := Space.line_from_points f c hfc
    obtain ⟨-, -, -, hpar⟩ := Elements.Book11.proposition_6 d a f c D F π
      ⟨U.Rd, U.Rf, Ne.symm hca, dD, aD, fF, cF⟩
    exact fun h => hpar d dD (h ▸ fF)
  have n₁ : c₃ ≠ a₃ := fun h => hca (Space.over_unique τ c₃ c a ⟨oc, h ▸ oa⟩)
  have n₂ : a₃ ≠ d₃ := fun h => hda (Space.over_unique τ d₃ d a ⟨od, h ▸ oa⟩)
  have n₃ : d₃ ≠ f₃ := fun h => hdf (Space.over_unique τ d₃ d f ⟨od, h ▸ of₃⟩)
  have n₄ : f₃ ≠ c₃ := fun h => hfc (Space.over_unique τ f₃ f c ⟨of₃, h ▸ oc⟩)
  obtain ⟨AD₃, hAD⟩ := line_from_points a₃ d₃ n₂
  obtain ⟨DF₃, hDF⟩ := line_from_points d₃ f₃ n₃
  obtain ⟨FC₃, hFC⟩ := line_from_points f₃ c₃ n₄
  obtain ⟨-, o₃, h₁, h₂⟩ := rectangle_quad c₃ a₃ f₃ d₃ K₃ AD₃ DF₃ FC₃
    ⟨⟨Space.over_on_line' τ c₃ K₃ c K ⟨oc, oK₃, cK⟩,
      Space.over_on_line' τ a₃ K₃ a K ⟨oa, oK₃, aK⟩, n₁⟩, ⟨hAD.1, hAD.2, n₂⟩,
      ⟨hDF.1, hDF.2, n₃⟩, ⟨hFC.1, hFC.2, n₄⟩,
      fun hf => U.Rf.2.1 (Space.on_plane_of_in_plane f K π
        ⟨Space.over_on_line τ f₃ K₃ f K ⟨of₃, oK₃, hf⟩, hKπ⟩), by
        rw [← Space.over_angle τ f₃ c₃ a₃ f c a ⟨of₃, oc, oa⟩]
        exact U.Rf.2.2 a aπ (Ne.symm hca), by
        rw [← Space.over_angle τ d₃ a₃ c₃ d a c ⟨od, oa, oc⟩]
        exact U.Rd.2.2 c cπ hca,
      pull_same_side f d K f₃ d₃ K₃ τ π ⟨of₃, od, oK₃, hKπ,
        Space.same_side_trans f s d π ⟨U.sf, Space.same_side_symm d s π U.sd⟩⟩, by
        rw [← Space.over_dist τ f₃ c₃ f c ⟨of₃, oc⟩,
          ← Space.over_dist τ d₃ a₃ d a ⟨od, oa⟩,
          U.hf, U.hd]⟩
  obtain ⟨o, oo⟩ := Space.push_point o₃ τ
  have hcod := Space.over_between τ c₃ o₃ d₃ c o d ⟨oc, oo, od, h₁⟩
  have haof := Space.over_between τ a₃ o₃ f₃ a o f ⟨oa, oo, of₃, h₂⟩
  have oψ := Space.between_on_plane a o f ψ ⟨haof, aψ, fψ⟩
  refine ⟨Space.between_opposite c o d ψ ⟨hcod, oψ, cψ⟩, fun dψ => cψ ?_⟩
  obtain ⟨hdoc, -, -, hod, -⟩ := Space.between_symm c o d hcod
  obtain ⟨N, dN, oN⟩ := Space.line_from_points d o (Ne.symm hod)
  exact Space.on_plane_of_in_plane c N ψ ⟨Space.between_on_line_2 d o c N ⟨hdoc, dN, oN⟩,
    Space.line_in_plane d o N ψ ⟨Ne.symm hod, dN, oN, dψ, oψ⟩⟩

/-- The rectangle `abed`, as System E's. -/
theorem Upright.rect (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    (W : Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂) :
    distinctPointsOnLine a₂ b₂ AB₂ ∧ distinctPointsOnLine b₂ e₂ BE₂ ∧
    distinctPointsOnLine e₂ d₂ ED₂ ∧ distinctPointsOnLine d₂ a₂ DA₂ ∧ ¬ d₂.onLine AB₂ ∧
    ∠ d₂:a₂:b₂ = ∟ ∧ ∠ e₂:b₂:a₂ = ∟ ∧ d₂.sameSide e₂ AB₂ ∧ |(d₂─a₂)| = |(e₂─b₂)| := by
  have hab := U.ne_ab
  refine ⟨W.hAB, W.hBE, W.hED, W.hDA,
    fun hd => U.Rd.2.1 (Space.on_plane_of_in_plane d L π
      ⟨Space.over_on_line σ d₂ AB₂ d L ⟨W.od, W.oAB, hd⟩, W.hLπ⟩), ?_, ?_, ?_, ?_⟩
  · rw [← Space.over_angle σ d₂ a₂ b₂ d a b ⟨W.od, W.oa, W.ob⟩]
    exact U.Rd.2.2 b U.Re.1 (Ne.symm hab)
  · rw [← Space.over_angle σ e₂ b₂ a₂ e b a ⟨W.oe, W.ob, W.oa⟩]
    exact U.Re.2.2 a U.Rd.1 hab
  · exact pull_same_side d e L d₂ e₂ AB₂ σ π ⟨W.od, W.oe, W.oAB, W.hLπ,
      Space.same_side_trans d s e π ⟨U.sd, Space.same_side_symm e s π U.se⟩⟩
  · rw [← Space.over_dist σ d₂ a₂ d a ⟨W.od, W.oa⟩,
      ← Space.over_dist σ e₂ b₂ e b ⟨W.oe, W.ob⟩,
      U.hd, U.he]

set_option maxHeartbeats 1600000 in
/-- The rectangle `abed` is in the prism. -/
theorem Upright.wall_in (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    (W : Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂) {y : Space.Point}
    (hy : y ∈ placed σ (quadrangle a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂)) :
    y ∈ columnOver π s h (triangle a' b' c' AB BC CA) := by
  have T := U.T
  obtain ⟨aT, bT, -⟩ := mem_triangle a' b' c' AB BC CA T
  obtain ⟨y₂, hy₂, oy₂⟩ := hy
  have aπ := U.Rd.1
  have bπ := U.Re.1
  have aσ := Space.over_on_plane σ a₂ a W.oa
  have bσ := Space.over_on_plane σ b₂ b W.ob
  have dσ := Space.over_on_plane σ d₂ d W.od
  have yσ := Space.over_on_plane σ y₂ y oy₂
  obtain ⟨z₂, hz, hyz⟩ := wall_foot a₂ b₂ d₂ e₂ y₂ AB₂ BE₂ ED₂ DA₂
    ⟨(U.rect W).1, (U.rect W).2.1, (U.rect W).2.2.1, (U.rect W).2.2.2.1,
      (U.rect W).2.2.2.2.1, (U.rect W).2.2.2.2.2.1, (U.rect W).2.2.2.2.2.2.1,
      (U.rect W).2.2.2.2.2.2.2.1, (U.rect W).2.2.2.2.2.2.2.2, hy₂⟩
  obtain ⟨z, oz₂⟩ := Space.push_point z₂ σ
  have zσ := Space.over_on_plane σ z₂ z oz₂
  have hzs : z = a ∨ z = b ∨ Space.between a z b := by
    rcases hz with e | e | hb
    · exact Or.inl (Space.over_unique σ z₂ z a ⟨oz₂, e ▸ W.oa⟩)
    · exact Or.inr (Or.inl (Space.over_unique σ z₂ z b ⟨oz₂, e ▸ W.ob⟩))
    · exact Or.inr (Or.inr (Space.over_between σ a₂ z₂ b₂ a z b ⟨W.oa, oz₂, W.ob, hb⟩))
  have zπ : z.onPlane π := by
    rcases hzs with e | e | hb
    · rw [e]; exact aπ
    · rw [e]; exact bπ
    · exact Space.between_on_plane a z b π ⟨hb, aπ, bπ⟩
  obtain ⟨z', oz⟩ := Space.pull_point z π zπ
  have zT : z' ∈ triangle a' b' c' AB BC CA := by
    rcases hzs with e | e | hb
    · rw [Space.over_inj π z' a' a ⟨e ▸ oz, U.oa⟩]; exact aT
    · rw [Space.over_inj π z' b' b ⟨e ▸ oz, U.ob⟩]; exact bT
    · exact convex_triangle a' b' c' AB BC CA a' b' z' aT bT
        (Space.over_between' π a' z' b' a z b ⟨U.oa, oz, U.ob, hb⟩)
  refine ⟨z, ⟨z', zT, oz⟩, ?_⟩
  rcases hyz with e | ⟨c₁, c₂, hs, hle⟩
  · exact Or.inl (Space.over_unique σ y₂ y z ⟨oy₂, e ▸ oz₂⟩)
  · have ys : y.sameSide d π := push_same_side W.oAB W.hLπ (Ne.symm W.hne) oy₂ W.od hs
    have PR := Elements.Book11.proposition_18 d a π σ ⟨U.Rd, dσ, aσ⟩
    have Ry : RightToPlane y z π := by
      by_cases hza : z = a
      · have hzb : z ≠ b := fun e => U.ne_ab (hza.symm.trans e)
        refine PR.2 y z b yσ zσ zπ bσ bπ hzb (Space.same_side_not_on y d π ys).1 ?_
        rw [Space.over_angle σ y₂ z₂ b₂ y z b ⟨oy₂, oz₂, W.ob⟩]
        exact c₂ fun e => hzb (Space.over_unique σ z₂ z b ⟨oz₂, e ▸ W.ob⟩)
      · refine PR.2 y z a yσ zσ zπ aσ aπ hza (Space.same_side_not_on y d π ys).1 ?_
        rw [Space.over_angle σ y₂ z₂ a₂ y z a ⟨oy₂, oz₂, W.oa⟩]
        exact c₁ fun e => hza (Space.over_unique σ z₂ z a ⟨oz₂, e ▸ W.oa⟩)
    refine Or.inr ⟨Ry, Space.same_side_trans y d s π ⟨ys, U.sd⟩, ?_⟩
    rw [Space.over_dist σ y₂ z₂ y z ⟨oy₂, oz₂⟩, ← U.hd,
      Space.over_dist σ d₂ a₂ d a ⟨W.od, W.oa⟩]
    exact hle

set_option maxHeartbeats 1600000 in
/-- The upright prism on a triangle is Book 11's: the three pyramids `abcf`, `abef`,
`adef`. The plane through `a`, `b`, `f` cuts it into the pyramid `abcf` and the pyramid
from `f` on the rectangle `abed` (`Upright.base`, `Upright.wall`, `column_star`), and the
plane through `a`, `e`, `f` cuts this into the pyramids `abef`, `aedf` (`coneOver_cut`).
-/
theorem Upright.volume (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    volumeOf (columnOver π s h (triangle a' b' c' AB BC CA)) =
      Space.volume a b c f + Space.volume a b e f + Space.volume a d e f := by
  have T := U.T
  obtain ⟨aT, bT, cT⟩ := mem_triangle a' b' c' AB BC CA T
  obtain ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, W⟩ := U.exists_wall
  obtain ⟨ψ, aψ, bψ, fψ⟩ := Space.plane_from_points a b f
  have cψ := U.c_off aψ bψ fψ
  obtain ⟨opp, dψ⟩ := U.opp aψ bψ fψ
  have fπ := U.Rf.2.1
  have hπψ : π ≠ ψ := fun e => fπ (e ▸ fψ)
  have hLψ := Space.line_in_plane a b L ψ ⟨U.ne_ab, W.aL, W.bL, aψ, bψ⟩
  have fσ : ¬ f.onPlane σ := fun hf =>
    absurd (Space.over_on_line' π c' AB c L ⟨U.oc, oL, (W.V f c U.Rf).mp hf⟩)
      (by euclid_finish)
  have hσψ : σ ≠ ψ := fun e => fσ (e ▸ fψ)
  have fP : f ∈ columnOver π s h (triangle a' b' c' AB BC CA) :=
    ⟨c, ⟨c', cT, U.oc⟩, Or.inr ⟨U.Rf, U.sf, le_of_eq U.hf⟩⟩
  have star := fun (y p : Space.Point)
      (hy : y ∈ columnOver π s h (triangle a' b' c' AB BC CA))
      (hb : Space.between f p y) =>
    column_star (convex_triangle a' b' c' AB BC CA) U.oc cT U.Rf U.hf U.sf hy hb
  have rect := U.rect W
  obtain ⟨Q, o₂, ho₁, -⟩ := rectangle_quad a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ rect
  have hed : e.sameSide d ψ := push_same_side W.oAB hLψ hσψ W.oe W.od (by
    have := rect.2.2.2.2.2.2.2.1
    euclid_finish)
  have E₁ : columnOver π s h (triangle a' b' c' AB BC CA) ∩ halfSpace ψ c =
      coneOver f π (triangle a' b' c' AB BC CA) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hp, hH⟩
      exact U.base aψ bψ fψ hp hH
    · rintro p (rfl | ⟨q, ⟨q', hq', oq⟩, hpq⟩)
      · exact ⟨fP, Or.inl fψ⟩
      · have hq : q ∈ columnOver π s h (triangle a' b' c' AB BC CA) :=
          ⟨q, ⟨q', hq', oq⟩, Or.inl rfl⟩
        have hqH : q ∈ halfSpace ψ c := (halfSpace_iff oL hLψ hπψ oq U.oc).mpr hq'.1.1
        rcases hpq with rfl | hb
        · exact ⟨hq, hqH⟩
        · exact ⟨star q p hq hb, (ray_halfSpace fψ hb).mpr hqH⟩
  have E₂ : columnOver π s h (triangle a' b' c' AB BC CA) ∩ halfSpace ψ d =
      coneOver f σ (quadrangle a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hp, hH⟩
      exact U.wall oL W aψ bψ fψ opp hp hH
    · rintro p (rfl | ⟨y, hy, hpy⟩)
      · exact ⟨fP, Or.inl fψ⟩
      · have hyP := U.wall_in W hy
        obtain ⟨y₂, hy₂, oy₂⟩ := hy
        have hyH : y ∈ halfSpace ψ d := by
          rcases (halfSpace_iff W.oAB hLψ hσψ oy₂ W.oe).mpr hy₂.1.1.1 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Space.same_side_trans y e d ψ ⟨h', hed⟩)
        rcases hpy with rfl | hb
        · exact ⟨hyP, hyH⟩
        · exact ⟨star y p hyP hb, (ray_halfSpace fψ hb).mpr hyH⟩
  rw [volume_cut _ ψ c d
    (sbounded_columnOver (bounded_triangle a' b' c' AB BC CA T) π s h) cψ dψ opp, E₁, E₂,
    volume_pyramid a' b' c' AB BC CA a b c f π T U.oa U.ob U.oc fπ]
  -- the pyramid on the rectangle, cut through `ae`
  have hae : a₂ ≠ e₂ := by euclid_finish
  obtain ⟨AE₂, hAE⟩ := line_from_points a₂ e₂ hae
  obtain ⟨hbd, T₁, T₂, i₁, i₂⟩ := quadrangle_inter a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂ AE₂ Q
    ⟨hAE.1, hAE.2, hae⟩
  rw [coneOver_cut (bounded_quadrangle a₂ b₂ e₂ d₂ AB₂ BE₂ ED₂ DA₂ Q) fσ hbd, i₁, i₂,
    volume_pyramid a₂ b₂ e₂ AB₂ BE₂ AE₂ a b e f σ T₁ W.oa W.ob W.oe fσ,
    volume_pyramid a₂ e₂ d₂ AE₂ ED₂ DA₂ a e d f σ T₂ W.oa W.oe W.od fσ,
    Space.volume_symm_2 a e d f]
  ring

end

/-! The solids on the figures of a plane, as areas -/

noncomputable instance : Elements.Book10.Model Volume where
  val a := a.1
  pos a := a.2
  val_mult := Positive.mult_val
  val_lt := Iff.rfl
  val_inj := Subtype.ext_iff.symm
  val_add := Positive.coe_add

/-- If an area is to an area as a solid to a solid, the product of the extremes is that
of the means: a fact of the model (`proportion_iff_mul`), by which the solids on the
figures of one plane are measured by their bases. -/
theorem cross_mul {X Y Z W : Type} [Figure X Area] [Figure Y Area] [Figure Z Volume]
    [Figure W Volume] {p : X} {q : Y} {r : Z} {s : W} (h : p ∶ q ∷ r ∶ s) :
    size p * size s = size q * size r := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  exact Elements.Book10.proportion_iff_mul.mp H

/-- The pyramids with the apex `t` on the triangles of `π` are to their bases in one
ratio [Prop. 12.5]: `κ`, as a number. -/
theorem pyramid_kappa {t : Space.Point} {π : Space.Plane} (ht : ¬ t.onPlane π) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (a' b' c' : Point) (L : Line) (a b c : Space.Point),
      distinctPointsOnLine b' c' L → ¬ a'.onLine L → π.over a' a → π.over b' b →
      π.over c' c → Space.volume a b c t = κ * Triangle.area △a':b':c' := by
  obtain ⟨h, H⟩ := exists_height ht
  -- a triangle of the plane
  obtain ⟨b₀', -⟩ := arbitrary_point
  obtain ⟨c₀', hbc⟩ := distinct_points b₀'
  obtain ⟨L₀, hL₀⟩ := line_from_points b₀' c₀' hbc
  obtain ⟨a₀', x₀', ha₀⟩ := exists_opposite L₀
  obtain ⟨a₀, oa₀⟩ := Space.push_point a₀' π
  obtain ⟨b₀, ob₀⟩ := Space.push_point b₀' π
  obtain ⟨c₀, oc₀⟩ := Space.push_point c₀' π
  obtain ⟨S₀, pa, pb, pc, -⟩ := base_triangle ⟨hL₀.1, hL₀.2, hbc⟩ ha₀.1 oa₀ ob₀ oc₀ ht
  have r₀ := proposition_5 a₀ b₀ c₀ t a₀ b₀ c₀ t π π h
    ⟨S₀, S₀, pa, pb, pc, pa, pb, pc, H, H⟩
  have A₀ : 0 < Space.area a₀ b₀ c₀ := r₀.1
  have V₀ : 0 < Space.volume a₀ b₀ c₀ t := r₀.2.2.1
  refine ⟨Space.volume a₀ b₀ c₀ t / Space.area a₀ b₀ c₀, div_pos V₀ A₀, ?_⟩
  intro a' b' c' L a b c hL ha oa ob oc
  obtain ⟨S, qa, qb, qc, ar⟩ := base_triangle hL ha oa ob oc ht
  have r := proposition_5 a b c t a₀ b₀ c₀ t π π h ⟨S, S₀, qa, qb, qc, pa, pb, pc, H, H⟩
  have := cross_mul r
  simp only [size_tri, size_pyramid] at this
  rw [← ar, div_mul_eq_mul_div, eq_div_iff (ne_of_gt A₀)]
  linarith

section
variable {t : Space.Point} {π : Space.Plane} {κ : ℝ}

/-- The cones with the apex `t` on the figures of `π`, measured by `κ`, are as the areas
of the figures: monotone (`volume_mono`), cut with them (`coneOver_cut`), and on a
triangle the pyramid (`volume_pyramid`). -/
theorem areaLike_cone (ht : ¬ t.onPlane π) (hκ : 0 < κ)
    (K : ∀ (a' b' c' : Point) (L : Line) (a b c : Space.Point),
      distinctPointsOnLine b' c' L → ¬ a'.onLine L → π.over a' a → π.over b' b →
      π.over c' c → Space.volume a b c t = κ * Triangle.area △a':b':c') :
    AreaLike fun R => volumeOf (coneOver t π R) / κ where
  mono S T hT h := by
    have := volume_mono _ _ (sbounded_coneOver hT t π) (coneOver_mono (t := t) (π := π) h)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hκ.le)
  cut S L x y hS hxy := by
    show _ / κ = _ / κ + _ / κ
    rw [coneOver_cut hS ht hxy, add_div]
  tri a' b' c' AB BC CA T := by
    obtain ⟨a, oa⟩ := Space.push_point a' π
    obtain ⟨b, ob⟩ := Space.push_point b' π
    obtain ⟨c, oc⟩ := Space.push_point c' π
    show _ / κ = _
    rw [volume_pyramid a' b' c' AB BC CA a b c t π T oa ob oc ht,
      K a' b' c' BC a b c (by euclid_finish) (by euclid_finish) oa ob oc,
      mul_div_cancel_left₀ _ (ne_of_gt hκ)]

/-- The pyramid on a polygon of `π` is to the polygon in the same ratio. -/
theorem sfan_kappa
    (K : ∀ (a' b' c' : Point) (L : Line) (a b c : Space.Point),
      distinctPointsOnLine b' c' L → ¬ a'.onLine L → π.over a' a → π.over b' b →
      π.over c' c → Space.volume a b c t = κ * Triangle.area △a':b':c')
    {n : ℕ} {v : ℕ → Point} {w : ℕ → Space.Point} {L : ℕ → Line}
    (hv : ConvexPolygon n v L) (ow : ∀ i, π.over (v i) (w i)) :
    size (pyramidOn t n w) = κ * size (polygon n v) := by
  have key : ∀ k, k ≤ n → sfan t w (k + 1) = κ * fan v (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      show 0 + Space.volume _ _ _ _ = κ * (0 + Triangle.area _)
      rw [K (v 0) (v 1) (v 2) (L 1) (w 0) (w 1) (w 2) (hv.2.2.1 1)
        (off_of_sameSide _ _ _ (hv.side₁ hk)) (ow 0) (ow 1) (ow 2)]
      ring
    | succ k ih =>
      intro hk
      show sfan t w (k + 1) + Space.volume _ _ _ _ = κ * (fan v (k + 1) + Triangle.area _)
      rw [ih (by omega), K (v 0) (v (k + 2)) (v (k + 3)) (L (k + 2)) (w 0) (w (k + 2))
        (w (k + 3)) (hv.2.2.1 (k + 2)) (off_of_sameSide _ _ _ (hv.side₁ hk)) (ow 0)
        (ow (k + 2)) (ow (k + 3))]
      ring
  exact key n le_rfl

end

/-- Exhaustion of the cone: there is left about the pyramid on a polygon of `4 · 2ᵏ`
sides in its base less than any given solid `e`. The pyramid on the square is more than
half the cone, those on the triangles more than half the segments of the cone, and so
on [Prop. 10.1]: `exhaust_circle`, of the cones on the figures of the base. -/
theorem exhaust_cone {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (e : ℝ) (he : 0 < e) :
    ∃ (k : ℕ) (v : ℕ → Point) (L : ℕ → Line), IsGon α o' k v L ∧
      ∀ w : ℕ → Space.Point, (∀ i, π.over (v i) (w i)) →
        size (pyramidOn t (gonN k) w) < volumeOf (cone t π α) ∧
        volumeOf (cone t π α) - size (pyramidOn t (gonN k) w) < e := by
  obtain ⟨ho, -, R⟩ := C
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa R.2.1
  obtain ⟨k, v, L, hG, h₁, h₂⟩ :=
    exhaust_circle (areaLike_cone R.2.1 hκ K) ho (e / κ) (div_pos he hκ)
  refine ⟨k, v, L, hG, fun w ow => ?_⟩
  rw [sfan_kappa K (Gon.inscribed hG).1 ow]
  have h₁' := (lt_div_iff₀ hκ).mp h₁
  have h₂' := mul_lt_mul_of_pos_right h₂ hκ
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hκ), div_mul_cancel₀ _ (ne_of_gt hκ)] at h₂'
  exact ⟨by show κ * _ < volumeOf (coneOver t π (disc α)); linarith,
    by show volumeOf (coneOver t π (disc α)) - κ * _ < e; linarith⟩

/-- The pyramid on a polygon of `4 · 2ᵏ` sides in the base of a cone is less than the
cone. -/
theorem cone_gon {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (k : ℕ) :
    ∃ (v : ℕ → Point) (L : ℕ → Line), IsGon α o' k v L ∧
      ∀ w : ℕ → Space.Point, (∀ i, π.over (v i) (w i)) →
        size (pyramidOn t (gonN k) w) < volumeOf (cone t π α) := by
  obtain ⟨ho, -, R⟩ := C
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa R.2.1
  obtain ⟨v, L, hG, h₁⟩ := exists_gon (areaLike_cone R.2.1 hκ K) ho k
  refine ⟨v, L, hG, fun w ow => ?_⟩
  rw [sfan_kappa K (Gon.inscribed hG).1 ow]
  have h₁' := (lt_div_iff₀ hκ).mp h₁
  show κ * _ < volumeOf (coneOver t π (disc α))
  linarith

/-! The upright solids on the figures of a plane -/

/-- A point above `q` of `π`, on the side of `s`, at the height `c₀c₁` [Props. 11.12,
1.3]. -/
theorem raise {π : Space.Plane} {q s c₀ c₁ : Space.Point} (hq : q.onPlane π)
    (hs : ¬ s.onPlane π) (hc : c₀ ≠ c₁) :
    ∃ x : Space.Point, RightToPlane x q π ∧ x.sameSide s π ∧
      Space.dist x q = Space.dist c₀ c₁ := by
  obtain ⟨u, Ru⟩ := Elements.Book11.proposition_12 q π hq
  have huq : u ≠ q := fun e => Ru.2.1 (e ▸ hq)
  obtain ⟨U, uU, qU⟩ := Space.line_from_points u q huq
  have mk : ∀ u' : Space.Point, RightToPlane u' q π → u'.onLine U → ¬ u'.sameSide s π →
      ∃ x : Space.Point, RightToPlane x q π ∧ x.sameSide s π ∧
        Space.dist x q = Space.dist c₀ c₁ := by
    intro u' R' u'U hn
    have hu'q : u' ≠ q := fun e => R'.2.1 (e ▸ hq)
    obtain ⟨z, zU, hz, hd⟩ := beyond_space u' q c₀ c₁ U ⟨u'U, qU, hu'q, hc⟩
    have hzq : z ≠ q := fun e => (Space.between_symm u' q z hz).2.2.2.1 e.symm
    have Rz := RightToPlane.of_on_line u' q z U π ⟨R', u'U, qU, zU, hzq⟩
    have h₁ : ¬ z.sameSide u' π := fun h =>
      Space.between_opposite u' q z π ⟨hz, hq, R'.2.1⟩ (Space.same_side_symm z u' π h)
    exact ⟨z, Rz, Space.same_side_two z u' s π ⟨Rz.2.1, R'.2.1, hs, h₁, hn⟩, by
      rw [Space.dist_symm z q]; exact hd⟩
  by_cases h : u.sameSide s π
  · obtain ⟨u₂, u₂U, hu₂, -⟩ := beyond_space u q u q U ⟨uU, qU, huq, huq⟩
    have hu₂q : u₂ ≠ q := fun e => (Space.between_symm u q u₂ hu₂).2.2.2.1 e.symm
    have R₂ := RightToPlane.of_on_line u q u₂ U π ⟨Ru, uU, qU, u₂U, hu₂q⟩
    refine mk u₂ R₂ u₂U fun h' => ?_
    exact Space.between_opposite u q u₂ π ⟨hu₂, hq, Ru.2.1⟩
      (Space.same_side_trans u s u₂ π ⟨h, Space.same_side_symm u₂ s π h'⟩)
  · exact mk u Ru uU h

/-- The opposite sides `ab`, `ed` of a rectangle do not meet [Prop. 1.33]. -/
theorem rectangle_par : ∀ (a b d e : Point) (AB BE ED DA : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b e BE ∧
    distinctPointsOnLine e d ED ∧ distinctPointsOnLine d a DA ∧ ¬ d.onLine AB ∧
    ∠ d:a:b = ∟ ∧ ∠ e:b:a = ∟ ∧ d.sameSide e AB ∧ |(d─a)| = |(e─b)| →
    ¬ AB.intersectsLine ED := by
  rintro a b d e AB BE ED DA ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁⟩
  have he : ¬ e.onLine AB := by euclid_finish
  obtain ⟨par, s₁⟩ := perp_parallel a b d e AB DA BE
    ⟨hAB.1, hAB.2.1, hAB.2.2, hd, he, a₁, a₂, hDA, ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩⟩
  have := (Elements.Book1.proposition_33 d a e b DA BE ED AB (by euclid_finish)).2.1
  euclid_finish

section
variable {π : Space.Plane} {s : Space.Point} {h : ℝ} {a' b' c' : Point} {AB BC CA : Line}
  {a b c d e f : Space.Point}

/-- The prism, read from `b`. -/
theorem Upright.rot (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    Upright π s h b' c' a' BC CA AB b c a e f d := by
  have T := U.T
  exact ⟨by euclid_finish, U.ob, U.oc, U.oa, U.Re, U.Rf, U.Rd, U.he, U.hf, U.hd, U.se,
    U.sf, U.sd⟩

/-- The side `abed` of an upright prism is a parallelogram [Props. 11.6, 1.33]. -/
theorem Upright.pgram (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    IsPgram a b e d := by
  obtain ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, W⟩ := U.exists_wall
  have rect := U.rect W
  have par := rectangle_par a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ rect
  obtain ⟨DE, oDE⟩ := Space.push_line ED₂ σ
  have dDE := Space.over_on_line σ d₂ ED₂ d DE ⟨W.od, oDE, W.hED.2.1⟩
  have eDE := Space.over_on_line σ e₂ ED₂ e DE ⟨W.oe, oDE, W.hED.1⟩
  have hLDE : L ≠ DE := fun h' => U.Rd.2.1 (Space.on_plane_of_in_plane d L π
    ⟨h' ▸ dDE, W.hLπ⟩)
  have p₁ : Parallel L DE := ⟨σ, W.hL, Space.over_line_in_plane σ ED₂ DE oDE,
    push_parallel L DE AB₂ ED₂ σ ⟨W.oAB, oDE, hLDE, par⟩⟩
  have hda : d ≠ a := fun h' => U.Rd.2.1 (h' ▸ U.Rd.1)
  have heb : e ≠ b := fun h' => U.Re.2.1 (h' ▸ U.Re.1)
  obtain ⟨D, dD, aD⟩ := Space.line_from_points d a hda
  obtain ⟨E, eE, bE⟩ := Space.line_from_points e b heb
  have p₂ := Elements.Book11.proposition_6 d a e b D E π
    ⟨U.Rd, U.Re, U.ne_ab, dD, aD, eE, bE⟩
  exact ⟨L, DE, D, E, W.aL, W.bL, dDE, eDE, aD, dD, bE, eE, p₁, p₂⟩

/-- An upright prism is a prism (Def. 11.13). -/
theorem Upright.isPrism (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    IsPrism a b c d e f π := by
  have T := U.T
  obtain ⟨S, ha, hb, hc, -⟩ := base_triangle (a' := a') (b' := b') (c' := c') (L := BC)
    (by euclid_finish) (by euclid_finish) U.oa U.ob U.oc U.Rd.2.1
  exact ⟨U.pgram, U.rot.pgram, U.rot.rot.pgram.swap, ha, hb, hc, S⟩

/-- The upright prism on a triangle is three of the pyramid of the same height on it
[Prop. 12.7 corollary]. -/
theorem Upright.volume_eq (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    {g : Space.Point} (Hg : ApexHeight g π h) :
    volumeOf (columnOver π s h (triangle a' b' c' AB BC CA)) =
      3 * Space.volume a b c g := by
  rw [U.volume]
  have := proposition_7_corollary a b c d e f g π h ⟨U.isPrism, ⟨c, U.Rf, U.hf⟩, Hg⟩
  simpa [size_prism, size_pyramid] using this

end

section
variable {t o : Space.Point} {π : Space.Plane} {κ : ℝ}

/-- The upright solids of the height of `t` on the figures of `π`, measured by three of
`κ`, are as the areas of the figures: monotone, cut with them (`columnOver_cut`), and on
a triangle the prism, three of the pyramid (`Upright.volume_eq`). -/
theorem areaLike_column (R : RightToPlane t o π) (hκ : 0 < κ)
    (K : ∀ (a' b' c' : Point) (L : Line) (a b c : Space.Point),
      distinctPointsOnLine b' c' L → ¬ a'.onLine L → π.over a' a → π.over b' b →
      π.over c' c → Space.volume a b c t = κ * Triangle.area △a':b':c') :
    AreaLike fun S => volumeOf (columnOver π t (Space.dist t o) S) / (3 * κ) where
  mono S T hT h := by
    have := volume_mono _ _ (sbounded_columnOver hT π t (Space.dist t o))
      (columnOver_mono (π := π) (s := t) (h := Space.dist t o) h)
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 3 * κ))
  cut S L x y hS hxy := by
    show _ / (3 * κ) = _ / (3 * κ) + _ / (3 * κ)
    rw [columnOver_cut hS hxy, add_div]
  tri a' b' c' AB BC CA T := by
    obtain ⟨a, oa⟩ := Space.push_point a' π
    obtain ⟨b, ob⟩ := Space.push_point b' π
    obtain ⟨c, oc⟩ := Space.push_point c' π
    have hto : t ≠ o := fun e => R.2.1 (e ▸ R.1)
    obtain ⟨d, Rd, sd, hd⟩ := raise (Space.over_on_plane π a' a oa) R.2.1 hto
    obtain ⟨e, Re, se, he⟩ := raise (Space.over_on_plane π b' b ob) R.2.1 hto
    obtain ⟨f, Rf, sf, hf⟩ := raise (Space.over_on_plane π c' c oc) R.2.1 hto
    have U : Upright π t (Space.dist t o) a' b' c' AB BC CA a b c d e f :=
      ⟨T, oa, ob, oc, Rd, Re, Rf, hd, he, hf, sd, se, sf⟩
    show _ / (3 * κ) = _
    rw [U.volume_eq ⟨o, R, rfl⟩,
      K a' b' c' BC a b c (by euclid_finish) (by euclid_finish) oa ob oc]
    field_simp

end

/-- Exhaustion of the cylinder: there is left about the prism on a polygon of `4 · 2ᵏ`
sides in its base less than any given solid `e`. The prism is three of the pyramid of
the same height [Prop. 12.7 corollary]. -/
theorem exhaust_cylinder {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (e : ℝ) (he : 0 < e) :
    ∃ (k : ℕ) (v : ℕ → Point) (L : ℕ → Line), IsGon α o' k v L ∧
      ∀ w : ℕ → Space.Point, (∀ i, π.over (v i) (w i)) →
        3 * size (pyramidOn t (gonN k) w) < volumeOf (cylinder t o π α) ∧
        volumeOf (cylinder t o π α) - 3 * size (pyramidOn t (gonN k) w) < e := by
  obtain ⟨ho, -, R⟩ := C
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa R.2.1
  have h3 : (0 : ℝ) < 3 * κ := by linarith
  obtain ⟨k, v, L, hG, h₁, h₂⟩ :=
    exhaust_circle (areaLike_column R hκ K) ho (e / (3 * κ)) (div_pos he h3)
  refine ⟨k, v, L, hG, fun w ow => ?_⟩
  rw [sfan_kappa K (Gon.inscribed hG).1 ow]
  have h₁' := (lt_div_iff₀ h3).mp h₁
  have h₂' := mul_lt_mul_of_pos_right h₂ h3
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt h3), div_mul_cancel₀ _ (ne_of_gt h3)] at h₂'
  constructor
  · show 3 * (κ * _) < volumeOf (columnOver π t (Space.dist t o) (disc α))
    linarith
  · show volumeOf (columnOver π t (Space.dist t o) (disc α)) - 3 * (κ * _) < e
    linarith

/-- The prism on a polygon of `4 · 2ᵏ` sides in the base of a cylinder is less than the
cylinder. -/
theorem cylinder_gon {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (k : ℕ) :
    ∃ (v : ℕ → Point) (L : ℕ → Line), IsGon α o' k v L ∧
      ∀ w : ℕ → Space.Point, (∀ i, π.over (v i) (w i)) →
        3 * size (pyramidOn t (gonN k) w) < volumeOf (cylinder t o π α) := by
  obtain ⟨ho, -, R⟩ := C
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa R.2.1
  have h3 : (0 : ℝ) < 3 * κ := by linarith
  obtain ⟨v, L, hG, h₁⟩ := exists_gon (areaLike_column R hκ K) ho k
  refine ⟨v, L, hG, fun w ow => ?_⟩
  rw [sfan_kappa K (Gon.inscribed hG).1 ow]
  have h₁' := (lt_div_iff₀ h3).mp h₁
  show 3 * (κ * _) < volumeOf (columnOver π t (Space.dist t o) (disc α))
  linarith

end Elements.Book12
