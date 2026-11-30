import Elements.Book11.Prop18
import Elements.Book12.Prop08
import Elements.Book12.Pyramid
import Elements.Book12.Slice

/-
Cones and upright solids on the figures of a plane (`coneOver`, `columnOver`): they are
bounded, a cut of the base by a straight line is a cut of the solid by a plane, and on a
triangle they are Book 11's pyramid and prism. So the solids on the figures of one plane
have what `AreaLike` asks, and the exhaustion of the circle is that of the cone and the
cylinder.
-/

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
  rw [oa.dist oc, oa.dist ob, ob.dist oc]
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
    have h₃ := oo.dist oq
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
  have h₃ := oo.dist oq
  have h₅ := le_max_right h 0
  have h₆ := le_max_left h 0
  show Space.dist o p ≤ _
  rcases hpq with rfl | ⟨-, -, hpq⟩
  · linarith
  · have := sdist_le o q p
    have := Space.dist_symm p q
    linarith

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
  have hx : ¬ x.onPlane σ := fun hx => h.1 (ox.pull_on oL (on_section oL hσ hne (Space.over_on_plane π x' x ox) hx))
  have hy : ¬ y.onPlane σ := fun hy => h.2.1 (oy.pull_on oL (on_section oL hσ hne (Space.over_on_plane π y' y oy) hy))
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
  have uL := ou.push_on oL hu'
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
    have hpq : p ≠ q := R.ne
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
      · have hpq : p ≠ q := R.ne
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
      have hpq : p ≠ q := R.ne
      obtain ⟨Q, pQ, qQ⟩ := Space.line_from_points p q hpq
      have zQ := Space.between_on_line_1 p z q Q ⟨hz, pQ, qQ⟩
      have hzq : z ≠ q := (Space.between_symm p z q hz).2.2.2.1
      have := RightToPlane.of_on_line p q z Q π ⟨R, pQ, qQ, zQ, hzq⟩
      exact hq ((V z q this).mp zσ)
    exact halfSpace_mem hs

/-- The upright solid depends only on the side of the base. -/
theorem columnOver_side {π : Space.Plane} {s s' : Space.Point} (h : s.sameSide s' π)
    (x : ℝ) (R : Set Point) : columnOver π s x R = columnOver π s' x R := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl | ⟨Rp, sp, hle⟩⟩
    · exact ⟨_, hq, Or.inl rfl⟩
    · exact ⟨q, hq, Or.inr ⟨Rp, Space.same_side_trans p s s' π ⟨sp, h⟩, hle⟩⟩
  · rintro ⟨q, hq, rfl | ⟨Rp, sp, hle⟩⟩
    · exact ⟨_, hq, Or.inl rfl⟩
    · exact ⟨q, hq, Or.inr ⟨Rp, Space.same_side_trans p s' s π
        ⟨sp, Space.same_side_symm s s' π h⟩, hle⟩⟩

/-- The upright solid on a figure cut by a straight line `L'` is the solid cut by the
upright plane `σ` on the straight line. -/
theorem columnOver_inter {π σ : Space.Plane} {s : Space.Point} {h : ℝ} {R : Set Point}
    {L' : Line} {L : Space.Line} (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    (V : ∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine L))
    {z' : Point} {z : Space.Point} (oz : π.over z' z) :
    columnOver π s h (R ∩ halfPlane L' z') = columnOver π s h R ∩ halfSpace σ z := by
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
  have hx : ¬ x.onPlane σ := fun hx => hxy.1 (ox.pull_on oL (on_section oL hσ hne (Space.over_on_plane π x' x ox) hx))
  have hy : ¬ y.onPlane σ := fun hy => hxy.2.1 (oy.pull_on oL (on_section oL hσ hne (Space.over_on_plane π y' y oy) hy))
  have hs : ¬ x.sameSide y σ := fun hs =>
    hxy.2.2 (pull_same_side x y L x' y' L' π σ ⟨ox, oy, oL, hσ, hs⟩)
  rw [columnOver_inter oL hσ hne V ox, columnOver_inter oL hσ hne V oy]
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
  have par : ¬ PQ.intersectsLine FC := fun h => parallel_of_right c q f p M FC PQ
    ⟨⟨hc, hq, hcq⟩, by euclid_finish, by euclid_finish, a₁, a₂⟩ (intersection_symm _ _ h)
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

/-- The rectangle `abed` on `ab`: its sides, right angles at `a`, `b`, and `ad`, `be`
equal on one side of `ab`. -/
abbrev Rect (a b d e : Point) (AB BE ED DA : Line) : Prop :=
  distinctPointsOnLine a b AB ∧ distinctPointsOnLine b e BE ∧
  distinctPointsOnLine e d ED ∧ distinctPointsOnLine d a DA ∧ ¬ d.onLine AB ∧
  ∠ d:a:b = ∟ ∧ ∠ e:b:a = ∟ ∧ d.sameSide e AB ∧ |(d─a)| = |(e─b)|

/-- The opposite sides of a rectangle do not meet: `be`, `da` [Prop. 1.28], `ab`, `ed`
[Prop. 1.33]. -/
theorem rect_sides {a b d e : Point} {AB BE ED DA : Line} (R : Rect a b d e AB BE ED DA) :
    ¬ e.onLine AB ∧ ¬ BE.intersectsLine DA ∧ e.sameSide b DA ∧ ¬ ED.intersectsLine AB := by
  obtain ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁⟩ := R
  have he : ¬ e.onLine AB := by euclid_finish
  obtain ⟨par, s₁⟩ := perp_parallel a b d e AB DA BE
    ⟨hAB.1, hAB.2.1, hAB.2.2, hd, he, a₁, a₂, hDA, ⟨hBE.2.1, hBE.1, hBE.2.2.symm⟩⟩
  have := (Elements.Book1.proposition_33 d a e b DA BE ED AB (by euclid_finish)).2.1
  exact ⟨he, par, s₁, by euclid_finish⟩

/-! The upright prism on a triangle -/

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

/-- The plane `ψ` through `a`, `b`, `f` does not have `c`. -/
theorem Upright.c_off (U : Upright π s h a' b' c' AB BC CA a b c d e f) {ψ : Space.Plane}
    (aψ : a.onPlane ψ) (bψ : b.onPlane ψ) (fψ : f.onPlane ψ) : ¬ c.onPlane ψ := by
  have T := U.T
  obtain ⟨L, oL⟩ := Space.push_line AB π
  have aL := U.oa.push_on oL (by euclid_finish)
  have bL := U.ob.push_on oL (by euclid_finish)
  have cL : ¬ c.onLine L := fun hc => absurd (U.oc.pull_on oL hc) (by euclid_finish)
  have hab : a ≠ b := fun e =>
    absurd (Space.over_inj π a' b' b ⟨e ▸ U.oa, U.ob⟩) (by euclid_finish)
  exact fun cψ => U.Rf.2.1 (Space.plane_unique a b c L ψ π ⟨hab, aL, bL, cL, aψ, bψ, cψ,
    Space.over_on_plane π a' a U.oa, Space.over_on_plane π b' b U.ob, U.Rf.1⟩ ▸ fψ)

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

/-- The prism, read from `b`. -/
theorem Upright.rot (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    Upright π s h b' c' a' BC CA AB b c a e f d := by
  have T := U.T
  exact ⟨by euclid_finish, U.ob, U.oc, U.oa, U.Re, U.Rf, U.Rd, U.he, U.hf, U.hd, U.se,
    U.sf, U.sd⟩
/-- The upright plane on `ab` and its rectangle. -/
theorem Upright.exists_wall (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    ∃ (σ : Space.Plane) (L : Space.Line) (a₂ b₂ d₂ e₂ : Point) (AB₂ BE₂ ED₂ DA₂ : Line),
      π.overLine AB L ∧ Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ := by
  have T := U.T
  have hab := U.ne_ab
  obtain ⟨L, oL⟩ := Space.push_line AB π
  obtain ⟨σ, hσ, hne, V⟩ := upright_plane oL
  have aL := U.oa.push_on oL (by euclid_finish)
  have bL := U.ob.push_on oL (by euclid_finish)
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
  have hda : d ≠ a := U.Rd.ne
  have heb : e ≠ b := U.Re.ne
  have hed : e ≠ d := by
    obtain ⟨D, dD, aD⟩ := Space.line_from_points d a hda
    obtain ⟨E, eE, bE⟩ := Space.line_from_points e b heb
    obtain ⟨-, -, -, hpar⟩ := Elements.Book11.proposition_6 d a e b D E π
      ⟨U.Rd, U.Re, hab, dD, aD, eE, bE⟩
    exact fun h => hpar d dD (h ▸ eE)
  have n₁ : a₂ ≠ b₂ := oa.pull_ne ob hab
  have n₂ : b₂ ≠ e₂ := (oe.pull_ne ob heb).symm
  have n₃ : e₂ ≠ d₂ := oe.pull_ne od hed
  have n₄ : d₂ ≠ a₂ := od.pull_ne oa hda
  obtain ⟨BE₂, hBE⟩ := line_from_points b₂ e₂ n₂
  obtain ⟨ED₂, hED⟩ := line_from_points e₂ d₂ n₃
  obtain ⟨DA₂, hDA⟩ := line_from_points d₂ a₂ n₄
  exact ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, hLπ, hσ, aL, bL, hne, V, oa, ob,
    od,
    oe, oAB, ⟨oa.pull_on oAB aL, ob.pull_on oAB bL, n₁⟩, ⟨hBE.1, hBE.2, n₂⟩,
    ⟨hED.1, hED.2, n₃⟩, ⟨hDA.1, hDA.2, n₄⟩⟩

variable {σ : Space.Plane} {L : Space.Line} {a₂ b₂ d₂ e₂ : Point} {AB₂ BE₂ ED₂ DA₂ : Line}

/-- The rectangle `abed`, as System E's. -/
theorem Upright.rect (U : Upright π s h a' b' c' AB BC CA a b c d e f)
    (W : Wall π σ L a b d e a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂) :
    Rect a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ := by
  have hab := U.ne_ab
  refine ⟨W.hAB, W.hBE, W.hED, W.hDA,
    fun hd => U.Rd.2.1 (Space.on_plane_of_in_plane d L π
      ⟨W.od.push_on W.oAB hd, W.hLπ⟩), ?_, ?_, ?_, ?_⟩
  · rw [← W.od.angle W.oa W.ob]
    exact U.Rd.2.2 b U.Re.1 (Ne.symm hab)
  · rw [← W.oe.angle W.ob W.oa]
    exact U.Re.2.2 a U.Rd.1 hab
  · exact pull_same_side d e L d₂ e₂ AB₂ σ π ⟨W.od, W.oe, W.oAB, W.hLπ,
      Space.same_side_trans d s e π ⟨U.sd, Space.same_side_symm e s π U.se⟩⟩
  · rw [← W.od.dist W.oa, ← W.oe.dist W.ob, U.hd, U.he]

/-- A rectangle is a quadrilateral, with its diagonals crossing. -/
theorem rectangle_quad : ∀ (a b d e : Point) (AB BE ED DA : Line),
    Rect a b d e AB BE ED DA →
    quadrilateral a b e d AB BE ED DA ∧ ∃ o : Point, between a o e ∧ between b o d := by
  rintro a b d e AB BE ED DA R
  obtain ⟨he, par, s₁, hNM⟩ := rect_sides R
  obtain ⟨hAB, hBE, hED, hDA, hd, a₁, a₂, hde, e₁⟩ := R
  exact ⟨by euclid_finish, pgram_cross a b d e AB ED DA BE (by euclid_finish)⟩

/-- Straight lines `xy`, `uv` crossing at `o`: a plane through `uv` not through `x` has
`x`, `y` on opposite sides. -/
theorem cross_opposite {x y u v o : Space.Point} {ψ : Space.Plane}
    (h₁ : Space.between x o y) (h₂ : Space.between u o v) (uψ : u.onPlane ψ)
    (vψ : v.onPlane ψ) (hx : ¬ x.onPlane ψ) : ¬ x.sameSide y ψ ∧ ¬ y.onPlane ψ := by
  have oψ := Space.between_on_plane u o v ψ ⟨h₂, uψ, vψ⟩
  refine ⟨Space.between_opposite x o y ψ ⟨h₁, oψ, hx⟩, fun yψ => hx ?_⟩
  obtain ⟨hyox, -, -, hoy, -⟩ := Space.between_symm x o y h₁
  obtain ⟨N, yN, oN⟩ := Space.line_from_points y o (Ne.symm hoy)
  exact Space.on_plane_of_in_plane x N ψ ⟨Space.between_on_line_2 y o x N ⟨hyox, yN, oN⟩,
    Space.line_in_plane y o N ψ ⟨Ne.symm hoy, yN, oN, yψ, oψ⟩⟩

/-- The upright plane `σ` on the side `ab` of an upright prism: it has the rectangle
`abed`, whose diagonals cross, and `c`, `f` are on one side of it. -/
theorem Upright.side (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    ∃ (σ : Space.Plane) (L : Space.Line), π.overLine AB L ∧ L.inPlane σ ∧ π ≠ σ ∧
      (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine L)) ∧
      a.onPlane σ ∧ b.onPlane σ ∧ d.onPlane σ ∧ e.onPlane σ ∧ ¬ c.onPlane σ ∧
      f.sameSide c σ ∧ (∃ o, Space.between a o e ∧ Space.between b o d) ∧
      ∀ ψ : Space.Plane, a.onPlane ψ → b.onPlane ψ → σ ≠ ψ → e.sameSide d ψ := by
  have T := U.T
  obtain ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, W⟩ := U.exists_wall
  have rect := U.rect W
  obtain ⟨-, o₂, h₁, h₂⟩ := rectangle_quad a₂ b₂ d₂ e₂ AB₂ BE₂ ED₂ DA₂ rect
  obtain ⟨o, oo⟩ := Space.push_point o₂ σ
  have cL : ¬ c.onLine L := fun hc => absurd (U.oc.pull_on oL hc) (by euclid_finish)
  have cσ : ¬ c.onPlane σ := fun hc => cL (on_section oL W.hL W.hne U.Rf.1 hc)
  have fs : f.sameSide c σ := ((upright_side oL W.hL W.hne W.V U.Rf (x := c)).mpr
    (Or.inr (Space.same_side_refl c σ cσ))).resolve_left fun hf => cL ((W.V f c U.Rf).mp hf)
  exact ⟨σ, L, oL, W.hL, W.hne, W.V, Space.on_plane_of_in_plane a L σ ⟨W.aL, W.hL⟩,
    Space.on_plane_of_in_plane b L σ ⟨W.bL, W.hL⟩, (W.V d a U.Rd).mpr W.aL,
    (W.V e b U.Re).mpr W.bL, cσ, fs,
    ⟨o, W.oa.push_between oo W.oe h₁, W.ob.push_between oo W.od h₂⟩,
    fun ψ aψ bψ hne => push_same_side W.oAB
      (Space.line_in_plane a b L ψ ⟨U.ne_ab, W.aL, W.bL, aψ, bψ⟩) hne W.oe W.od (by
        have := rect.2.2.2.2.2.2.2.1
        euclid_finish)⟩

/-- The upright prism on a triangle is Book 11's: the three pyramids `abcf`, `abef`,
`adef`. It is the part of space within five planes (the base, the plane of `def`, the
upright planes on the sides), and the planes through `abf` and `aef` cut it into three
parts, each within the four planes of a pyramid (`tetra`). -/
theorem Upright.volume (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    volumeOf (columnOver π s h (triangle a' b' c' AB BC CA)) =
      Space.volume a b c f + Space.volume a b e f + Space.volume a d e f := by
  have T := U.T
  obtain ⟨aT, bT, cT⟩ := mem_triangle a' b' c' AB BC CA T
  have aπ := U.Rd.1
  have bπ := U.Re.1
  have cπ := U.Rf.1
  have fπ := U.Rf.2.1
  obtain ⟨σ₁, L₁, oL₁, hL₁, n₁, V₁, a₁, b₁, d₁, e₁, c₁, fc₁, ⟨o₁, x₁, y₁⟩, sd₁⟩ := U.side
  obtain ⟨σ₂, L₂, oL₂, hL₂, n₂, V₂, b₂, c₂, e₂, f₂, a₂, da₂, -, -⟩ := U.rot.side
  obtain ⟨σ₃, L₃, oL₃, hL₃, n₃, V₃, c₃, a₃, f₃, d₃, b₃, eb₃, ⟨o₃, x₃, y₃⟩, -⟩ := U.rot.rot.side
  -- the plane of `def`
  obtain ⟨X, cX, fX⟩ := Space.line_from_points c f U.Rf.ne.symm
  obtain ⟨z, zX, hz, -⟩ := Elements.Book11.beyond_space c f c f X ⟨cX, fX, U.Rf.ne.symm,
    U.Rf.ne.symm⟩
  have hzc : z ≠ c := (Space.between_symm c f z hz).2.2.1.symm
  have Rz := RightToPlane.of_on_line f c z X π ⟨U.Rf, fX, cX, zX, hzc⟩
  obtain ⟨ψ, S⟩ := exists_slice Rz hz
  have sz : s.sameSide z π := Space.same_side_trans s f z π
    ⟨Space.same_side_symm f s π U.sf, S.k_side⟩
  have top : ∀ {x q : Space.Point}, RightToPlane x q π → x.sameSide s π →
      Space.dist x q = h → x.onPlane ψ := by
    intro x q Rx sx hx
    obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level Rx.1
    exact S.at_level q₁ψ Rq₁ hd Rx (Space.same_side_trans x s z π ⟨sx, sz⟩)
      (by rw [hx, U.hf]) ▸ q₁ψ
  have dψ := top U.Rd U.sd U.hd
  have eψ := top U.Re U.se U.he
  have aψ : ¬ a.onPlane ψ := S.P a aπ
  -- the prism within its five planes
  set P := columnOver π s h (triangle a' b' c' AB BC CA) with hP
  have eP : P = halfSpace π z ∩ halfSpace ψ c ∩ halfSpace σ₁ c ∩ halfSpace σ₂ a ∩
      halfSpace σ₃ b := by
    show columnOver π s h ((halfPlane AB c' ∩ halfPlane BC a') ∩ halfPlane CA b') = _
    rw [columnOver_inter oL₃ hL₃ n₃ V₃ U.ob, columnOver_inter oL₂ hL₂ n₂ V₂ U.oa,
      ← Set.univ_inter (halfPlane AB c'), columnOver_inter oL₁ hL₁ n₁ V₁ U.oc,
      columnOver_side sz, ← U.hf, slab_eq S]
  have conv : SConvex P := eP ▸ ((((sconvex_halfSpace _ _).inter (sconvex_halfSpace _ _)).inter
    (sconvex_halfSpace _ _)).inter (sconvex_halfSpace _ _)).inter (sconvex_halfSpace _ _)
  have sub : ∀ {p}, p ∈ P → p ∈ halfSpace π z ∧ p ∈ halfSpace ψ c ∧ p ∈ halfSpace σ₁ c ∧
      p ∈ halfSpace σ₂ a ∧ p ∈ halfSpace σ₃ b := by
    intro p hp
    rw [eP] at hp
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩
  have Pa : a ∈ P := ⟨a, ⟨a', aT, U.oa⟩, Or.inl rfl⟩
  have Pb : b ∈ P := ⟨b, ⟨b', bT, U.ob⟩, Or.inl rfl⟩
  have Pc : c ∈ P := ⟨c, ⟨c', cT, U.oc⟩, Or.inl rfl⟩
  have Pd : d ∈ P := ⟨a, ⟨a', aT, U.oa⟩, Or.inr ⟨U.Rd, U.sd, le_of_eq U.hd⟩⟩
  have Pe : e ∈ P := ⟨b, ⟨b', bT, U.ob⟩, Or.inr ⟨U.Re, U.se, le_of_eq U.he⟩⟩
  have Pf : f ∈ P := ⟨c, ⟨c', cT, U.oc⟩, Or.inr ⟨U.Rf, U.sf, le_of_eq U.hf⟩⟩
  -- the cutting planes
  obtain ⟨ψ₁, aψ₁, bψ₁, fψ₁⟩ := Space.plane_from_points a b f
  obtain ⟨ψ₂, aψ₂, eψ₂, fψ₂⟩ := Space.plane_from_points a e f
  have fσ₁ := (Space.same_side_not_on f c σ₁ fc₁).1
  have cψ₁ := U.c_off aψ₁ bψ₁ fψ₁
  obtain ⟨opp₁, dψ₁⟩ := cross_opposite x₃ y₃ aψ₁ fψ₁ cψ₁
  have ed := sd₁ ψ₁ aψ₁ bψ₁ fun h => fσ₁ (h ▸ fψ₁)
  have eψ₁ := (Space.same_side_not_on e d ψ₁ ed).1
  have bψ₂ : ¬ b.onPlane ψ₂ := fun hb => by
    obtain ⟨Y, aY, bY⟩ := Space.line_from_points a b U.ne_ab
    have eY : ¬ e.onLine Y := fun h => U.Re.2.1 (Space.on_plane_of_in_plane e Y π
      ⟨h, Space.line_in_plane a b Y π ⟨U.ne_ab, aY, bY, aπ, bπ⟩⟩)
    exact fσ₁ (Space.plane_unique a b e Y ψ₂ σ₁
      ⟨U.ne_ab, aY, bY, eY, aψ₂, hb, eψ₂, a₁, b₁, e₁⟩ ▸ fψ₂)
  obtain ⟨opp₂, dψ₂⟩ := cross_opposite y₁ x₁ aψ₂ eψ₂ bψ₂
  have hS : SBounded P := sbounded_columnOver (bounded_triangle a' b' c' AB BC CA T) π s h
  have self := fun (x : Space.Point) (δ : Space.Plane) (hx : ¬ x.onPlane δ) =>
    (Or.inr (Space.same_side_refl x δ hx) : x ∈ halfSpace δ x)
  rw [volume_cut P ψ₁ c d hS cψ₁ dψ₁ opp₁,
    volume_cut (P ∩ halfSpace ψ₁ d) ψ₂ b d (hS.mono Set.inter_subset_left) bψ₂ dψ₂ opp₂]
  have mv := fun {x y p : Space.Point} {δ : Space.Plane} (hs : x.sameSide y δ)
      (hp : p ∈ halfSpace δ y) => (halfSpace_congr hs ▸ hp : p ∈ halfSpace δ x)
  have t₁ : volumeOf (P ∩ halfSpace ψ₁ c) = Space.volume a b c f :=
    tetra aπ bπ cπ U.ne_ab fπ fψ₁ aψ₁ bψ₁ cψ₁ f₂ b₂ c₂ a₂ f₃ c₃ a₃ b₃ _
      (conv.inter (sconvex_halfSpace _ _)) ⟨Pf, Or.inl fψ₁⟩ ⟨Pa, Or.inl aψ₁⟩
      ⟨Pb, Or.inl bψ₁⟩ ⟨Pc, self c ψ₁ cψ₁⟩ fun p hp =>
      ⟨⟨⟨hp.2, (sub hp.1).2.2.2.1⟩, (sub hp.1).2.2.2.2⟩, mv S.k_side (sub hp.1).1⟩
  have t₂ : volumeOf (P ∩ halfSpace ψ₁ d ∩ halfSpace ψ₂ b) = Space.volume a b e f :=
    tetra a₁ b₁ e₁ U.ne_ab fσ₁ fψ₁ aψ₁ bψ₁ eψ₁ f₂ b₂ e₂ a₂ fψ₂ eψ₂ aψ₂ bψ₂ _
      ((conv.inter (sconvex_halfSpace _ _)).inter (sconvex_halfSpace _ _))
      ⟨⟨Pf, Or.inl fψ₁⟩, Or.inl fψ₂⟩ ⟨⟨Pa, Or.inl aψ₁⟩, Or.inl aψ₂⟩
      ⟨⟨Pb, Or.inl bψ₁⟩, self b ψ₂ bψ₂⟩ ⟨⟨Pe, Or.inr ed⟩, Or.inl eψ₂⟩ fun p hp =>
      ⟨⟨⟨mv ed hp.1.2, (sub hp.1.1).2.2.2.1⟩, hp.2⟩, mv fc₁ (sub hp.1.1).2.2.1⟩
  have t₃ : volumeOf (P ∩ halfSpace ψ₁ d ∩ halfSpace ψ₂ d) = Space.volume a d e f :=
    tetra a₁ d₁ e₁ U.Rd.ne.symm fσ₁ f₃ a₃ d₃ (Space.same_side_not_on e b σ₃ eb₃).1
      S.kψ dψ eψ aψ fψ₂ eψ₂ aψ₂ dψ₂ _
      ((conv.inter (sconvex_halfSpace _ _)).inter (sconvex_halfSpace _ _))
      ⟨⟨Pf, Or.inl fψ₁⟩, Or.inl fψ₂⟩ ⟨⟨Pa, Or.inl aψ₁⟩, Or.inl aψ₂⟩
      ⟨⟨Pd, self d ψ₁ dψ₁⟩, self d ψ₂ dψ₂⟩ ⟨⟨Pe, Or.inr ed⟩, Or.inl eψ₂⟩ fun p hp =>
      ⟨⟨⟨mv eb₃ (sub hp.1.1).2.2.2.2, mv (S.base_side aπ) (sub hp.1.1).2.1⟩, hp.2⟩,
        mv fc₁ (sub hp.1.1).2.2.1⟩
  rw [t₁, t₂, t₃]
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

/-- The pyramids with the apex `t` on the triangles of `π` are `κ` times their bases. -/
abbrev PyramidsAs (t : Space.Point) (π : Space.Plane) (κ : ℝ) : Prop :=
  ∀ (a' b' c' : Point) (L : Line) (a b c : Space.Point),
    distinctPointsOnLine b' c' L → ¬ a'.onLine L → π.over a' a → π.over b' b →
    π.over c' c → Space.volume a b c t = κ * Triangle.area △a':b':c'

/-- The pyramids with the apex `t` on the triangles of `π` are to their bases in one
ratio [Prop. 12.5]: `κ`, as a number. -/
theorem pyramid_kappa {t : Space.Point} {π : Space.Plane} (ht : ¬ t.onPlane π) :
    ∃ κ : ℝ, 0 < κ ∧ PyramidsAs t π κ := by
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
    (K : PyramidsAs t π κ) :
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
    (K : PyramidsAs t π κ)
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
        (same_side_not_on_line _ _ _ (hv.side₁ hk)) (ow 0) (ow 1) (ow 2)]
      ring
    | succ k ih =>
      intro hk
      show sfan t w (k + 1) + Space.volume _ _ _ _ = κ * (fan v (k + 1) + Triangle.area _)
      rw [ih (by omega), K (v 0) (v (k + 2)) (v (k + 3)) (L (k + 2)) (w 0) (w (k + 2))
        (w (k + 3)) (hv.2.2.1 (k + 2)) (same_side_not_on_line _ _ _ (hv.side₁ hk)) (ow 0)
        (ow (k + 2)) (ow (k + 3))]
      ring
  exact key n le_rfl

end

/-- A measure `F` of the figures of the plane, `c` times one like their areas: the
polygons of `4 · 2ᵏ` sides in the circle, `c` times, are less than it, and leave less than
any given `e` [Prop. 10.1]. -/
theorem scaled_stage {F : Set Point → ℝ} {c : ℝ} {o : Point} {α : Circle} (hc : 0 < c)
    (har : AreaLike fun R => F R / c) (ho : o.isCentre α) :
    (∀ k, c * size (polygon (gonN k) (stages ho k).v) < F (disc α)) ∧
    ∀ e, 0 < e → ∃ k, F (disc α) - c * size (polygon (gonN k) (stages ho k).v) < e := by
  refine ⟨fun k => ?_, fun e he => ?_⟩
  · have := (lt_div_iff₀ hc).mp (stage_lt har ho k)
    linarith
  · obtain ⟨k, h⟩ := exhaust_stage har ho (e / c) (div_pos he hc)
    refine ⟨k, ?_⟩
    have := mul_lt_mul_of_pos_right h hc
    rw [sub_mul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne'] at this
    linarith

/-- The pyramid on the `k`th polygon in the base of a cone is less than the cone. -/
theorem cone_stage {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (k : ℕ) (w : ℕ → Space.Point)
    (ow : ∀ i, π.over ((stages C.1 k).v i) (w i)) :
    size (pyramidOn t (gonN k) w) < volumeOf (cone t π α) := by
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa C.2.2.2.1
  rw [sfan_kappa K (Gon.inscribed (stages C.1 k).gon).1 ow]
  exact (scaled_stage hκ (areaLike_cone C.2.2.2.1 hκ K) C.1).1 k

/-- Exhaustion of the cone: there is left about the pyramid on a polygon of `4 · 2ᵏ`
sides in its base less than any given solid `e`. The pyramid on the square is more than
half the cone, those on the triangles more than half the segments of the cone, and so
on [Prop. 10.1]: `scaled_stage`, of the cones on the figures of the base. -/
theorem exhaust_cone {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, ∀ w : ℕ → Space.Point, (∀ i, π.over ((stages C.1 k).v i) (w i)) →
      volumeOf (cone t π α) - size (pyramidOn t (gonN k) w) < e := by
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa C.2.2.2.1
  obtain ⟨k, h⟩ := (scaled_stage hκ (areaLike_cone C.2.2.2.1 hκ K) C.1).2 e he
  exact ⟨k, fun w ow => by rw [sfan_kappa K (Gon.inscribed (stages C.1 k).gon).1 ow]; exact h⟩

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

section
variable {π : Space.Plane} {s : Space.Point} {h : ℝ} {a' b' c' : Point} {AB BC CA : Line}
  {a b c d e f : Space.Point}

/-- The side `abed` of an upright prism is a parallelogram [Props. 11.6, 1.33]. -/
theorem Upright.pgram (U : Upright π s h a' b' c' AB BC CA a b c d e f) :
    IsPgram a b e d := by
  obtain ⟨σ, L, a₂, b₂, d₂, e₂, AB₂, BE₂, ED₂, DA₂, oL, W⟩ := U.exists_wall
  have rect := U.rect W
  have par : ¬ AB₂.intersectsLine ED₂ := fun h' =>
    (rect_sides rect).2.2.2 (intersection_symm _ _ h')
  obtain ⟨DE, oDE⟩ := Space.push_line ED₂ σ
  have dDE := W.od.push_on oDE W.hED.2.1
  have eDE := W.oe.push_on oDE W.hED.1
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
    (K : PyramidsAs t π κ) :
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
    have hto : t ≠ o := R.ne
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

/-- The prism on the `k`th polygon in the base of a cylinder, three of the pyramid of
the same height [Prop. 12.7 corollary], is less than the cylinder. -/
theorem cylinder_stage {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (k : ℕ) (w : ℕ → Space.Point)
    (ow : ∀ i, π.over ((stages C.1 k).v i) (w i)) :
    3 * size (pyramidOn t (gonN k) w) < volumeOf (cylinder t o π α) := by
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa C.2.2.2.1
  rw [sfan_kappa K (Gon.inscribed (stages C.1 k).gon).1 ow, ← mul_assoc]
  exact (scaled_stage (by linarith) (areaLike_column C.2.2 hκ K) C.1).1 k

/-- Exhaustion of the cylinder: there is left about the prism on a polygon of `4 · 2ᵏ`
sides in its base less than any given solid `e`. -/
theorem exhaust_cylinder {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}
    (C : Cone t o π o' α) (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, ∀ w : ℕ → Space.Point, (∀ i, π.over ((stages C.1 k).v i) (w i)) →
      volumeOf (cylinder t o π α) - 3 * size (pyramidOn t (gonN k) w) < e := by
  obtain ⟨κ, hκ, K⟩ := pyramid_kappa C.2.2.2.1
  obtain ⟨k, h⟩ := (scaled_stage (by linarith) (areaLike_column C.2.2 hκ K) C.1).2 e he
  exact ⟨k, fun w ow => by
    rw [sfan_kappa K (Gon.inscribed (stages C.1 k).gon).1 ow, ← mul_assoc]; exact h⟩

/-- The polygon `v` of the plane, placed on `π`. -/
theorem exists_lift (π : Space.Plane) (v : ℕ → Point) :
    ∃ w : ℕ → Space.Point, ∀ i, π.over (v i) (w i) :=
  ⟨fun i => (Space.push_point (v i) π).choose,
    fun i => (Space.push_point (v i) π).choose_spec⟩

end Elements.Book12
