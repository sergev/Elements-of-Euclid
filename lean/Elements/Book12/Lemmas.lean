import Elements.Book10.Prop001
import Elements.Book11.Lemmas
import Elements.Book12.Axioms

/-
Book 12's lemmas: figures as sets of points. A triangle is on one side of a straight
line when its angles are; from this, what is contained in what, and how a figure is cut.
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! Triangles and half-planes -/

/-- A straight line with its ends on one side of `M`, or on `M`, has its points so. -/
theorem between_side : ∀ (a b p s : Point) (M : Line),
    (a.onLine M ∨ a.sameSide s M) ∧ (b.onLine M ∨ b.sameSide s M) ∧ between a p b →
    p.onLine M ∨ p.sameSide s M := by
  rintro a b p s M ⟨ha | ha, hb | hb, hp⟩ <;> euclid_finish

/-- A point of the side `ab` of a triangle, on `a`'s side of `BC` and on `b`'s of
`CA`, is between `a` and `b`. -/
theorem between_of_sides : ∀ (a b c p : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA ∧ p.onLine AB ∧ p.sameSide a BC ∧ p.sameSide b CA →
    between a p b := by
  euclid_intros
  euclid_apply (line_from_points c p) as CP
  by_cases h : a.sameSide b CP
  · euclid_finish
  · euclid_apply (pasch_4 a p b CP AB)
    euclid_finish

/-- A point of a triangle, not `a`, is on a straight line from `a` to the side `bc`. -/
theorem triangle_ray : ∀ (a b c p : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA ∧ (p.onLine AB ∨ p.sameSide c AB) ∧
    (p.onLine BC ∨ p.sameSide a BC) ∧ (p.onLine CA ∨ p.sameSide b CA) ∧ p ≠ a →
    ∃ y : Point, (y = b ∨ y = c ∨ between b y c) ∧ (p = y ∨ between a p y) := by
  rintro a b c p AB BC CA ⟨T, h₁ | h₁, h₂ | h₂, h₃ | h₃, hp⟩
  · exact ⟨b, Or.inl rfl, by euclid_finish⟩
  · exact ⟨b, Or.inl rfl, by euclid_finish⟩
  · exact ⟨b, Or.inl rfl, by euclid_finish⟩
  · have := between_of_sides a b c p AB BC CA (by euclid_finish)
    exact ⟨b, Or.inl rfl, Or.inr this⟩
  · exact ⟨c, Or.inr (Or.inl rfl), by euclid_finish⟩
  · have := between_of_sides b c a p BC CA AB (by euclid_finish)
    exact ⟨p, Or.inr (Or.inr this), Or.inl rfl⟩
  · have := between_of_sides a c b p CA BC AB (by euclid_finish)
    exact ⟨c, Or.inr (Or.inl rfl), Or.inr this⟩
  · euclid_apply (line_from_points a p) as AP
    euclid_apply (intersection_lines_opposing b c AP BC)
    euclid_apply (intersection_lines AP BC) as y
    have h₄ : between b y c := by euclid_finish
    have : y.sameSide b CA := by euclid_finish
    euclid_apply (line_from_points b p) as BP
    have h₅ : between a p y := by
      euclid_apply (pasch_4 a p y BP AP)
      euclid_finish
    exact ⟨y, Or.inr (Or.inr h₄), Or.inr h₅⟩

/-- A straight line equal to one with distinct ends has distinct ends. -/
theorem ne_of_seg_eq {a b c d : Point} (h : |(a─b)| = |(c─d)|) (hcd : c ≠ d) : a ≠ b := by
  rintro rfl
  have := zero_segment_onlyif a a rfl
  have := size_segment_pos.mpr hcd
  rw [size_segment] at this
  linarith

/-! Convex figures -/

/-- A figure is convex: it contains the straight line joining any two of its points. -/
def Convex (S : Set Point) : Prop := ∀ a b p, a ∈ S → b ∈ S → between a p b → p ∈ S

theorem convex_halfPlane (L : Line) (s : Point) : Convex (halfPlane L s) :=
  fun a b p ha hb hp => between_side a b p s L ⟨ha, hb, hp⟩

theorem convex_disc (α : Circle) : Convex (disc α) := by
  intro a b p ha hb hp
  simp only [disc, Set.mem_ofPred_eq] at *
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> euclid_finish

theorem Convex.inter {S T : Set Point} (hS : Convex S) (hT : Convex T) :
    Convex (S ∩ T) :=
  fun a b p ha hb hp => ⟨hS a b p ha.1 hb.1 hp, hT a b p ha.2 hb.2 hp⟩

/-- A triangle is in a convex figure that has its angles. -/
theorem triangle_subset {a b c : Point} {AB BC CA : Line} {S : Set Point}
    (T : formTriangle a b c AB BC CA) (hS : Convex S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : triangle a b c AB BC CA ⊆ S := by
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩
  by_cases hp : p = a
  · rw [hp]; exact ha
  obtain ⟨y, hy, hpy⟩ := triangle_ray a b c p AB BC CA ⟨T, h₁, h₂, h₃, hp⟩
  have hy' : y ∈ S := by
    rcases hy with rfl | rfl | hy
    · exact hb
    · exact hc
    · exact hS b c y hb hc hy
  rcases hpy with rfl | hpy
  · exact hy'
  · exact hS a y p ha hy' hpy

/-- The side of a straight line is the same, taken by any point of it. -/
theorem halfPlane_congr {L : Line} {s t : Point} (h : s.sameSide t L) :
    halfPlane L s = halfPlane L t := by
  ext p
  simp only [halfPlane, Set.mem_ofPred_eq]
  constructor <;> rintro (hp | hp)
  · exact Or.inl hp
  · exact Or.inr (by euclid_finish)
  · exact Or.inl hp
  · exact Or.inr (by euclid_finish)

/-- The half-spaces of a plane on the side of `x`, of `y`, the same side. -/
theorem halfSpace_congr {δ : Space.Plane} {x y : Space.Point} (h : x.sameSide y δ) :
    halfSpace δ x = halfSpace δ y := by
  ext p
  constructor
  · rintro (h' | h')
    · exact Or.inl h'
    · exact Or.inr (Space.same_side_trans p x y δ ⟨h', h⟩)
  · rintro (h' | h')
    · exact Or.inl h'
    · exact Or.inr (Space.same_side_trans p y x δ ⟨h', Space.same_side_symm x y δ h⟩)

/-- A point at an end of the straight line `ab`, or between, placed on a plane. -/
theorem over_seg {π : Space.Plane} {a' b' z' : Point} {a b z : Space.Point}
    (oa : π.over a' a) (ob : π.over b' b) (oz : π.over z' z) :
    (z' = a' ∨ z' = b' ∨ between a' z' b') ↔ (z = a ∨ z = b ∨ Space.between a z b) := by
  constructor
  · rintro (e | e | h)
    · exact Or.inl (Space.over_unique π z' z a ⟨oz, e ▸ oa⟩)
    · exact Or.inr (Or.inl (Space.over_unique π z' z b ⟨oz, e ▸ ob⟩))
    · exact Or.inr (Or.inr (oa.push_between oz ob h))
  · rintro (e | e | h)
    · exact Or.inl (Space.over_inj π z' a' a ⟨e ▸ oz, oa⟩)
    · exact Or.inr (Or.inl (Space.over_inj π z' b' b ⟨e ▸ oz, ob⟩))
    · exact Or.inr (Or.inr (oa.pull_between oz ob h))

/-- A point on the ray from `b` through `e`, placed on a plane. -/
theorem over_ray {π : Space.Plane} {b' d' e' : Point} {b d e : Space.Point}
    (ob : π.over b' b) (od : π.over d' d) (oe : π.over e' e) :
    (d' = e' ∨ between b' e' d' ∨ between b' d' e') ↔
      (d = e ∨ Space.between b e d ∨ Space.between b d e) := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Space.over_unique π d' d e ⟨od, h ▸ oe⟩)
    · exact Or.inr (Or.inl (ob.push_between oe od h))
    · exact Or.inr (Or.inr (ob.push_between od oe h))
  · rintro (h | h | h)
    · exact Or.inl (Space.over_inj π d' e' e ⟨h ▸ od, oe⟩)
    · exact Or.inr (Or.inl (ob.pull_between oe od h))
    · exact Or.inr (Or.inr (ob.pull_between od oe h))

/-- A straight line produced stays in the plane. -/
theorem plane_of_between : ∀ (x y z : Space.Point) (π : Space.Plane),
    Space.between x y z ∧ x.onPlane π ∧ y.onPlane π → z.onPlane π := by
  rintro x y z π ⟨h, hx, hy⟩
  obtain ⟨N, n₁, n₂⟩ := Space.line_from_points x y (by euclid_finish)
  have := Space.line_in_plane x y N π (by euclid_finish)
  euclid_finish

/-- A figure in the half-space of `a` is in that of `b`, on the same side. -/
theorem halfSpace_of_sub {X : Set Space.Point} {δ : Space.Plane} {a b : Space.Point}
    (h : X ⊆ halfSpace δ a) (hs : b.sameSide a δ) : X ⊆ halfSpace δ b := by
  rwa [halfSpace_congr hs]

/-- Points on one side of a plane are together in its half-spaces. -/
theorem halfSpace_mem {δ : Space.Plane} {p q x : Space.Point} (hs : p.sameSide q δ) :
    p ∈ halfSpace δ x ↔ q ∈ halfSpace δ x := by
  have hp := Space.same_side_not_on p q δ hs
  constructor
  · rintro (h | h)
    · exact absurd h hp.1
    · exact Or.inr (Space.same_side_trans q p x δ ⟨Space.same_side_symm p q δ hs, h⟩)
  · rintro (h | h)
    · exact absurd h hp.2
    · exact Or.inr (Space.same_side_trans p q x δ ⟨hs, h⟩)

/-! Areas -/

/-- A straight line has points on both sides. -/
theorem exists_opposite : ∀ L : Line, ∃ s t : Point, s.opposingSides t L := by
  intro L
  euclid_apply (line_nonempty L) as a
  euclid_apply (exists_distincts_points_on_line L a) as b
  euclid_apply (Elements.Book1.proposition_1 a b L) as s
  euclid_apply (exists_point_opposite L s) as t
  exact ⟨s, t, by euclid_finish⟩

/-- What Book 12 takes of the area of a figure: the three axioms. The solids on the
figures of a plane, the cones and the upright solids of one height, have them too, so
what is shown of the circle and its polygons is shown of the cone and the cylinder. -/
structure AreaLike (ar : Set Point → ℝ) : Prop where
  mono : ∀ (S T : Set Point), Bounded T → S ⊆ T → ar S ≤ ar T
  cut : ∀ (S : Set Point) (L : Line) (s t : Point), Bounded S → s.opposingSides t L →
    ar S = ar (S ∩ halfPlane L s) + ar (S ∩ halfPlane L t)
  tri : ∀ (a b c : Point) (AB BC CA : Line), formTriangle a b c AB BC CA →
    ar (triangle a b c AB BC CA) = Triangle.area △a:b:c

/-- The area of a figure is so, by the axioms. -/
theorem areaLike : AreaLike areaOf := ⟨area_mono, area_cut, area_triangle⟩

variable {ar : Set Point → ℝ}

theorem bounded_disc {α : Circle} {o : Point} (ho : o.isCentre α) : Bounded (disc α) :=
  ⟨α, o, ho, subset_rfl⟩

theorem Bounded.mono {S T : Set Point} (hT : Bounded T) (h : S ⊆ T) : Bounded S :=
  let ⟨α, o, ho, hα⟩ := hT
  ⟨α, o, ho, h.trans hα⟩

/-- A figure on a straight line has no area: cut by the line, it is twice itself. -/
theorem area_on_line (har : AreaLike ar) (S : Set Point) (L : Line) (hS : Bounded S)
    (h : ∀ p ∈ S, p.onLine L) : ar S = 0 := by
  obtain ⟨s, t, hst⟩ := exists_opposite L
  have h₁ := har.cut S L s t hS hst
  have e : ∀ u, S ∩ halfPlane L u = S := fun u =>
    Set.inter_eq_left.mpr fun p hp => Or.inl (h p hp)
  rw [e, e] at h₁
  linarith

/-- An area is not negative. -/
theorem area_nonneg (har : AreaLike ar) (S : Set Point) (hS : Bounded S) : 0 ≤ ar S := by
  obtain ⟨a, -⟩ := arbitrary_point
  obtain ⟨b, hab⟩ := distinct_points a
  obtain ⟨L, -⟩ := line_from_points a b hab
  have h₀ : ar ∅ = 0 :=
    area_on_line har ∅ L (hS.mono (Set.empty_subset _)) (fun p hp => hp.elim)
  have := har.mono ∅ S hS (Set.empty_subset _)
  linarith

/-- A triangle is bounded. -/
theorem bounded_triangle : ∀ (a b c : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA → Bounded (triangle a b c AB BC CA) := by
  intro a b c AB BC CA T
  obtain ⟨e, he⟩ := extend_point_longer AB a b (a─c) (by euclid_finish)
  obtain ⟨α, hα⟩ := circle_from_points a e (by euclid_finish)
  have h₁ : a.insideCircle α := by euclid_finish
  have h₂ : b.insideCircle α := by
    euclid_apply (between_if a b e)
    euclid_apply (point_in_circle_if a e b α)
    euclid_finish
  have h₃ : c.insideCircle α := by
    euclid_apply (between_if a b e)
    euclid_apply (point_in_circle_if a e c α)
    euclid_finish
  exact ⟨α, a, hα.1,
    triangle_subset T (convex_disc α) (Or.inl h₁) (Or.inl h₂) (Or.inl h₃)⟩

/-- A circle is on the side of its centre from a straight line touching it. -/
theorem disc_subset_tangent : ∀ (a o : Point) (L : Line) (α : Circle),
    L.touchesCircleAt α a ∧ o.isCentre α → disc α ⊆ halfPlane L o := by
  rintro a o L α ⟨hL, ho⟩ p (hp | hp)
  · by_cases h : p.sameSide o L
    · exact Or.inr h
    · exfalso
      have : ¬ p.onLine L := by
        intro h'
        euclid_apply (intersection_circle_line_2 p α L)
        euclid_finish
      euclid_apply (intersection_circle_line_1 p o α L)
      euclid_finish
  · by_cases h : p = a
    · exact Or.inl (by euclid_finish)
    · have := Elements.Book4.centre_same_side_of_touches a p o L α ⟨hL, ho, hp, h⟩
      exact Or.inr (by euclid_finish)

/-- The segments of a circle on two chords `ab`, `bc` are apart: what the circle has
beyond `bc` is on `c`'s side of `ab`. -/
theorem segment_apart : ∀ (a b c p : Point) (AB BC CA : Line) (α : Circle),
    formTriangle a b c AB BC CA ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧
    (p.insideCircle α ∨ p.onCircle α) ∧ ¬ p.sameSide a BC →
    p.onLine AB ∨ p.sameSide c AB := by
  rintro a b c p AB BC CA α ⟨T, ha, hb, hc, hp, hpa⟩
  by_contra hcon
  have h₁ : ¬ p.onLine AB := fun h => hcon (Or.inl h)
  have h₂ : ¬ p.sameSide c AB := fun h => hcon (Or.inr h)
  by_cases h₃ : p.onLine BC
  · have : between p b c := by
      euclid_apply (pasch_4 p b c AB BC)
      euclid_finish
    rcases hp with hp | hp <;>
    · euclid_apply (circle_points_between p c b α)
      euclid_finish
  · euclid_apply (line_from_points p a) as PA
    euclid_apply (intersection_lines_opposing p a BC PA)
    euclid_apply (intersection_lines BC PA) as x
    have h₄ : between p x a := by
      euclid_apply (pasch_4 p x a BC PA)
      euclid_finish
    have h₅ : x.insideCircle α := by
      rcases hp with hp | hp <;>
      · euclid_apply (circle_points_between p a x α)
        euclid_finish
    have h₆ : x ≠ b := by euclid_finish
    have h₇ : between x b c := by
      euclid_apply (pasch_4 x b c AB BC)
      euclid_finish
    euclid_apply (circle_points_between x c b α)
    euclid_finish
/-- A quadrilateral is in a convex figure that has its angles. -/
theorem quadrangle_subset : ∀ (a b c d : Point) (AB BC CD DA : Line) (S : Set Point),
    quadrilateral a b c d AB BC CD DA → Convex S → a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    quadrangle a b c d AB BC CD DA ⊆ S := by
  rintro a b c d AB BC CD DA S Q hS ha hb hc hd p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  by_cases h : p.onLine AC ∨ p.sameSide b AC
  · refine triangle_subset (AB := AB) (BC := BC) (CA := AC) (by euclid_finish) hS ha hb hc
      ⟨⟨h₁, ?_⟩, h⟩
    rw [← halfPlane_congr (L := BC) (s := d) (t := a) (by euclid_finish)]
    exact h₂
  · refine triangle_subset (a := a) (b := c) (c := d) (AB := AC) (BC := CD) (CA := DA)
      (by euclid_finish) hS ha hc hd ⟨⟨?_, h₃⟩, ?_⟩
    · have : ¬ p.onLine AC := fun h' => h (Or.inl h')
      have : ¬ p.sameSide b AC := fun h' => h (Or.inr h')
      exact Or.inr (by euclid_finish)
    · rw [← halfPlane_congr (L := DA) (s := b) (t := c) (by euclid_finish)]
      exact h₄

/-- A quadrilateral cut by its diagonal `ac` is the triangles `abc`, `acd`. -/
theorem quadrangle_inter : ∀ (a b c d : Point) (AB BC CD DA AC : Line),
    quadrilateral a b c d AB BC CD DA → distinctPointsOnLine a c AC →
    b.opposingSides d AC ∧ formTriangle a b c AB BC AC ∧ formTriangle a c d AC CD DA ∧
    quadrangle a b c d AB BC CD DA ∩ halfPlane AC b = triangle a b c AB BC AC ∧
    quadrangle a b c d AB BC CD DA ∩ halfPlane AC d = triangle a c d AC CD DA := by
  intro a b c d AB BC CD DA AC Q hAC
  have hbd : b.opposingSides d AC := by euclid_finish
  have T₁ : formTriangle a b c AB BC AC := by euclid_finish
  have T₂ : formTriangle a c d AC CD DA := by euclid_finish
  refine ⟨hbd, T₁, T₂, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro p ⟨⟨⟨⟨h₁, h₂⟩, -⟩, -⟩, h⟩
      refine ⟨⟨h₁, ?_⟩, h⟩
      rw [← halfPlane_congr (L := BC) (s := d) (t := a) (by euclid_finish)]
      exact h₂
    · intro p hp
      have h₃ := triangle_subset T₁ (convex_halfPlane CD a)
        (Or.inr (by euclid_finish)) (Or.inr (by euclid_finish))
        (Or.inl (by euclid_finish)) hp
      have h₄ := triangle_subset T₁ (convex_halfPlane DA b)
        (Or.inl (by euclid_finish)) (Or.inr (by euclid_finish))
        (Or.inr (by euclid_finish)) hp
      obtain ⟨⟨h₁, h₂⟩, h⟩ := hp
      rw [← halfPlane_congr (L := BC) (s := d) (t := a) (by euclid_finish)] at h₂
      exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h⟩
  · apply Set.Subset.antisymm
    · rintro p ⟨⟨⟨-, h₃⟩, h₄⟩, h⟩
      refine ⟨⟨h, h₃⟩, ?_⟩
      rw [← halfPlane_congr (L := DA) (s := b) (t := c) (by euclid_finish)]
      exact h₄
    · intro p hp
      have h₁ := triangle_subset T₂ (convex_halfPlane AB c)
        (Or.inl (by euclid_finish)) (Or.inr (by euclid_finish))
        (Or.inr (by euclid_finish)) hp
      have h₂ := triangle_subset T₂ (convex_halfPlane BC d)
        (Or.inr (by euclid_finish)) (Or.inl (by euclid_finish))
        (Or.inr (by euclid_finish)) hp
      obtain ⟨⟨h, h₃⟩, h₄⟩ := hp
      rw [← halfPlane_congr (L := DA) (s := b) (t := c) (by euclid_finish)] at h₄
      exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h⟩

/-- The area of a quadrilateral is the two triangles on its diameter [C.N. 2]. -/
theorem area_quadrangle (har : AreaLike ar) : ∀ (a b c d : Point) (AB BC CD DA : Line),
    quadrilateral a b c d AB BC CD DA → Bounded (quadrangle a b c d AB BC CD DA) →
    ar (quadrangle a b c d AB BC CD DA) = size (□a:b:c:d) := by
  intro a b c d AB BC CD DA Q hQ
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨hbd, T₁, T₂, e₁, e₂⟩ := quadrangle_inter a b c d AB BC CD DA AC Q
    ⟨hAC.1, hAC.2, by euclid_finish⟩
  rw [har.cut _ AC b d hQ hbd, e₁, e₂, har.tri _ _ _ _ _ _ T₁,
    har.tri _ _ _ _ _ _ T₂, size_quadrilateral]

/-! The circle and its segments -/

/-- The segments on opposite sides `ab`, `cd` of a quadrilateral in a circle are apart:
what the circle has beyond `cd` is on `c`'s side of `ab`. -/
theorem segment_apart_opposite : ∀ (a b c d p : Point) (AB BC CD DA : Line) (α : Circle),
    quadrilateral a b c d AB BC CD DA ∧ inscribedQuadrilateral a b c d α ∧
    (p.insideCircle α ∨ p.onCircle α) ∧ ¬ p.sameSide a CD →
    p.onLine AB ∨ p.sameSide c AB := by
  rintro a b c d p AB BC CD DA α ⟨Q, I, hp, hpa⟩
  by_contra hcon
  have h₁ : ¬ p.onLine AB := fun h => hcon (Or.inl h)
  have h₂ : ¬ p.sameSide c AB := fun h => hcon (Or.inr h)
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points b d (by euclid_finish)
  have k₁ := segment_apart c a b p AC AB BC α ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hp, h₂⟩
  have k₂ := segment_apart a c d p AC CD DA α ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hp, hpa⟩
  have k₃ := segment_apart d b a p BD AB DA α ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hp, by euclid_finish⟩
  have k₄ := segment_apart b d c p BD CD BC α ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hp, by euclid_finish⟩
  have h₃ : p.onLine AC := by
    rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;> euclid_finish
  have h₄ : p.onLine BD := by
    rcases k₃ with k₃ | k₃ <;> rcases k₄ with k₄ | k₄ <;> euclid_finish
  euclid_finish

/-- A figure in a circle, cut by a chord, is what is left and the segment, when it has
the segment. -/
theorem area_cut_segment (har : AreaLike ar)
    {X : Set Point} {α : Circle} {L : Line} {c s o : Point} (ho : o.isCentre α)
    (hX : X ⊆ disc α) (hcs : c.opposingSides s L) (h : segment α L s ⊆ X) :
    ar X = ar (X ∩ halfPlane L c) + ar (segment α L s) := by
  have e : X ∩ halfPlane L s = segment α L s :=
    Set.Subset.antisymm (fun p hp => ⟨hX hp.1, hp.2⟩) fun p hp => ⟨h hp, hp.2⟩
  rw [har.cut X L c s ((bounded_disc ho).mono hX) hcs, e]

/-- What is on the side of `s` of `L`, or on `L`, is not on the other side. -/
theorem not_sameSide_of_mem {L : Line} {p s t : Point} (h : p ∈ halfPlane L s)
    (hst : t.opposingSides s L) : ¬ p.sameSide t L := by
  rcases h with h | h <;> euclid_finish

/-- A circle is the quadrilateral inscribed in it and the four segments on its sides
[C.N. 2]: `s₁`, …, `s₄` are beyond `ab`, `bc`, `cd`, `da`. -/
theorem disc_quadrilateral (har : AreaLike ar) :
    ∀ (o a b c d s₁ s₂ s₃ s₄ : Point) (AB BC CD DA : Line) (α : Circle),
    o.isCentre α ∧ quadrilateral a b c d AB BC CD DA ∧ inscribedQuadrilateral a b c d α ∧
    c.opposingSides s₁ AB ∧ d.opposingSides s₂ BC ∧ a.opposingSides s₃ CD ∧
    b.opposingSides s₄ DA →
    ar (disc α) = size (□a:b:c:d) + ar (segment α AB s₁) +
      ar (segment α BC s₂) + ar (segment α CD s₃) + ar (segment α DA s₄) := by
  rintro o a b c d s₁ s₂ s₃ s₄ AB BC CD DA α ⟨ho, Q, I, o₁, o₂, o₃, o₄⟩
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points b d (by euclid_finish)
  have ha : a ∈ disc α := Or.inr I.1
  have hb : b ∈ disc α := Or.inr I.2.1
  have hc : c ∈ disc α := Or.inr I.2.2.1
  have hd : d ∈ disc α := Or.inr I.2.2.2
  -- the segments are apart
  have t₂₁ : segment α BC s₂ ⊆ halfPlane AB c := fun p hp =>
    segment_apart a b c p AB BC AC α ⟨by euclid_finish, I.1, I.2.1, I.2.2.1, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have t₃₂ : segment α CD s₃ ⊆ halfPlane BC d := fun p hp =>
    segment_apart b c d p BC CD BD α ⟨by euclid_finish, I.2.1, I.2.2.1, I.2.2.2, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have t₃₁ : segment α CD s₃ ⊆ halfPlane AB c := fun p hp =>
    segment_apart_opposite a b c d p AB BC CD DA α ⟨Q, I, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have t₄₃ : segment α DA s₄ ⊆ halfPlane CD a := fun p hp =>
    segment_apart c d a p CD DA AC α ⟨by euclid_finish, I.2.2.1, I.2.2.2, I.1, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have t₄₂ : segment α DA s₄ ⊆ halfPlane BC d := fun p hp =>
    segment_apart_opposite b c d a p BC CD DA AB α ⟨by euclid_finish,
      ⟨I.2.1, I.2.2.1, I.2.2.2, I.1⟩, hp.1, not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have t₄₁ : segment α DA s₄ ⊆ halfPlane AB c := fun p hp => by
    have := segment_apart b a d p AB DA BD α ⟨by euclid_finish, I.2.1, I.1, I.2.2.2, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
    rw [halfPlane_congr (L := AB) (s := c) (t := d) (by euclid_finish)]
    exact this
  have sd : ∀ (L : Line) (s : Point), segment α L s ⊆ disc α := fun L s p hp => hp.1
  -- cut the circle by the four sides
  have c₁ := area_cut_segment har ho (X := disc α) subset_rfl o₁ (sd AB s₁)
  have c₂ := area_cut_segment har ho (X := disc α ∩ halfPlane AB c)
    Set.inter_subset_left o₂
    (fun p hp => ⟨hp.1, t₂₁ hp⟩)
  have c₃ := area_cut_segment har ho (X := disc α ∩ halfPlane AB c ∩ halfPlane BC d)
    (fun p hp => hp.1.1) o₃ (fun p hp => ⟨⟨hp.1, t₃₁ hp⟩, t₃₂ hp⟩)
  have c₄ := area_cut_segment har ho
    (X := disc α ∩ halfPlane AB c ∩ halfPlane BC d ∩ halfPlane CD a)
    (fun p hp => hp.1.1.1) o₄ (fun p hp => ⟨⟨⟨hp.1, t₄₁ hp⟩, t₄₂ hp⟩, t₄₃ hp⟩)
  -- what is left is the quadrilateral
  have hq : quadrangle a b c d AB BC CD DA ⊆ disc α :=
    quadrangle_subset a b c d AB BC CD DA _ Q (convex_disc α) ha hb hc hd
  have e : disc α ∩ halfPlane AB c ∩ halfPlane BC d ∩ halfPlane CD a ∩ halfPlane DA b =
      quadrangle a b c d AB BC CD DA :=
    Set.Subset.antisymm (fun p hp => ⟨⟨⟨hp.1.1.1.2, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩)
      fun p hp => ⟨⟨⟨⟨hq hp, hp.1.1.1⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩
  rw [e, area_quadrangle har a b c d AB BC CD DA Q ((bounded_disc ho).mono hq)] at c₄
  linarith

/-- A triangle is convex. -/
theorem convex_triangle (a b c : Point) (AB BC CA : Line) :
    Convex (triangle a b c AB BC CA) :=
  ((convex_halfPlane AB c).inter (convex_halfPlane BC a)).inter (convex_halfPlane CA b)

/-- A triangle has its angles. -/
theorem mem_triangle : ∀ (a b c : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA → a ∈ triangle a b c AB BC CA ∧
      b ∈ triangle a b c AB BC CA ∧ c ∈ triangle a b c AB BC CA := by
  intro a b c AB BC CA T
  exact ⟨⟨⟨Or.inl (by euclid_finish), Or.inr (by euclid_finish)⟩,
      Or.inl (by euclid_finish)⟩,
    ⟨⟨Or.inl (by euclid_finish), Or.inl (by euclid_finish)⟩, Or.inr (by euclid_finish)⟩,
    ⟨⟨Or.inr (by euclid_finish), Or.inl (by euclid_finish)⟩, Or.inl (by euclid_finish)⟩⟩

/-- A triangle has an area. -/
theorem area_triangle_pos : ∀ (a b c : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA → 0 < Triangle.area △a:b:c := by
  intro a b c AB BC CA T
  exact size_triangle_pos (L := AB) (by euclid_finish) (by euclid_finish)

/-- The whole is greater than the part [C.N. 5]: a figure `S` in `T` is less than `T`,
when a straight line `M` has `S` on one side and a triangle of `T` on the other. -/
theorem area_lt_of_corner (har : AreaLike ar)
    {S T : Set Point} {M : Line} {u v x y z : Point}
    {XY YZ ZX : Line} (hT : Bounded T) (hST : S ⊆ T) (huv : u.opposingSides v M)
    (hS : S ⊆ halfPlane M u) (D : formTriangle x y z XY YZ ZX)
    (hD : triangle x y z XY YZ ZX ⊆ T ∩ halfPlane M v) : ar S < ar T := by
  have h₁ := har.cut T M u v hT huv
  have h₂ := har.mono S (T ∩ halfPlane M u) (hT.mono Set.inter_subset_left)
    fun p hp => ⟨hST hp, hS hp⟩
  have h₃ := har.mono _ (T ∩ halfPlane M v) (hT.mono Set.inter_subset_left) hD
  rw [har.tri x y z XY YZ ZX D] at h₃
  have := area_triangle_pos x y z XY YZ ZX D
  linarith

/-- The segment of a circle on `ab` is in the triangle made by `ab` and the straight
lines touching the circle at `a`, `b`, which meet at `f`, and is less: the straight line
touching the circle between `o` and `f` cuts off a triangle at `f`. -/
theorem segment_lt_corner (har : AreaLike ar) :
    ∀ (a b f o : Point) (AB TA TB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    TA.touchesCircleAt α a ∧ TB.touchesCircleAt α b ∧ f.onLine TA ∧ f.onLine TB ∧
    ¬ f.onLine AB →
    ar (segment α AB f) < Triangle.area △a:b:f := by
  rintro a b f o AB TA TB α ⟨ho, ha, hb, hAB, hTA, hTB, fA, fB, hf⟩
  have T : formTriangle a b f AB TB TA := by euclid_finish
  have h₁ := Elements.Book4.centre_same_side_of_touches a b o TA α
    ⟨hTA, ho, hb, by euclid_finish⟩
  have h₂ := Elements.Book4.centre_same_side_of_touches b a o TB α
    ⟨hTB, ho, ha, by euclid_finish⟩
  have s₁ := disc_subset_tangent a o TA α ⟨hTA, ho⟩
  have s₂ := disc_subset_tangent b o TB α ⟨hTB, ho⟩
  rw [halfPlane_congr h₁] at s₁
  rw [halfPlane_congr h₂] at s₂
  -- the straight line touching the circle at `m`, between `o` and `f`
  have hfo := outside_of_touches a f TA α ⟨hTA, fA, by euclid_finish⟩
  obtain ⟨OF, hOF⟩ := line_from_points o f (by euclid_finish)
  obtain ⟨m, hm⟩ := intersection_circle_line_between_points α OF o f (by euclid_finish)
  obtain ⟨TM, hTM⟩ := Elements.Book4.exists_tangent m o α (by euclid_finish)
  have hoM : ¬ o.onLine TM := by euclid_finish
  have hof : o.opposingSides f TM := by euclid_finish
  have ham : a ≠ m := by euclid_finish
  have hbm : b ≠ m := by euclid_finish
  have k₁ := Elements.Book4.centre_same_side_of_touches m a o TM α
    ⟨by euclid_finish, ho, ha, ham⟩
  have k₂ := Elements.Book4.centre_same_side_of_touches m b o TM α
    ⟨by euclid_finish, ho, hb, hbm⟩
  -- it cuts `af` at `x` and `bf` at `y`
  obtain ⟨x, hx₀⟩ := intersection_lines TM TA (by
    euclid_apply (intersection_lines_opposing a f TM TA)
    euclid_finish)
  obtain ⟨y, hy₀⟩ := intersection_lines TM TB (by
    euclid_apply (intersection_lines_opposing b f TM TB)
    euclid_finish)
  have hx : between a x f := by
    euclid_apply (pasch_4 a x f TM TA)
    euclid_finish
  have hy : between b y f := by
    euclid_apply (pasch_4 b y f TM TB)
    euclid_finish
  have D : formTriangle y f x TB TA TM := by euclid_finish
  have hT := bounded_triangle a b f AB TB TA T
  have cT := convex_triangle a b f AB TB TA
  obtain ⟨va, vb, vf⟩ := mem_triangle a b f AB TB TA T
  have := area_lt_of_corner har (S := segment α AB f) hT
    (fun p hp => ⟨⟨hp.2, s₂ hp.1⟩, s₁ hp.1⟩) hof
    (fun p hp => disc_subset_tangent m o TM α ⟨by euclid_finish, ho⟩ hp.1) D
    (fun p hp => ⟨triangle_subset D cT (cT b f y vb vf hy) vf (cT a f x va vf hx) hp,
      hp.2⟩)
  rwa [har.tri a b f AB TB TA T] at this

/-- The segment on a side `ab` of the square inscribed in a circle is less than
the triangle `oab` at the centre: the straight lines touching the circle at `a`, `b`
make with the radii a square [Prop. 4.7]. -/
theorem segment_lt_quarter (har : AreaLike ar) :
    ∀ (a b o s : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    ∠ a:o:b = ∟ ∧ s.opposingSides o AB →
    ar (segment α AB s) < Triangle.area △o:a:b := by
  rintro a b o s AB α ⟨ho, ha, hb, hAB, hr, hs⟩
  euclid_apply (line_from_points o a) as OA
  euclid_apply (line_from_points o b) as OB
  have hb' : ¬ b.onLine OA := by
    euclid_apply (Elements.Book4.not_on_line_of_right_angle b o a OA)
    euclid_finish
  euclid_apply (Elements.Book4.exists_tangent a o α) as TA
  euclid_apply (Elements.Book4.exists_tangent b o α) as TB
  euclid_apply (Elements.Book4.tangents_meet a b o TA TB AB OA OB α) as f
  have r₁ := Elements.Book3.proposition_18 a f o TA α (by euclid_finish)
  have r₂ := Elements.Book3.proposition_18 b f o TB α (by euclid_finish)
  have h₁ := Elements.Book4.proposition_7_lemma a b o f OA OB TA TB (by euclid_finish)
  have h₂ : Triangle.area △a:b:f = Triangle.area △o:a:b := by
    euclid_apply (Elements.Book1.proposition_4 f a b o b a TA AB TB OB AB OA)
    euclid_finish
  have h₃ := segment_lt_corner har a b f o AB TA TB α (by euclid_finish)
  have e : segment α AB s = segment α AB f := by
    unfold segment
    rw [halfPlane_congr (L := AB) (s := s) (t := f) (by euclid_finish)]
  rw [e]
  linarith

/-- The square inscribed in a circle, on two diameters `ac`, `bd` at right angles [Prop.
4.6], is greater than half the circle: each segment is less than the triangle at the
centre on its side. -/
theorem square_gt_half (har : AreaLike ar) :
    ∀ (a b c d o : Point) (AB BC CD DA : Line) (α : Circle),
    o.isCentre α ∧ inscribedQuadrilateral a b c d α ∧ between a o c ∧ between b o d ∧
    ∠ a:o:b = ∟ ∧ distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧
    distinctPointsOnLine c d CD ∧ distinctPointsOnLine d a DA →
    quadrilateral a b c d AB BC CD DA ∧
    ar (disc α) < size (□a:b:c:d) + size (□a:b:c:d) := by
  rintro a b c d o AB BC CD DA α ⟨ho, I, hac, hbd, hr, hAB, hBC, hCD, hDA⟩
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points b d (by euclid_finish)
  have hb : ¬ b.onLine AC := by
    euclid_apply (Elements.Book4.not_on_line_of_right_angle b o a AC)
    euclid_finish
  have Q : quadrilateral a b c d AB BC CD DA := by euclid_finish
  have r₁ : ∠ b:o:c = ∟ ∧ ∠ c:o:d = ∟ ∧ ∠ d:o:a = ∟ := by
    euclid_apply (Elements.Book1.proposition_13 b o a c BD AC)
    euclid_apply (Elements.Book1.proposition_13 c o b d AC BD)
    euclid_apply (Elements.Book1.proposition_13 a o b d AC BD)
    euclid_finish
  obtain ⟨s₁, h₁⟩ := exists_point_opposite AB o (by euclid_finish)
  obtain ⟨s₂, h₂⟩ := exists_point_opposite BC o (by euclid_finish)
  obtain ⟨s₃, h₃⟩ := exists_point_opposite CD o (by euclid_finish)
  obtain ⟨s₄, h₄⟩ := exists_point_opposite DA o (by euclid_finish)
  have k := disc_quadrilateral har o a b c d s₁ s₂ s₃ s₄ AB BC CD DA α
    ⟨ho, Q, I, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  have k₁ := segment_lt_quarter har a b o s₁ AB α ⟨ho, I.1, I.2.1, hAB, hr, h₁⟩
  have k₂ := segment_lt_quarter har b c o s₂ BC α ⟨ho, I.2.1, I.2.2.1, hBC, r₁.1, h₂⟩
  have k₃ := segment_lt_quarter har c d o s₃ CD α ⟨ho, I.2.2.1, I.2.2.2, hCD, r₁.2.1, h₃⟩
  have k₄ := segment_lt_quarter har d a o s₄ DA α ⟨ho, I.2.2.2, I.1, hDA, r₁.2.2, h₄⟩
  have e : size (□a:b:c:d) = Triangle.area △o:a:b + Triangle.area △o:b:c +
      Triangle.area △o:c:d + Triangle.area △o:d:a := by
    rw [size_quadrilateral]
    euclid_apply (sum_areas_if a c o b AC)
    euclid_apply (sum_areas_if a c o d AC)
    euclid_finish
  exact ⟨Q, by linarith⟩

/-- Straight lines at right angles to one straight line, at `x` and at `y`, do not meet
[Prop. 1.17]. -/
theorem parallel_of_right : ∀ (x y p q : Point) (N L M : Line),
    distinctPointsOnLine x y N ∧ distinctPointsOnLine x p L ∧ distinctPointsOnLine y q M ∧
    ∠ p:x:y = ∟ ∧ ∠ q:y:x = ∟ → ¬ L.intersectsLine M := by
  rintro x y p q N L M ⟨hN, hL, hM, r₁, r₂⟩ h
  obtain ⟨z, hz⟩ := intersection_lines L M h
  have hp : ¬ p.onLine N := by
    euclid_apply (Elements.Book4.not_on_line_of_right_angle p x y N)
    euclid_finish
  have hq : ¬ q.onLine N := by
    euclid_apply (Elements.Book4.not_on_line_of_right_angle q y x N)
    euclid_finish
  have hzx : z ≠ x := by euclid_finish
  have hzy : z ≠ y := by euclid_finish
  have k₁ : ∠ z:x:y = ∟ := by
    euclid_apply (right_angle_on_lines p x y z y L N)
    euclid_finish
  have k₂ : ∠ z:y:x = ∟ := by
    euclid_apply (right_angle_on_lines q y x z x M N)
    euclid_finish
  have := Elements.Book1.proposition_17 z x y L N M (by euclid_finish)
  euclid_finish

/-- The straight line from the centre to the middle `m` of the circumference on `ab`
cuts `ab` in half at `n`, at right angles [Props. 1.8, 3.3]. -/
theorem chord_middle : ∀ (a b m o : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧
    distinctPointsOnLine a b AB ∧ |(a─m)| = |(m─b)| ∧ m.opposingSides o AB →
    ∃ (n : Point) (OM : Line), between a n b ∧ between o n m ∧
      distinctPointsOnLine o m OM ∧ ∠ a:n:m = ∟ ∧ ∠ b:n:m = ∟ := by
  rintro a b m o AB α ⟨ho, ha, hb, hm, hAB, hmid, hopp⟩
  obtain ⟨n, hn⟩ := Elements.Book1.proposition_10 a b AB hAB
  obtain ⟨OM, hOM⟩ := line_from_points o m (by euclid_finish)
  obtain ⟨NM, hNM⟩ := line_from_points n m (by euclid_finish)
  obtain ⟨AM, hAM⟩ := line_from_points a m (by euclid_finish)
  obtain ⟨BM, hBM⟩ := line_from_points b m (by euclid_finish)
  have r₁ := Elements.Book3.proposition_3 a b o n AB α (by euclid_finish)
  have r₂ : ∠ a:n:m = ∟ := by
    have := Elements.Book1.proposition_8 n a m n b m AB AM NM AB BM NM (by euclid_finish)
    euclid_apply (perpendicular_if a b n m AB)
    euclid_finish
  have r₃ : ∠ b:n:m = ∟ := by
    euclid_apply (perpendicular_onlyif a b n m AB)
    euclid_finish
  have h₁ : between o n m := by
    obtain ⟨ON, hON⟩ := line_from_points o n (by euclid_finish)
    euclid_apply (Elements.Book1.proposition_14 a n o m AB ON NM)
    euclid_finish
  exact ⟨n, OM, hn.1, h₁, by euclid_finish, r₂, r₃⟩

/-- The figure for the segment on `ab` with `m` the middle of its circumference: the
parallelogram `a b b' a'` on `ab`, its side `a'b'` touching the circle at `m` and the
others at right angles to `ab`, through the ends `d`, `e` of the diameters from `b`, `a`
[Prop. 3.31]. -/
theorem segment_frame : ∀ (a b m o : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧
    distinctPointsOnLine a b AB ∧ |(a─m)| = |(m─b)| ∧ m.opposingSides o AB →
    ∃ (a' b' d e : Point) (P Q TM BD AE : Line),
      formParallelogram a' b' a b TM AB P Q ∧ TM.touchesCircleAt α m ∧
      m.onLine TM ∧ between a' m b' ∧ between b' b e ∧
      formTriangle d a b P AB BD ∧ formTriangle e b a Q AB AE ∧ d.onCircle α ∧
      e.onCircle α ∧ d.sameSide o AB ∧ e.sameSide o AB := by
  rintro a b m o AB α ⟨ho, ha, hb, hm, hAB, hmid, hopp⟩
  obtain ⟨n, OM, hn, hnm, hOM, r₁, r₂⟩ := chord_middle a b m o AB α
    ⟨ho, ha, hb, hm, hAB, hmid, hopp⟩
  obtain ⟨AE, hAE⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points o b (by euclid_finish)
  obtain ⟨e, he⟩ := intersection_circle_line_extending_points α AE o a (by euclid_finish)
  obtain ⟨d, hd⟩ := intersection_circle_line_extending_points α BD o b (by euclid_finish)
  have hd' : d.sameSide o AB ∧ e.sameSide o AB := by euclid_finish
  obtain ⟨P, hP⟩ := line_from_points a d (by euclid_finish)
  obtain ⟨Q, hQ⟩ := line_from_points b e (by euclid_finish)
  -- right angles at `a` and `b` [Prop. 3.31]
  have ra := Elements.Book3.proposition_31 a b d o BD α (by euclid_finish)
  have rb := Elements.Book3.proposition_31 b a e o AE α (by euclid_finish)
  obtain ⟨TM, hTM⟩ := Elements.Book4.exists_tangent m o α ⟨ho, hm⟩
  obtain ⟨t, ht⟩ := exists_distincts_points_on_line TM m
  have rm := Elements.Book3.proposition_18 m t o TM α (by euclid_finish)
  have hnOM : n.onLine OM := by euclid_finish
  -- the parallels
  have p₁ : ¬ AB.intersectsLine TM := by
    apply parallel_of_right n m a t OM AB TM
    refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, r₁, ?_⟩
    euclid_apply (right_angle_on_lines o m t n t OM TM)
    euclid_finish
  have p₂ : ¬ P.intersectsLine OM := by
    apply parallel_of_right a n d m AB P OM
    refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, ?_, ?_⟩
    · euclid_apply (right_angle_on_lines b a d n d AB P)
      euclid_finish
    · euclid_apply (right_angle_on_lines a n m a m AB OM)
      euclid_finish
  have p₃ : ¬ Q.intersectsLine OM := by
    apply parallel_of_right b n e m AB Q OM
    refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, ?_, ?_⟩
    · euclid_apply (right_angle_on_lines a b e n e AB Q)
      euclid_finish
    · euclid_apply (right_angle_on_lines b n m b m AB OM)
      euclid_finish
  have p₄ : ¬ P.intersectsLine Q := by
    apply parallel_of_right a b d e AB P Q
    refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, ?_, ?_⟩
    · euclid_finish
    · euclid_finish
  have hne : OM ≠ TM := by euclid_finish
  obtain ⟨a', ha'⟩ := intersection_lines P TM
    (parallel_meets m P OM TM ⟨p₂, by euclid_finish, by euclid_finish, hne⟩)
  obtain ⟨b', hb'⟩ := intersection_lines Q TM
    (parallel_meets m Q OM TM ⟨p₃, by euclid_finish, by euclid_finish, hne⟩)
  have s₁ : a'.sameSide a OM ∧ b'.sameSide b OM := by euclid_finish
  have s₂ : between a' m b' := by
    euclid_apply (pasch_4 a' m b' OM TM)
    euclid_finish
  have s₃ : a'.sameSide m AB ∧ b'.sameSide m AB := by euclid_finish
  have G : formParallelogram a' b' a b TM AB P Q := by euclid_finish
  have s₄ : between b' b e := by
    euclid_apply (pasch_4 b' b e AB Q)
    euclid_finish
  exact ⟨a', b', d, e, P, Q, TM, BD, AE, G, hTM, by euclid_finish, s₂, s₄,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, hd'.1, hd'.2⟩

/-- The straight line touching the circle at `b` cuts off the angle `b'` of the
parallelogram: it cuts `b'm` at `y`. -/
theorem segment_frame_corner : ∀ (b m e b' o : Point) (TM : Line) (α : Circle),
    o.isCentre α ∧ b.onCircle α ∧ m.onCircle α ∧ e.onCircle α ∧ b ≠ m ∧
    TM.touchesCircleAt α m ∧ b'.onLine TM ∧ between b' b e →
    ∃ (y : Point) (TB : Line), TB.touchesCircleAt α b ∧ y.onLine TB ∧ between b' y m ∧
      b ≠ y ∧ b'.opposingSides o TB := by
  rintro b m e b' o TM α ⟨ho, hb, hm, he, hbm, hTM, hb', hbe⟩
  obtain ⟨TB, hTB⟩ := Elements.Book4.exists_tangent b o α ⟨ho, hb⟩
  have s₅ := Elements.Book4.centre_same_side_of_touches b e o TB α
    ⟨hTB, ho, he, by euclid_finish⟩
  have s₆ := Elements.Book4.centre_same_side_of_touches b m o TB α
    ⟨hTB, ho, hm, by euclid_finish⟩
  have s₇ : b'.opposingSides o TB := by euclid_finish
  obtain ⟨y, hy⟩ := intersection_lines TB TM (by
    euclid_apply (intersection_lines_opposing b' m TB TM)
    euclid_finish)
  have s₈ : between b' y m := by
    euclid_apply (pasch_4 b' y m TB TM)
    euclid_finish
  exact ⟨y, TB, hTB, by euclid_finish, s₈, by euclid_finish, s₇⟩

/-- The triangle on the base of a segment, to the middle `m` of its circumference, is
greater than half the segment: the parallelogram on the base, touching the circle at
`m`, is double the triangle [Prop. 1.41], and the segment is less than it. -/
theorem triangle_gt_half (har : AreaLike ar) :
    ∀ (a b m o : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧
    distinctPointsOnLine a b AB ∧ |(a─m)| = |(m─b)| ∧ m.opposingSides o AB →
    ar (segment α AB m) < Triangle.area △a:b:m + Triangle.area △a:b:m := by
  rintro a b m o AB α ⟨ho, ha, hb, hm, hAB, hmid, hopp⟩
  obtain ⟨a', b', d, e, P, Q, TM, BD, AE, G, hTM, mTM, s₂, s₄, T₁, T₂, dα, eα, dS, eS⟩ :=
    segment_frame a b m o AB α ⟨ho, ha, hb, hm, hAB, hmid, hopp⟩
  obtain ⟨y, TB, hTB, yTB, s₈, hby, s₇⟩ := segment_frame_corner b m e b' o TM α
    ⟨ho, hb, hm, eα, by euclid_finish, hTM, by euclid_finish, s₄⟩
  obtain ⟨X, hX⟩ := line_from_points a' b (by euclid_finish)
  obtain ⟨AM, hAM⟩ := line_from_points a m (by euclid_finish)
  obtain ⟨BM, hBM⟩ := line_from_points b m (by euclid_finish)
  have h41 := Elements.Book1.proposition_41 a' a b b' m TM AB P Q AM BM
    (by euclid_finish)
  have T₃ : formTriangle a' a b P AB X := by euclid_finish
  have T₄ : formTriangle a' b b' X Q TM := by euclid_finish
  have D : formTriangle b' b y Q TB TM := by euclid_finish
  have hopp' : a.opposingSides b' X := by euclid_finish
  -- the segment is in the parallelogram
  have k₁ := Elements.Book4.centre_same_side_of_touches m b o TM α
    ⟨hTM, ho, hb, by euclid_finish⟩
  have i₁ := disc_subset_tangent m o TM α ⟨hTM, ho⟩
  rw [halfPlane_congr k₁] at i₁
  have i₂ : segment α AB m ⊆ halfPlane P b := fun p hp =>
    segment_apart d a b p P AB BD α ⟨T₁, dα, ha, hb, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have i₃ : segment α AB m ⊆ halfPlane Q a := fun p hp =>
    segment_apart e b a p Q AB AE α ⟨T₂, eα, hb, ha, hp.1,
      not_sameSide_of_mem hp.2 (by euclid_finish)⟩
  have e₁ : halfPlane AB m = halfPlane AB a' := halfPlane_congr (by euclid_finish)
  have e₂ : halfPlane Q a = halfPlane Q a' := halfPlane_congr (by euclid_finish)
  have hS : Bounded (segment α AB m) := (bounded_disc ho).mono Set.inter_subset_left
  -- cut it by the diameter `a'b`
  have c := har.cut (segment α AB m) X a b' hS hopp'
  have m₁ := har.mono (segment α AB m ∩ halfPlane X a) (triangle a' a b P AB X)
    (bounded_triangle a' a b P AB X T₃) fun p hp => ⟨⟨i₂ hp.1, e₁ ▸ hp.1.2⟩, hp.2⟩
  rw [har.tri a' a b P AB X T₃] at m₁
  have cT := convex_triangle a' b b' X Q TM
  obtain ⟨va, vb, vb'⟩ := mem_triangle a' b b' X Q TM T₄
  have vy := cT b' m y vb' (cT a' b' m va vb' s₂) s₈
  have m₂ := area_lt_of_corner har (S := segment α AB m ∩ halfPlane X b')
    (bounded_triangle a' b b' X Q TM T₄)
    (fun p hp => ⟨⟨hp.2, e₂ ▸ i₃ hp.1⟩, i₁ hp.1.1⟩)
    (by euclid_finish : o.opposingSides b' TB)
    (fun p hp => disc_subset_tangent b o TB α ⟨hTB, ho⟩ hp.1.1) D
    (fun p hp => ⟨triangle_subset D cT vb' vb vy hp,
      hp.1.2⟩)
  rw [har.tri a' b b' X Q TM T₄] at m₂
  have := area_symm_1 a b m
  linarith

/-- A triangle with its angles in a circle, or on it, is in the circle. -/
theorem triangle_subset_disc {a b c : Point} {AB BC CA : Line} {α : Circle}
    (T : formTriangle a b c AB BC CA) (ha : a ∈ disc α) (hb : b ∈ disc α)
    (hc : c ∈ disc α) : triangle a b c AB BC CA ⊆ disc α :=
  triangle_subset T (convex_disc α) ha hb hc

/-! Solids -/

theorem sbounded_sphere (o : Space.Point) (r : ℝ) : SBounded (sphere o r) :=
  ⟨o, r, subset_rfl⟩

theorem SBounded.mono {S T : Set Space.Point} (hT : SBounded T) (h : S ⊆ T) :
    SBounded S :=
  let ⟨o, r, hr⟩ := hT; ⟨o, r, h.trans hr⟩

theorem placed_mono {π : Space.Plane} {R R' : Set Point} (h : R ⊆ R') :
    placed π R ⊆ placed π R' :=
  fun _ ⟨q', hq', hq⟩ => ⟨q', h hq', hq⟩

/-- A solid with an apex on a part of a base is in the solid on the base. -/
theorem coneOver_mono {t : Space.Point} {π : Space.Plane} {R R' : Set Point}
    (h : R ⊆ R') : coneOver t π R ⊆ coneOver t π R' := by
  rintro p (hp | ⟨q, hq, hp⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨q, placed_mono h hq, hp⟩

/-- An upright solid on a part of a base is in the solid on the base. -/
theorem columnOver_mono {π : Space.Plane} {s : Space.Point} {h : ℝ} {R R' : Set Point}
    (hR : R ⊆ R') : columnOver π s h R ⊆ columnOver π s h R' :=
  fun _ ⟨q, hq, hp⟩ => ⟨q, placed_mono hR hq, hp⟩

/-- A triangle of space on two points of a plane and a point off it. -/
theorem tri_of_off {a b t : Space.Point} {π : Space.Plane} (ha : a.onPlane π)
    (hb : b.onPlane π) (hab : a ≠ b) (ht : ¬ t.onPlane π) :
    ∃ AB BT TA : Space.Line, Space.formTriangle a b t AB BT TA := by
  have hbt : b ≠ t := fun e => ht (e ▸ hb)
  have hta : t ≠ a := fun e => ht (e ▸ ha)
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  obtain ⟨BT, bBT, tBT⟩ := Space.line_from_points b t hbt
  obtain ⟨TA, tTA, aTA⟩ := Space.line_from_points t a hta
  have tAB : ¬ t.onLine AB := fun h => ht (Space.on_plane_of_in_plane t AB π
    ⟨h, Space.line_in_plane a b AB π ⟨hab, aAB, bAB, ha, hb⟩⟩)
  refine ⟨AB, BT, TA, aAB, bAB, hab, bBT, tBT, tTA, aTA, fun e => tAB (e ▸ tBT),
    fun e => ?_, fun e => tAB (e ▸ tTA)⟩
  exact tAB (Space.line_unique a b BT AB ⟨hab, e ▸ aTA, bBT, aAB, bAB⟩ ▸ tBT)

/-! Halving the circumferences -/

/-- Def. 3.6: the segment of the circle `α` cut off by `L`, away from the centre `o`. -/
def cap (α : Circle) (o : Point) (L : Line) : Set Point :=
  {p | p ∈ disc α ∧ ¬ p.sameSide o L}

theorem cap_eq_segment {α : Circle} {o s : Point} {L : Line} (h : s.opposingSides o L) :
    cap α o L = segment α L s := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, ?_⟩
    by_cases hL : p.onLine L
    · exact Or.inl hL
    · exact Or.inr (by euclid_finish)
  · rintro ⟨hp, hs⟩
    exact ⟨hp, not_sameSide_of_mem hs (by euclid_finish)⟩

/-- The circumference on `ab` is cut in half at `m` [Prop. 3.30]: the chords `am`, `mb`
are equal, and so are the angles at the centre [Prop. 1.8]. -/
theorem arc_middle : ∀ (a b o : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    ¬ o.onLine AB →
    ∃ (m : Point) (AM MB : Line), m.onCircle α ∧ |(a─m)| = |(m─b)| ∧
      m.opposingSides o AB ∧ distinctPointsOnLine a m AM ∧ distinctPointsOnLine m b MB ∧
      ∠ a:o:m = ∠ m:o:b ∧ ∠ a:o:m + ∠ m:o:b = ∠ a:o:b ∧ b.sameSide o AM ∧
      a.sameSide o MB := by
  rintro a b o AB α ⟨ho, ha, hb, hAB, hoAB⟩
  obtain ⟨n, hn⟩ := Elements.Book1.proposition_10 a b AB hAB
  obtain ⟨ON, hON⟩ := line_from_points o n (by euclid_finish)
  have hnin : n.insideCircle α := by
    euclid_apply (circle_points_between a b n α)
    euclid_finish
  obtain ⟨m, hm⟩ := intersection_circle_line_extending_points α ON n o
    (by euclid_finish)
  have hopp : m.opposingSides o AB := by euclid_finish
  obtain ⟨AM, hAM⟩ := line_from_points a m (by euclid_finish)
  obtain ⟨MB, hMB⟩ := line_from_points m b (by euclid_finish)
  obtain ⟨OA, hOA⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨OB, hOB⟩ := line_from_points o b (by euclid_finish)
  have r₁ := Elements.Book3.proposition_3 a b o n AB α (by euclid_finish)
  have r₂ : ∠ a:n:m = ∟ ∧ ∠ b:n:m = ∟ := by
    euclid_apply (right_angle_on_lines a n o a m AB ON)
    euclid_apply (right_angle_on_lines a n o b m AB ON)
    euclid_finish
  have e₁ : |(a─m)| = |(m─b)| := by
    have := Elements.Book1.proposition_4 n a m n b m AB AM ON AB MB ON (by euclid_finish)
    euclid_finish
  have e₂ : ∠ a:o:m = ∠ m:o:b := by
    have := Elements.Book1.proposition_8 o a m o b m OA AM ON OB MB ON (by euclid_finish)
    euclid_finish
  have e₃ : ∠ a:o:m + ∠ m:o:b = ∠ a:o:b := by
    euclid_apply (sum_angles_onlyif o a b m OA OB)
    euclid_finish
  have T : formTriangle m a b AM AB MB := by euclid_finish
  have s₁ := segment_apart m a b o AM AB MB α ⟨T, hm.1, ha, hb, Or.inl (by euclid_finish),
    by euclid_finish⟩
  have s₂ := segment_apart m b a o MB AB AM α ⟨by euclid_finish, hm.1, hb, ha,
    Or.inl (by euclid_finish), by euclid_finish⟩
  have s₃ : b.sameSide o AM := by
    rcases s₁ with s₁ | s₁ <;> euclid_finish
  have s₄ : a.sameSide o MB := by
    rcases s₂ with s₂ | s₂ <;> euclid_finish
  exact ⟨m, AM, MB, hm.1, e₁, hopp, by euclid_finish, by euclid_finish, e₂, e₃, s₃, s₄⟩

/-- A segment is the triangle on its base to the middle `m` of its circumference, and
the two segments on `am`, `mb` [C.N. 2]. -/
theorem cap_cut (har : AreaLike ar) : ∀ (a b m o : Point) (AB AM MB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧
    formTriangle a b m AB MB AM ∧ m.opposingSides o AB ∧ b.sameSide o AM ∧
    a.sameSide o MB →
    ar (cap α o AB) = Triangle.area △a:b:m + ar (cap α o AM) +
      ar (cap α o MB) := by
  rintro a b m o AB AM MB α ⟨ho, ha, hb, hm, T, hopp, sb, sa⟩
  obtain ⟨s₁, h₁⟩ := exists_point_opposite AM o (by euclid_finish)
  obtain ⟨s₂, h₂⟩ := exists_point_opposite MB o (by euclid_finish)
  have T₁ : formTriangle b a m AB AM MB := by euclid_finish
  have T₂ : formTriangle a m b AM MB AB := by euclid_finish
  rw [cap_eq_segment hopp, cap_eq_segment h₁, cap_eq_segment h₂]
  have c₁ := area_cut_segment har ho (X := segment α AB m) (c := b) (s := s₁) (L := AM)
    Set.inter_subset_left (by euclid_finish) fun p hp =>
      ⟨hp.1, segment_apart b a m p AB AM MB α ⟨T₁, hb, ha, hm, hp.1,
        not_sameSide_of_mem hp.2 (by euclid_finish)⟩⟩
  have c₂ := area_cut_segment har ho (X := segment α AB m ∩ halfPlane AM b) (c := a)
    (s := s₂)
    (L := MB) (fun p hp => hp.1.1) (by euclid_finish) fun p hp =>
      ⟨⟨hp.1, segment_apart a b m p AB MB AM α ⟨T, ha, hb, hm, hp.1,
        not_sameSide_of_mem hp.2 (by euclid_finish)⟩⟩,
       segment_apart a m b p AM MB AB α ⟨T₂, ha, hm, hb, hp.1,
        not_sameSide_of_mem hp.2 (by euclid_finish)⟩⟩
  have e : segment α AB m ∩ halfPlane AM b ∩ halfPlane MB a = triangle a b m AB MB AM :=
    Set.Subset.antisymm (fun p hp => ⟨⟨hp.1.1.2, hp.2⟩, hp.1.2⟩) fun p hp =>
      ⟨⟨⟨triangle_subset_disc T (Or.inr ha) (Or.inr hb) (Or.inr hm) hp, hp.1.1⟩, hp.2⟩,
        hp.1.2⟩
  rw [e, har.tri a b m AB MB AM T] at c₂
  linarith

/-- The triangles from a point `z` of the circle on `am`, `mb` are those on `ab` and
`abm` together: `zm` cuts `ab`. -/
theorem kite_area : ∀ (z a b m o : Point) (AB : Line) (α : Circle),
    a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧ z.onCircle α ∧
    distinctPointsOnLine a b AB ∧ m.opposingSides o AB ∧
    (z = a ∨ z = b ∨ z.sameSide o AB) →
    Triangle.area △z:a:m + Triangle.area △z:m:b =
      Triangle.area △z:a:b + Triangle.area △a:b:m := by
  rintro z a b m o AB α ⟨ha, hb, hm, hz, hAB, hopp, rfl | rfl | hzo⟩
  · have := degenerated_area z m
    have := degenerated_area z b
    have := area_symm_2 z m b
    linarith
  · have := degenerated_area z m
    have := degenerated_area z a
    have := area_symm_1 z m z
    have := area_symm_1 z a z
    have := area_symm_1 z a m
    have := area_symm_1 m z a
    have := area_symm_2 a m z
    linarith
  · obtain ⟨ZM, hZM⟩ := line_from_points z m (by euclid_finish)
    obtain ⟨x, hx⟩ := intersection_lines AB ZM (by
      euclid_apply (intersection_lines_opposing z m AB ZM)
      euclid_finish)
    have h₁ : between z x m := by
      euclid_apply (pasch_4 z x m AB ZM)
      euclid_finish
    have h₂ : x.insideCircle α := by
      euclid_apply (circle_points_between z m x α)
      euclid_finish
    have h₃ : between a x b := by
      euclid_apply (circle_line_intersections x a b AB α)
      euclid_finish
    have haZM : ¬ a.onLine ZM := by euclid_finish
    have hbZM : ¬ b.onLine ZM := by euclid_finish
    euclid_apply (sum_areas_if a b x z AB)
    euclid_apply (sum_areas_if a b x m AB)
    euclid_apply (sum_areas_if z m x a ZM)
    euclid_apply (sum_areas_if z m x b ZM)
    euclid_finish

/-- A polygon in a circle about the centre: of the triangle with equal angles `aob`,
`boc` at the centre, the sides `ab`, `bc` are equal [Prop. 1.4], and the angle `abc`
with an angle at the centre makes two right angles [Props. 1.5, 1.32]. -/
theorem gon_angle : ∀ (a b c o : Point) (AB BC : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧ o.sameSide c AB ∧
    o.sameSide a BC ∧ ∠ a:o:b = ∠ b:o:c →
    |(a─b)| = |(b─c)| ∧ ∠ a:b:c + ∠ a:o:b = ∟ + ∟ := by
  rintro a b c o AB BC α ⟨ho, ha, hb, hc, hAB, hBC, s₁, s₂, hang⟩
  obtain ⟨OA, hOA⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨OB, hOB⟩ := line_from_points o b (by euclid_finish)
  obtain ⟨OC, hOC⟩ := line_from_points o c (by euclid_finish)
  have T₁ : formTriangle o a b OA AB OB := by euclid_finish
  have T₂ : formTriangle o b c OB BC OC := by euclid_finish
  have h₁ := Elements.Book1.proposition_4 o a b o b c OA AB OB OB BC OC (by euclid_finish)
  have h₂ := Elements.Book1.proposition_5' o a b OA AB OB (by euclid_finish)
  have h₃ := Elements.Book1.proposition_5' o b c OB BC OC (by euclid_finish)
  have h₄ := triangle_angles o a b OA AB OB T₁
  have h₅ := triangle_angles o b c OB BC OC T₂
  have h₆ : ∠ a:b:c = ∠ a:b:o + ∠ o:b:c := by
    euclid_apply (sum_angles_onlyif b a c o AB BC)
    euclid_finish
  refine ⟨h₁.1, ?_⟩
  euclid_finish

/-- A point of the circle on the side of the centre from `ab`, or `b` itself, is on the
side of the centre from `am`, `m` being beyond `ab`. -/
theorem refine_side : ∀ (a b m x o : Point) (AB AM MB : Line) (α : Circle),
    a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧ x.onCircle α ∧
    formTriangle b a m AB AM MB ∧ m.opposingSides o AB ∧ b.sameSide o AM ∧
    (x = b ∨ x.sameSide o AB) → x.sameSide o AM := by
  rintro a b m x o AB AM MB α ⟨ha, hb, hm, hx, T, hopp, sb, rfl | hxo⟩
  · exact sb
  · by_contra h
    have h₁ : ¬ x.sameSide b AM := by euclid_finish
    rcases segment_apart b a m x AB AM MB α ⟨T, hb, ha, hm, Or.inr hx, h₁⟩ with h₂ | h₂
    · euclid_finish
    · euclid_finish

/-- The segments on two sides `ab`, `cd` of a polygon in a circle are apart: a point
`x` of the circle beyond `ab` is on the side of the centre from `cd`. Each side has the
ends of the other on the side of the centre, or on it. -/
theorem caps_apart : ∀ (a b c d x o : Point) (AB CD : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ d.onCircle α ∧
    x.onCircle α ∧ distinctPointsOnLine a b AB ∧ distinctPointsOnLine c d CD ∧
    AB ≠ CD ∧ ¬ o.onLine AB ∧ ¬ o.onLine CD ∧
    (c.onLine AB ∨ c.sameSide o AB) ∧ (d.onLine AB ∨ d.sameSide o AB) ∧
    (a.onLine CD ∨ a.sameSide o CD) ∧ (b.onLine CD ∨ b.sameSide o CD) ∧
    x.opposingSides o AB → x.sameSide o CD := by
  rintro a b c d x o AB CD α
    ⟨ho, ha, hb, hc, hd, hx, hAB, hCD, hne, hoAB, hoCD, wc, wd, wa, wb, hopp⟩
  -- `x` is not on `cd`
  have h₀ : ¬ x.onLine CD := by
    intro h
    have : x = c ∨ x = d := by
      by_contra h'
      obtain ⟨h₁, h₂⟩ := not_or.mp h'
      exact not_on_line_of_on_circle c d x CD α (by euclid_finish) h
    rcases this with rfl | rfl
    · rcases wc with h' | h' <;> euclid_finish
    · rcases wd with h' | h' <;> euclid_finish
  by_contra hcon
  have hcon : ¬ x.sameSide o CD := hcon
  -- the straight line from `x` to the centre cuts `ab` at `p` and `cd` at `q`
  obtain ⟨XO, hXO⟩ := line_from_points x o (by euclid_finish)
  obtain ⟨p, hp⟩ := intersection_lines AB XO (by
    euclid_apply (intersection_lines_opposing x o AB XO)
    euclid_finish)
  obtain ⟨q, hq⟩ := intersection_lines CD XO (by
    euclid_apply (intersection_lines_opposing x o CD XO)
    euclid_finish)
  have p₁ : between x p o := by
    euclid_apply (pasch_4 x p o AB XO)
    euclid_finish
  have q₁ : between x q o := by
    euclid_apply (pasch_4 x q o CD XO)
    euclid_finish
  have p₂ : p.insideCircle α := by
    euclid_apply (circle_points_between x o p α)
    euclid_finish
  have q₂ : q.insideCircle α := by
    euclid_apply (circle_points_between x o q α)
    euclid_finish
  have p₃ : between a p b := by
    euclid_apply (circle_line_intersections p a b AB α)
    euclid_finish
  have q₃ : between c q d := by
    euclid_apply (circle_line_intersections q c d CD α)
    euclid_finish
  -- each is on the side of the centre from the other chord, or on it
  have p₄ := between_side a b p o CD ⟨wa, wb, p₃⟩
  have q₄ := between_side c d q o AB ⟨wc, wd, q₃⟩
  -- so they are one point
  have e : p = q := by
    by_contra hpq
    by_cases hb' : between x p q
    · rcases p₄ with h | h <;> euclid_finish
    · have : between x q p := by euclid_finish
      rcases q₄ with h | h <;> euclid_finish
  subst e
  -- and `c`, `d` are on opposite sides of `ab`
  have hc' : ¬ c.onLine AB := by euclid_finish
  have hd' : ¬ d.onLine AB := by euclid_finish
  rcases wc with h | h
  · exact hc' h
  · rcases wd with h' | h'
    · exact hd' h'
    · euclid_finish

/-- A figure of the kind `K` of a given size. -/
structure Sized (K : Type) where
  val : ℝ

instance {K : Type} [Magnitude K] [Kind K] : Figure (Sized K) K := ⟨Sized.val⟩

/-! Ratios -/

section
variable {X Y X' Y' Z W U V : Type} {K L : Type} [Magnitude K] [Kind K] [Magnitude L]
  [Kind L] [Figure X K] [Figure Y K] [Figure X' K] [Figure Y' K] [Figure Z L] [Figure W L]
  [Figure U K] [Figure V K]

/-- Prop. 5.12 for two: if `p : q` and `p' : q'` are both as `r : s`, so are `p`, `p'`
together to `q`, `q'` together; `u`, `v` are the sums. -/
theorem Proportional.add {p : X} {q : Y} {p' : X'} {q' : Y'} {r : Z} {s : W} {u : U}
    {v : V} (h : p ∶ q ∷ r ∶ s) (h' : p' ∶ q' ∷ r ∶ s) (hu : size u = size p + size p')
    (hv : size v = size q + size q') : u ∶ v ∷ r ∶ s := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  have H' := h'.elim h'.1 h'.2.1 hr hs
  have t := Elements.Book5.proposition_12 (n := 1)
    (a := two (mag p hp) (mag p' h'.1)) (b := two (mag q hq) (mag q' h'.2.1))
    (fun i => match i with
      | 0 => Proportion.refl _ _
      | 1 => Elements.Book5.proposition_11 H H'.symm)
  rw [sum_two, sum_two] at t
  have hu' : 0 < size u := by rw [hu]; exact add_pos hp h'.1
  have hv' : 0 < size v := by rw [hv]; exact add_pos hq h'.2.1
  rw [mag_add (r := u) (hr := hu') hu.symm, mag_add (r := v) (hr := hv') hv.symm] at t
  exact ⟨hu', hv', hr, hs, Elements.Book5.proposition_11 t.symm H⟩

/-- Equals are to equals as equals to equals [Props. 5.7, 5.16]. -/
theorem Proportional.of_equals {p : X} {q : Y} {r : U} {s : V} (hp : 0 < size p)
    (hr : 0 < size r) (hpq : size p = size q) (hrs : size r = size s) :
    p ∶ q ∷ r ∶ s := by
  refine ⟨hp, hpq ▸ hp, hr, hrs ▸ hr, ?_⟩
  rw [mag_congr (hp := hpq ▸ hp) (hq := hp) hpq.symm,
    mag_congr (hp := hrs ▸ hr) (hq := hr) hrs.symm]
  exact Elements.Book5.proposition_16 (Proportion.refl _ _)

/-- Parts have the same ratio as their equimultiples [Prop. 5.15]. -/
theorem Proportional.of_mul (n : ℕ) [NeZero n] {p : X} {q : Y} {p' : X'} {q' : Y'}
    (hp : 0 < size p) (hq : 0 < size q) (h₁ : size p' = n * size p)
    (h₂ : size q' = n * size q) : p ∶ q ∷ p' ∶ q' := by
  let S (m : ℕ) (x : ℝ) : Sized K := ⟨(m : ℝ) * x⟩
  have : ∀ m : ℕ, p ∶ q ∷ S (m + 1) (size p) ∶ S (m + 1) (size q) := by
    intro m
    induction m with
    | zero =>
      have e : ∀ x, x = size (S (0 + 1) x) := fun x => by simp [S, size]
      exact Proportional.of_size (Proportional.refl hp hq) rfl rfl (e _) (e _)
    | succ m ih =>
      have e : ∀ x, size (S (m + 1 + 1) x) = size (S (m + 1) x) + x := fun x => by
        simp only [S, size]; push_cast; ring
      exact (Proportional.add ih.symm (Proportional.refl hp hq) (e _) (e _)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Proportional.of_size (this m) rfl rfl h₁.symm h₂.symm

end

/-- Facts of the model for Euclid's "let it be contrived": a fourth proportional to three
magnitudes of a kind (as `Area.fourth`), each a figure of its own size. -/
class Contrived (M : Type) [Magnitude M] [Kind M] [Figure M M] : Prop where
  fourth : ∀ a b c : M, ∃ d : M, Proportion a b c d
  pos : ∀ x : M, 0 < size x
  mag_eq : ∀ (x : M) (h : 0 < size x), mag x h = x

instance : Contrived Area := ⟨Positive.fourth, fun x => x.2, fun _ _ => rfl⟩

instance : Contrived Volume := ⟨Positive.fourth, fun x => x.2, fun _ _ => rfl⟩

/-- The double reductio of 12.2, 12.5, 12.11, 12.12, 12.18: `S` with the property `P`
(as the first figure is to `S`, so …) is not less than `B`, and none `T` with the
property `Q` of the figures exchanged is less than `A`. If `S` were greater than `B`,
then as `S` is to `A`, so would `B` be to some `T` less than `A` [Prop. 5.14]; and `T`
has `Q` (inversely, `inv`). So `S` is equal to `B`. -/
theorem reductio {M : Type} [Magnitude M] [Kind M] [Figure M M] [Contrived M] {U V : Type}
    [Figure U M] [Figure V M] {A : U} {B : V} (hA : 0 < size A) (hB : 0 < size B)
    {P Q : M → Prop} {G : Prop} (hS : ∃ S, P S) (less : ∀ S, P S → ¬ size S < size B)
    (less' : ∀ T, Q T → ¬ size T < size A) (inv : ∀ S T, P S → S ∶ A ∷ B ∶ T → Q T)
    (eq : ∀ S, P S → size S = size B → G) : G := by
  obtain ⟨S, hS⟩ := hS
  rcases lt_trichotomy (size S) (size B) with hlt | heq | hgt
  · exact absurd hlt (less S hS)
  · exact eq S hS heq
  · obtain ⟨T, hT⟩ := Contrived.fourth S (mag A hA) (mag B hB)
    have hT' : S ∶ A ∷ B ∶ T := ⟨Contrived.pos S, hA, hB, Contrived.pos T, by
      rw [Contrived.mag_eq S, Contrived.mag_eq T]; exact hT⟩
    have h₁ : mag B hB < mag S (Contrived.pos S) := Kind.of_lt.mpr hgt
    rw [Contrived.mag_eq S] at h₁
    have h₂ := (Elements.Book5.proposition_14 hT).1 h₁
    rw [← Contrived.mag_eq T (Contrived.pos T)] at h₂
    exact absurd (Kind.of_lt.mp h₂) (less' T (inv S T hS hT'))

/-- Triangles `oab`, `pcd` on the centres of two circles with equal angles at the centres:
the chords are to one another as the radii [Props. 6.6, 6.4]. -/
theorem chord_ratio : ∀ (o a b p c d : Point) (AB CD : Line),
    distinctPointsOnLine a b AB ∧ ¬ o.onLine AB ∧ distinctPointsOnLine c d CD ∧
    ¬ p.onLine CD ∧ |(o─a)| = |(o─b)| ∧ |(p─c)| = |(p─d)| ∧ ∠ a:o:b = ∠ c:p:d →
    (a─b) ∶ (c─d) ∷ (o─a) ∶ (p─c) := by
  rintro o a b p c d AB CD ⟨hAB, ho, hCD, hp, e₁, e₂, hang⟩
  obtain ⟨OA, hOA⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨OB, hOB⟩ := line_from_points b o (by euclid_finish)
  obtain ⟨PC, hPC⟩ := line_from_points p c (by euclid_finish)
  obtain ⟨PD, hPD⟩ := line_from_points d p (by euclid_finish)
  have T₁ : formTriangle o a b OA AB OB := by euclid_finish
  have T₂ : formTriangle p c d PC CD PD := by euclid_finish
  have r : (a─o) ∶ (o─b) ∷ (c─p) ∶ (p─d) :=
    Proportional.of_equals (size_segment_pos.mpr (by euclid_finish))
      (size_segment_pos.mpr (by euclid_finish)) (by show |(a─o)| = |(o─b)|; euclid_finish)
      (by show |(c─p)| = |(p─d)|; euclid_finish)
  have E := Elements.Book6.proposition_6 o a b p c d OA AB OB PC CD PD ⟨T₁, T₂, hang, r⟩
  have S := Elements.Book6.proposition_4 o a b p c d OA AB OB PC CD PD ⟨T₁, T₂, E⟩
  exact S.2.1.inv.alt

/-! Sums -/

/-- `f 0`, …, `f (n - 1)` together. -/
noncomputable def sumTo (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_add (f g : ℕ → ℝ) (n : ℕ) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih]; ring

theorem sumTo_congr {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Twice as many, taken two at a time. -/
theorem sumTo_double (f : ℕ → ℝ) (n : ℕ) :
    sumTo f (2 * n) = sumTo (fun i => f (2 * i) + f (2 * i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [sumTo, ih]
    ring

theorem sumTo_lt {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i, i < n + 1 → f i < g i) :
    sumTo f (n + 1) < sumTo g (n + 1) := by
  induction n with
  | zero => simpa [sumTo] using h 0 (by omega)
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h (n + 1) (by omega)
    simp only [sumTo] at *
    linarith

theorem sumTo_nonneg {f : ℕ → ℝ} {n : ℕ} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sumTo]
    linarith

theorem sumTo_mono {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sumTo]
    linarith

theorem sumTo_split (f : ℕ → ℝ) (a b : ℕ) :
    sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumTo]
  | succ b ih => rw [← Nat.add_assoc]; simp only [sumTo, ih]; ring

theorem sumTo_mul (f : ℕ → ℝ) (A B : ℕ) :
    sumTo f (A * B) = sumTo (fun i => sumTo (fun j => f (i * B + j)) B) A := by
  induction A with
  | zero => simp [sumTo]
  | succ A ih => rw [Nat.succ_mul, sumTo_split, ih]; simp only [sumTo]

/-- What goes round in `N` steps is the same at `i % N`. -/
theorem periodic_mod {P : Type} {f : ℕ → P} {N : ℕ} (h : ∀ i, f (i + N) = f i) (i : ℕ) :
    f (i % N) = f i := by
  have key : ∀ q r, f (r + N * q) = f r := by
    intro q
    induction q with
    | zero => intro r; rfl
    | succ q ih => intro r; rw [show r + N * (q + 1) = r + N * q + N by ring, h, ih]
  conv_rhs => rw [← Nat.mod_add_div i N]
  exact (key _ _).symm

/-! Polygons about the centre -/

/-- A polygon of `n + 3` equal sides in the circle `α` about the centre `o`: `v` goes
round, each side subtends the angle `θ` at the centre, and has the other vertices on
the side of the centre. -/
def Gon (α : Circle) (o : Point) (n : ℕ) (θ : ℝ) (v : ℕ → Point) (L : ℕ → Line) : Prop :=
  (∀ i, v (i + (n + 3)) = v i) ∧ (∀ i, L (i + (n + 3)) = L i) ∧
  (∀ i, (v i).onCircle α) ∧ (∀ i, distinctPointsOnLine (v i) (v (i + 1)) (L i)) ∧
  (∀ i j, j < n + 1 → (v (i + 2 + j)).sameSide o (L i)) ∧
  ∀ i, ∠ v i : o : v (i + 1) = θ

theorem sameSide_of_centre : ∀ (x y o : Point) (K : Line),
    x.sameSide o K → y.sameSide o K → x.sameSide y K := by
  intro x y o K h₁ h₂
  euclid_finish

theorem not_on_of_sameSide (x o : Point) (K : Line) (h : x.sameSide o K) : ¬ o.onLine K :=
  same_side_not_on_line o x K (same_side_symm x o K h)

section
variable {α β : Circle} {o p : Point} {n : ℕ} {θ : ℝ} {v w : ℕ → Point} {L M : ℕ → Line}

/-- The polygon is inscribed in the circle [Def. 4.3]. -/
theorem Gon.inscribed (h : Gon α o n θ v L) : Inscribed n v L α :=
  ⟨⟨h.1, h.2.1, h.2.2.2.1, fun i j hj => sameSide_of_centre _ _ o _ (h.2.2.2.2.1 i j hj)
    (h.2.2.2.2.1 i 0 (by omega))⟩, h.2.2.1⟩

/-- The vertex before a side's is on the side of the centre from the next side. -/
theorem Gon.before (h : Gon α o n θ v L) (i : ℕ) : (v i).sameSide o (L (i + 1)) := by
  have := h.2.2.2.2.1 (i + 1) n (by omega)
  rwa [show i + 1 + 2 + n = i + (n + 3) by omega, h.1] at this

/-- Polygons of the same number of equal sides in two circles are similar [Def. 6.1]:
their angles with the same angle at the centre make two right angles. -/
theorem Gon.similar (ho : o.isCentre α) (hp : p.isCentre β) (h : Gon α o n θ v L)
    (h' : Gon β p n θ w M) : SimilarPolygons v w := by
  intro i
  have a₁ := gon_angle (v i) (v (i + 1)) (v (i + 2)) o (L i) (L (i + 1)) α
    ⟨ho, h.2.2.1 _, h.2.2.1 _, h.2.2.1 _, h.2.2.2.1 i, h.2.2.2.1 (i + 1),
      same_side_symm _ _ _ (h.2.2.2.2.1 i 0 (by omega)),
      same_side_symm _ _ _ (h.before i),
      (h.2.2.2.2.2 i).trans (h.2.2.2.2.2 (i + 1)).symm⟩
  have a₂ := gon_angle (w i) (w (i + 1)) (w (i + 2)) p (M i) (M (i + 1)) β
    ⟨hp, h'.2.2.1 _, h'.2.2.1 _, h'.2.2.1 _, h'.2.2.2.1 i, h'.2.2.2.1 (i + 1),
      same_side_symm _ _ _ (h'.2.2.2.2.1 i 0 (by omega)),
      same_side_symm _ _ _ (h'.before i),
      (h'.2.2.2.2.2 i).trans (h'.2.2.2.2.2 (i + 1)).symm⟩
  have t₁ := h.2.2.2.2.2 i
  have t₂ := h'.2.2.2.2.2 i
  refine ⟨by linarith [a₁.2, a₂.2], ?_⟩
  exact Proportional.of_equals (size_segment_pos.mpr (h.2.2.2.1 i).2.2)
    (size_segment_pos.mpr (h'.2.2.2.1 i).2.2) a₁.1 a₂.1

end
/-- The triangles `v 0`, `v i`, `v (i + 1)`, `i < N`, together: the polygon, the first
and the last being nothing. -/
noncomputable def fan' (v : ℕ → Point) (N : ℕ) : ℝ :=
  sumTo (fun i => Triangle.area △ v 0 : v i : v (i + 1)) N

/-- The segments of the circle on the sides `L i`, `i < N`, together. -/
noncomputable def segs (ar : Set Point → ℝ) (α : Circle) (o : Point) (L : ℕ → Line)
    (N : ℕ) : ℝ :=
  sumTo (fun i => ar (cap α o (L i))) N

theorem fan'_eq {n : ℕ} {v : ℕ → Point} (h : v (n + 3) = v 0) :
    fan' v (n + 3) = size (polygon n v) := by
  have key : ∀ k, fan' v (k + 1) = fan v k := by
    intro k
    induction k with
    | zero => simp [fan', sumTo, fan, degenerated_area]
    | succ k ih =>
      have : fan' v (k + 1 + 1) = fan' v (k + 1) + Triangle.area △ v 0 : v (k + 1) :
          v (k + 2) := rfl
      rw [this, ih]
      rfl
  have e : fan' v (n + 3) =
      fan' v (n + 2) + Triangle.area △ v 0 : v (n + 2) : v (n + 3) := rfl
  rw [e, key, h, size_polygon]
  have := area_symm_1 (v 0) (v (n + 2)) (v 0)
  have := degenerated_area (v 0) (v (n + 2))
  linarith

theorem cap_subset_disc (α : Circle) (o : Point) (K : Line) : cap α o K ⊆ disc α :=
  fun _ hp => hp.1

theorem segs_nonneg (har : AreaLike ar) {α : Circle} {o : Point} (ho : o.isCentre α)
    (L : ℕ → Line) (N : ℕ) : 0 ≤ segs ar α o L N :=
  sumTo_nonneg fun _ _ =>
    area_nonneg har _ ((bounded_disc ho).mono (cap_subset_disc α o _))

/-! The square in the circle -/

/-- Two diameters at right angles to one another [Props. 3.1, 1.11], as Prop. 4.6 draws
them. -/
theorem exists_cross : ∀ (o : Point) (α : Circle), o.isCentre α →
    ∃ a b c d : Point, a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ d.onCircle α ∧
      between a o c ∧ between b o d ∧ ∠ a:o:b = ∟ := by
  intro o α ho
  obtain ⟨a, ha⟩ := exists_point_on_circle α
  obtain ⟨AC, hAC⟩ := line_from_points a o (by euclid_finish)
  obtain ⟨c, hc⟩ := intersection_circle_line_extending_points α AC o a (by euclid_finish)
  obtain ⟨x, hx⟩ := Elements.Book1.proposition_11 a c o AC (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points o x (by euclid_finish)
  obtain ⟨b, hb⟩ := intersection_circle_line_extending_points α BD o x (by euclid_finish)
  obtain ⟨d, hd⟩ := intersection_circle_line_extending_points α BD o b (by euclid_finish)
  have : ∠ a:o:b = ∟ := by
    euclid_apply (right_angle_on_lines a o x a b AC BD)
    euclid_finish
  exact ⟨a, b, c, d, ha, hb.1, hc.1, hd.1, by euclid_finish, by euclid_finish, this⟩

/-- Four things going round. -/
def cyc4 {P : Type} (a b c d : P) (i : ℕ) : P :=
  if i % 4 = 0 then a else if i % 4 = 1 then b else if i % 4 = 2 then c else d

/-- The square on two diameters at right angles: where the centre is, and the angles at
the centre. -/
theorem cross_square : ∀ (a b c d o : Point) (AB BC CD DA : Line) (α : Circle),
    o.isCentre α ∧ inscribedQuadrilateral a b c d α ∧ between a o c ∧ between b o d ∧
    ∠ a:o:b = ∟ ∧ quadrilateral a b c d AB BC CD DA →
    c.sameSide o AB ∧ d.sameSide o AB ∧ d.sameSide o BC ∧ a.sameSide o BC ∧
    a.sameSide o CD ∧ b.sameSide o CD ∧ b.sameSide o DA ∧ c.sameSide o DA ∧
    ∠ b:o:c = ∟ ∧ ∠ c:o:d = ∟ ∧ ∠ d:o:a = ∟ := by
  rintro a b c d o AB BC CD DA α ⟨ho, I, hac, hbd, hr, Q⟩
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨BD, hBD⟩ := line_from_points b d (by euclid_finish)
  have r₁ : ∠ b:o:c = ∟ ∧ ∠ c:o:d = ∟ ∧ ∠ d:o:a = ∟ := by
    euclid_apply (Elements.Book1.proposition_13 b o a c BD AC)
    euclid_apply (Elements.Book1.proposition_13 c o b d AC BD)
    euclid_apply (Elements.Book1.proposition_13 a o b d AC BD)
    euclid_finish
  exact ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, r₁⟩

/-- The square in a circle [Prop. 4.6] as a polygon about the centre: the circle is the
square and the four segments, which are less than the square. -/
theorem gon_base : ∀ (a b c d o : Point) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ d.onCircle α ∧
    between a o c ∧ between b o d ∧ ∠ a:o:b = ∟ →
    ∃ (v : ℕ → Point) (L : ℕ → Line), Gon α o 1 ∟ v L ∧
      ∀ ar : Set Point → ℝ, AreaLike ar →
        ar (disc α) = fan' v 4 + segs ar α o L 4 ∧ segs ar α o L 4 < fan' v 4 := by
  rintro a b c d o α ⟨ho, ha, hb, hc, hd, hac, hbd, hr⟩
  have hne : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
    obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
    have := Elements.Book4.not_on_line_of_right_angle b o a AC (by euclid_finish)
    euclid_finish
  obtain ⟨AB, hAB⟩ := line_from_points a b hne.1
  obtain ⟨BC, hBC⟩ := line_from_points b c hne.2.1
  obtain ⟨CD, hCD⟩ := line_from_points c d hne.2.2.1
  obtain ⟨DA, hDA⟩ := line_from_points d a hne.2.2.2
  have dAB : distinctPointsOnLine a b AB := ⟨hAB.1, hAB.2, hne.1⟩
  have dBC : distinctPointsOnLine b c BC := ⟨hBC.1, hBC.2, hne.2.1⟩
  have dCD : distinctPointsOnLine c d CD := ⟨hCD.1, hCD.2, hne.2.2.1⟩
  have dDA : distinctPointsOnLine d a DA := ⟨hDA.1, hDA.2, hne.2.2.2⟩
  obtain ⟨Q, -⟩ := square_gt_half areaLike a b c d o AB BC CD DA α
    ⟨ho, ⟨ha, hb, hc, hd⟩, hac, hbd, hr, dAB, dBC, dCD, dDA⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, r₁, r₂, r₃⟩ :=
    cross_square a b c d o AB BC CD DA α ⟨ho, ⟨ha, hb, hc, hd⟩, hac, hbd, hr, Q⟩
  have m4 : ∀ i, i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  refine ⟨cyc4 a b c d, cyc4 AB BC CD DA, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [cyc4, show (i + (1 + 3)) % 4 = i % 4 by omega]
  · intro i
    simp only [cyc4, show (i + (1 + 3)) % 4 = i % 4 by omega]
  all_goals try (intro i; rcases m4 i with h | h | h | h <;>
    simp only [cyc4, Nat.add_mod i, h] <;> norm_num <;> assumption)
  · intro i j hj
    rcases m4 i with h | h | h | h <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [cyc4, Nat.add_mod (i + 2), Nat.add_mod i, h] <;> norm_num <;> assumption
  · -- the circle is the square and the segments [C.N. 2]
    intro ar har
    obtain ⟨-, hlt⟩ := square_gt_half har a b c d o AB BC CD DA α
      ⟨ho, ⟨ha, hb, hc, hd⟩, hac, hbd, hr, dAB, dBC, dCD, dDA⟩
    obtain ⟨s₁, h₁⟩ := exists_point_opposite AB o (not_on_of_sameSide _ _ _ f₁)
    obtain ⟨s₂, h₂⟩ := exists_point_opposite BC o (not_on_of_sameSide _ _ _ f₃)
    obtain ⟨s₃, h₃⟩ := exists_point_opposite CD o (not_on_of_sameSide _ _ _ f₅)
    obtain ⟨s₄, h₄⟩ := exists_point_opposite DA o (not_on_of_sameSide _ _ _ f₇)
    have k := disc_quadrilateral har o a b c d s₁ s₂ s₃ s₄ AB BC CD DA α
      ⟨ho, Q, ⟨ha, hb, hc, hd⟩, by euclid_finish, by euclid_finish, by euclid_finish,
        by euclid_finish⟩
    rw [← cap_eq_segment h₁, ← cap_eq_segment h₂, ← cap_eq_segment h₃,
      ← cap_eq_segment h₄] at k
    have e₁ : fan' (cyc4 a b c d) 4 = size (□a:b:c:d) := by
      have := degenerated_area a b
      have := degenerated_area a d
      have := area_symm_1 a d a
      simp only [fan', sumTo, size_quadrilateral, cyc4]
      norm_num
      linarith
    have e₂ : segs ar α o (cyc4 AB BC CD DA) 4 = ar (cap α o AB) + ar (cap α o BC) +
        ar (cap α o CD) + ar (cap α o DA) := by
      simp only [segs, sumTo, cyc4]
      norm_num
    rw [e₁, e₂]
    constructor <;> linarith

/-! Doubling the sides -/

/-- The middle `m` of the circumference on the side `ab`, with the chords `AM`, `MB`
(`arc_middle`). -/
def Mid (α : Circle) (o a b : Point) (AB : Line) (m : Point) (AM MB : Line) : Prop :=
  m.onCircle α ∧ |(a─m)| = |(m─b)| ∧ m.opposingSides o AB ∧ distinctPointsOnLine a m AM ∧
  distinctPointsOnLine m b MB ∧ ∠ a:o:m = ∠ m:o:b ∧ ∠ a:o:m + ∠ m:o:b = ∠ a:o:b ∧
  b.sameSide o AM ∧ a.sameSide o MB

theorem mid_triangles : ∀ (a b m o : Point) (AB AM MB : Line),
    distinctPointsOnLine a b AB ∧ m.opposingSides o AB ∧ distinctPointsOnLine a m AM ∧
    distinctPointsOnLine m b MB →
    formTriangle a b m AB MB AM ∧ formTriangle b a m AB AM MB := by
  euclid_intros
  constructor <;> euclid_finish

theorem ne_of_on_sameSide : ∀ (x o : Point) (K K' : Line),
    x.onLine K → x.sameSide o K' → K ≠ K' := by
  intro x o K K' h₁ h₂ e
  subst e
  euclid_finish

/-- The circumferences on the sides of a polygon about the centre being cut in half, and
straight lines joined, there is a polygon of twice as many sides, each subtending half the
angle; it is the first and the triangles `t` on its sides, and the segments left are
less than those triangles [`cap_cut`, `triangle_gt_half`]. -/
theorem gon_double {α : Circle} {o : Point} {n : ℕ} {θ : ℝ} {v : ℕ → Point}
    {L : ℕ → Line} (ho : o.isCentre α) (h : Gon α o n θ v L) :
    ∃ (w : ℕ → Point) (M : ℕ → Line), Gon α o (2 * n + 3) (θ / 2) w M ∧
      ∃ t : ℝ, fan' w (2 * (n + 3)) = fan' v (n + 3) + t ∧
        ∀ ar : Set Point → ℝ, AreaLike ar →
          segs ar α o L (n + 3) = t + segs ar α o M (2 * (n + 3)) ∧
          segs ar α o M (2 * (n + 3)) < t := by
  obtain ⟨hv, hL, hon, hside, hin, hang⟩ := h
  have hoff : ∀ i, ¬ o.onLine (L i) := fun i =>
    not_on_of_sameSide _ _ _ (hin i 0 (by omega))
  -- the middles of the circumferences [Prop. 3.30], going round with the polygon
  have H : ∀ i, ∃ m AM MB, Mid α o (v i) (v (i + 1)) (L i) m AM MB := fun i =>
    arc_middle (v i) (v (i + 1)) o (L i) α ⟨ho, hon i, hon (i + 1), hside i, hoff i⟩
  choose m₀ A₀ B₀ h₀ using H
  obtain ⟨m, A, B, hm, mper, Aper, Bper⟩ : ∃ (m : ℕ → Point) (A B : ℕ → Line),
      (∀ i, Mid α o (v i) (v (i + 1)) (L i) (m i) (A i) (B i)) ∧
      (∀ i, m (i + (n + 3)) = m i) ∧ (∀ i, A (i + (n + 3)) = A i) ∧
      (∀ i, B (i + (n + 3)) = B i) := by
    refine ⟨fun i => m₀ (i % (n + 3)), fun i => A₀ (i % (n + 3)),
      fun i => B₀ (i % (n + 3)), fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have := h₀ (i % (n + 3))
      have e : v (i % (n + 3) + 1) = v (i + 1) :=
        periodic_mod (f := fun j => v (j + 1)) (fun j => by
          show v (j + (n + 3) + 1) = v (j + 1)
          rw [show j + (n + 3) + 1 = j + 1 + (n + 3) by omega, hv]) i
      rw [periodic_mod hv i, periodic_mod hL i, e] at this
      exact this
    · simp only [Nat.add_mod_right]
    · simp only [Nat.add_mod_right]
    · simp only [Nat.add_mod_right]
  -- the polygon of twice as many sides
  obtain ⟨w, hw0, hw1⟩ : ∃ w : ℕ → Point, (∀ i, w (2 * i) = v i) ∧
      (∀ i, w (2 * i + 1) = m i) :=
    ⟨fun t => if t % 2 = 0 then v (t / 2) else m (t / 2),
      fun i => by simp, fun i => by
        have h₁ : (2 * i + 1) % 2 = 1 := by omega
        have h₂ : (2 * i + 1) / 2 = i := by omega
        simp [h₁, h₂]⟩
  obtain ⟨M, hM0, hM1⟩ : ∃ M : ℕ → Line, (∀ i, M (2 * i) = A i) ∧
      (∀ i, M (2 * i + 1) = B i) :=
    ⟨fun t => if t % 2 = 0 then A (t / 2) else B (t / 2),
      fun i => by simp, fun i => by
        have h₁ : (2 * i + 1) % 2 = 1 := by omega
        have h₂ : (2 * i + 1) / 2 = i := by omega
        simp [h₁, h₂]⟩
  -- the vertices and the middles are on the side of the centre from every other side
  have inner : ∀ i d, 2 ≤ d → d < n + 3 → (v (i + d)).sameSide o (L i) := by
    intro i d h₁ h₂
    have := hin i (d - 2) (by omega)
    rwa [show i + 2 + (d - 2) = i + d by omega] at this
  have weak : ∀ i d, d ≤ n + 3 →
      (v (i + d)).onLine (L i) ∨ (v (i + d)).sameSide o (L i) := by
    intro i d hd
    by_cases h₁ : d = 0
    · subst h₁; exact Or.inl (hside i).1
    by_cases h₂ : d = 1
    · subst h₂; exact Or.inl (hside i).2.1
    by_cases h₃ : d = n + 3
    · subst h₃; rw [hv]; exact Or.inl (hside i).1
    exact Or.inr (inner i d (by omega) (by omega))
  have midInner : ∀ i d, 1 ≤ d → d < n + 3 → (m (i + d)).sameSide o (L i) := by
    intro i d h₁ h₂
    have hm' := hm (i + d)
    have hne : L (i + d) ≠ L i := by
      by_cases hd : d = 1
      · subst hd
        exact ne_of_on_sameSide (v (i + 2)) o _ _ (hside (i + 1)).2.1
          (inner i 2 (by omega) (by omega))
      · exact ne_of_on_sameSide (v (i + d)) o _ _ (hside (i + d)).1
          (inner i d (by omega) h₂)
    have wc : (v i).onLine (L (i + d)) ∨ (v i).sameSide o (L (i + d)) := by
      have := weak (i + d) (n + 3 - d) (by omega)
      rwa [show i + d + (n + 3 - d) = i + (n + 3) by omega, hv] at this
    have wd : (v (i + 1)).onLine (L (i + d)) ∨ (v (i + 1)).sameSide o (L (i + d)) := by
      have := weak (i + d) (n + 3 - d + 1) (by omega)
      rwa [show i + d + (n + 3 - d + 1) = i + 1 + (n + 3) by omega, hv] at this
    exact caps_apart (v (i + d)) (v (i + d + 1)) (v i) (v (i + 1)) (m (i + d)) o
      (L (i + d)) (L i) α ⟨ho, hon _, hon _, hon _, hon _, hm'.1, hside (i + d), hside i,
        hne, hoff (i + d), hoff i, wc, wd, weak i d (by omega), weak i (d + 1) (by omega),
        hm'.2.2.1⟩
  have tri : ∀ i, formTriangle (v i) (v (i + 1)) (m i) (L i) (B i) (A i) ∧
      formTriangle (v (i + 1)) (v i) (m i) (L i) (A i) (B i) := fun i =>
    mid_triangles _ _ _ o _ _ _ ⟨hside i, (hm i).2.2.1, (hm i).2.2.2.1, (hm i).2.2.2.2.1⟩
  have sideA : ∀ i x, x.onCircle α → (x = v (i + 1) ∨ x.sameSide o (L i)) →
      x.sameSide o (A i) := fun i x hx h' =>
    refine_side (v i) (v (i + 1)) (m i) x o (L i) (A i) (B i) α
      ⟨hon i, hon (i + 1), (hm i).1, hx, (tri i).2, (hm i).2.2.1,
        (hm i).2.2.2.2.2.2.2.1, h'⟩
  have sideB : ∀ i x, x.onCircle α → (x = v i ∨ x.sameSide o (L i)) →
      x.sameSide o (B i) := fun i x hx h' =>
    refine_side (v (i + 1)) (v i) (m i) x o (L i) (B i) (A i) α
      ⟨hon (i + 1), hon i, (hm i).1, hx, (tri i).1, (hm i).2.2.1,
        (hm i).2.2.2.2.2.2.2.2, h'⟩
  refine ⟨w, M, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [show 2 * i + (2 * n + 3 + 3) = 2 * (i + (n + 3)) by omega, hw0, hw0, hv]
    · rw [show 2 * i + 1 + (2 * n + 3 + 3) = 2 * (i + (n + 3)) + 1 by omega, hw1, hw1,
        mper]
  · intro t
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [show 2 * i + (2 * n + 3 + 3) = 2 * (i + (n + 3)) by omega, hM0, hM0, Aper]
    · rw [show 2 * i + 1 + (2 * n + 3 + 3) = 2 * (i + (n + 3)) + 1 by omega, hM1, hM1,
        Bper]
  · intro t
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [hw0]; exact hon i
    · rw [hw1]; exact (hm i).1
  · intro t
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [hw0, hw1, hM0]; exact (hm i).2.2.2.1
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hw1, hw0, hM1]
      exact (hm i).2.2.2.2.1
  · intro t j hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t <;>
      obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [show 2 * i + 2 + 2 * e = 2 * (i + 1 + e) by omega, hw0, hM0]
      refine sideA i _ (hon _) ?_
      by_cases he : e = 0
      · subst he; exact Or.inl rfl
      · have := inner i (e + 1) (by omega) (by omega)
        rw [show i + (e + 1) = i + 1 + e by omega] at this
        exact Or.inr this
    · rw [show 2 * i + 2 + (2 * e + 1) = 2 * (i + 1 + e) + 1 by omega, hw1, hM0]
      refine sideA i _ (hm _).1 (Or.inr ?_)
      have := midInner i (e + 1) (by omega) (by omega)
      rwa [show i + (e + 1) = i + 1 + e by omega] at this
    · rw [show 2 * i + 1 + 2 + 2 * e = 2 * (i + 1 + e) + 1 by omega, hw1, hM1]
      refine sideB i _ (hm _).1 (Or.inr ?_)
      have := midInner i (e + 1) (by omega) (by omega)
      rwa [show i + (e + 1) = i + 1 + e by omega] at this
    · rw [show 2 * i + 1 + 2 + (2 * e + 1) = 2 * (i + 2 + e) by omega, hw0, hM1]
      refine sideB i _ (hon _) ?_
      by_cases he : e = n + 1
      · subst he
        rw [show i + 2 + (n + 1) = i + (n + 3) by omega, hv]
        exact Or.inl rfl
      · have := inner i (e + 2) (by omega) (by omega)
        rw [show i + (e + 2) = i + 2 + e by omega] at this
        exact Or.inr this
  · intro t
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [hw0, hw1]
      have := hang i
      have := (hm i).2.2.2.2.2.1
      have := (hm i).2.2.2.2.2.2.1
      linarith
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hw1, hw0]
      have := hang i
      have := (hm i).2.2.2.2.2.1
      have := (hm i).2.2.2.2.2.2.1
      linarith
  · -- the areas
    have hw00 : w 0 = v 0 := hw0 0
    refine ⟨sumTo (fun i => Triangle.area △ v i : v (i + 1) : m i) (n + 3), ?_,
      fun ar har => ?_⟩
    · unfold fan'
      rw [← sumTo_add, sumTo_double]
      refine sumTo_congr fun i hi => ?_
      show Triangle.area △ w 0 : w (2 * i) : w (2 * i + 1) +
        Triangle.area △ w 0 : w (2 * i + 1) : w (2 * i + 1 + 1) = _
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hw00, hw0, hw1, hw0]
      refine kite_area (v 0) (v i) (v (i + 1)) (m i) o (L i) α ⟨hon i, hon (i + 1),
        (hm i).1, hon 0, hside i, (hm i).2.2.1, ?_⟩
      by_cases h₁ : i = 0
      · subst h₁; exact Or.inl rfl
      by_cases h₂ : i = n + 2
      · subst h₂
        right; left
        have := hv 0
        rw [show 0 + (n + 3) = n + 2 + 1 by omega] at this
        exact this.symm
      · right; right
        have := inner i (n + 3 - i) (by omega) (by omega)
        rwa [show i + (n + 3 - i) = 0 + (n + 3) by omega, hv] at this
    · have cut : ∀ i, ar (cap α o (L i)) = Triangle.area △ v i : v (i + 1) : m i +
          ar (cap α o (A i)) + ar (cap α o (B i)) := fun i =>
        cap_cut har (v i) (v (i + 1)) (m i) o (L i) (A i) (B i) α ⟨ho, hon i, hon (i + 1),
          (hm i).1, (tri i).1, (hm i).2.2.1, (hm i).2.2.2.2.2.2.2.1,
          (hm i).2.2.2.2.2.2.2.2⟩
      constructor
      · have e : segs ar α o M (2 * (n + 3)) =
            sumTo (fun i => ar (cap α o (A i)) + ar (cap α o (B i))) (n + 3) := by
          unfold segs
          rw [sumTo_double]
          refine sumTo_congr fun i _ => ?_
          show ar (cap α o (M (2 * i))) + ar (cap α o (M (2 * i + 1))) = _
          rw [hM0, hM1]
        rw [e, ← sumTo_add]
        unfold segs
        refine sumTo_congr fun i _ => ?_
        rw [cut i]
        ring
      · have e : segs ar α o M (2 * (n + 3)) =
            sumTo (fun i => ar (cap α o (A i)) + ar (cap α o (B i))) (n + 3) := by
          unfold segs
          rw [sumTo_double]
          refine sumTo_congr fun i _ => ?_
          show ar (cap α o (M (2 * i))) + ar (cap α o (M (2 * i + 1))) = _
          rw [hM0, hM1]
        rw [e]
        refine sumTo_lt fun i _ => ?_
        have h₁ := triangle_gt_half har (v i) (v (i + 1)) (m i) o (L i) α ⟨ho, hon i,
          hon (i + 1), (hm i).1, hside i, (hm i).2.1, (hm i).2.2.1⟩
        rw [← cap_eq_segment (hm i).2.2.1, cut i] at h₁
        linarith

/-! The polygons of 4, 8, 16, … sides -/

/-- The polygon of `4 · 2ᵏ` sides has `gonN k + 3` sides. -/
def gonN : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * gonN k + 3

theorem gonN_add (k : ℕ) : gonN k + 3 = 4 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gonN, pow_succ]; omega

/-- The polygon of `4 · 2ᵏ` equal sides in the circle `α`: the square, with the
circumferences cut in half `k` times. -/
def IsGon (α : Circle) (o : Point) (k : ℕ) (v : ℕ → Point) (L : ℕ → Line) : Prop :=
  Gon α o (gonN k) (∟ / 2 ^ k) v L

/-- The `k`th polygon, with the circle the polygon and the segments on its sides: so of
the area, and of whatever is like it. -/
structure Stage (α : Circle) (o : Point) (k : ℕ) where
  v : ℕ → Point
  L : ℕ → Line
  gon : IsGon α o k v L
  rem : ∀ ar : Set Point → ℝ, AreaLike ar →
    ar (disc α) = fan' v (gonN k + 3) + segs ar α o L (gonN k + 3)

/-- The segments left about the polygon. -/
noncomputable def Stage.left (ar : Set Point → ℝ) {α : Circle} {o : Point} {k : ℕ}
    (s : Stage α o k) : ℝ :=
  segs ar α o s.L (gonN k + 3)

section
variable {α : Circle} {o : Point}

theorem Stage.size_polygon {k : ℕ} (s : Stage α o k) :
    size (polygon (gonN k) s.v) = fan' s.v (gonN k + 3) :=
  (fan'_eq (by simpa using s.gon.1 0)).symm

theorem stage_zero (ho : o.isCentre α) :
    ∃ s : Stage α o 0, ∀ ar : Set Point → ℝ, AreaLike ar → s.left ar < fan' s.v 4 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hac, hbd, hr⟩ := exists_cross o α ho
  obtain ⟨v, L, hG, H⟩ := gon_base a b c d o α ⟨ho, ha, hb, hc, hd, hac, hbd, hr⟩
  exact ⟨⟨v, L, by simpa [IsGon, gonN] using hG, fun ar har => (H ar har).1⟩,
    fun ar har => (H ar har).2⟩

/-- From each polygon the next, by `gon_double`: the triangles `t` on its sides are more
than half the segments that were left. -/
theorem Stage.next (ho : o.isCentre α) {k : ℕ} (s : Stage α o k) :
    ∃ s' : Stage α o (k + 1), ∃ t : ℝ, ∀ ar : Set Point → ℝ, AreaLike ar →
      s.left ar = t + s'.left ar ∧ s'.left ar < t := by
  obtain ⟨w, M, hG, t, h₁, H⟩ := gon_double ho s.gon
  have e : ∟ / 2 ^ k / 2 = ∟ / 2 ^ (k + 1) := by rw [pow_succ]; field_simp
  have eN : gonN (k + 1) + 3 = 2 * (gonN k + 3) := by simp only [gonN]; omega
  rw [e] at hG
  refine ⟨⟨w, M, hG, fun ar har => ?_⟩, t, fun ar har => ⟨?_, ?_⟩⟩
  · rw [eN, h₁, s.rem ar har]
    have : segs ar α o s.L (gonN k + 3) = t + segs ar α o M (2 * (gonN k + 3)) :=
      (H ar har).1
    linarith
  · show segs ar α o s.L (gonN k + 3) = t + segs ar α o M (gonN (k + 1) + 3)
    rw [eN]; exact (H ar har).1
  · show segs ar α o M (gonN (k + 1) + 3) < t
    rw [eN]; exact (H ar har).2

/-- The polygons of 4, 8, 16, … sides in the circle, one after another. -/
noncomputable def stages (ho : o.isCentre α) : (k : ℕ) → Stage α o k
  | 0 => (stage_zero ho).choose
  | k + 1 => (Stage.next ho (stages ho k)).choose

theorem stages_step (ho : o.isCentre α) (k : ℕ) : ∃ t : ℝ,
    ∀ ar : Set Point → ℝ, AreaLike ar →
      (stages ho k).left ar = t + (stages ho (k + 1)).left ar ∧
      (stages ho (k + 1)).left ar < t :=
  (Stage.next ho (stages ho k)).choose_spec

theorem Stage.left_nonneg (har : AreaLike ar) (ho : o.isCentre α) {k : ℕ}
    (s : Stage α o k) : 0 ≤ s.left ar := segs_nonneg har ho _ _

theorem stages_left_pos (har : AreaLike ar) (ho : o.isCentre α) (k : ℕ) :
    0 < (stages ho k).left ar := by
  obtain ⟨t, H⟩ := stages_step ho k
  have := (stages ho (k + 1)).left_nonneg har ho
  have := H ar har
  linarith

/-- The `k`th polygon is less than the circle. -/
theorem stage_lt (har : AreaLike ar) (ho : o.isCentre α) (k : ℕ) :
    size (polygon (gonN k) (stages ho k).v) < ar (disc α) := by
  have h₁ := (stages ho k).rem ar har
  have h₂ : 0 < segs ar α o (stages ho k).L (gonN k + 3) := stages_left_pos har ho k
  rw [(stages ho k).size_polygon]
  linarith

/-- Exhaustion: cutting the circumferences in half continually, there is left about the
polygon less than any given area `e`. The square is more than half the circle, the
triangles on its sides more than half the segments about it, and so on: Prop. 10.1. -/
theorem exhaust_stage (har : AreaLike ar) (ho : o.isCentre α) (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, ar (disc α) - size (polygon (gonN k) (stages ho k).v) < e := by
  have hl₀ : (stages ho 0).left ar < fan' (stages ho 0).v 4 :=
    (stage_zero ho).choose_spec ar har
  have l₀ := stages_left_pos har ho 0
  have hr₀ : ar (disc α) = fan' (stages ho 0).v 4 + (stages ho 0).left ar :=
    (stages ho 0).rem ar har
  -- the circle, and what is left about each polygon
  let y : ℕ → ℝ := fun n => match n with
    | 0 => ar (disc α)
    | k + 1 => (stages ho k).left ar
  have hy : ∀ n, 0 < y n := by
    intro n
    cases n with
    | zero => show 0 < ar (disc α); linarith
    | succ k => exact stages_left_pos har ho k
  have result : ∀ k, (stages ho k).left ar < e →
      ∃ k : ℕ, ar (disc α) - size (polygon (gonN k) (stages ho k).v) < e := by
    intro k hk
    refine ⟨k, ?_⟩
    rw [(stages ho k).size_polygon]
    have h₁ := (stages ho k).rem ar har
    have h₃ : segs ar α o (stages ho k).L (gonN k + 3) < e := hk
    linarith
  by_cases hlt : e < ar (disc α)
  · let x : ℕ → Area := fun n => Kind.of (y n) (hy n)
    have hstep : ∀ n, ∃ t, x (n + 1) + t = x n ∧ x (n + 1) < t := by
      intro n
      cases n with
      | zero =>
        refine ⟨Kind.of (fan' (stages ho 0).v 4) (by linarith), ?_,
          Kind.of_lt.mpr hl₀⟩
        show Kind.of _ _ + Kind.of _ _ = Kind.of _ _
        rw [Kind.of_add]
        exact Kind.of_inj.mpr (by
          show (stages ho 0).left ar + _ = ar (disc α); linarith)
      | succ k =>
        obtain ⟨t, H⟩ := stages_step ho k
        obtain ⟨h₁, h₂⟩ := H ar har
        have ht : 0 < t := by have := (stages ho (k + 1)).left_nonneg har ho; linarith
        refine ⟨Kind.of t ht, ?_, Kind.of_lt.mpr h₂⟩
        show Kind.of _ _ + Kind.of _ _ = Kind.of _ _
        rw [Kind.of_add]
        exact Kind.of_inj.mpr (by
          show (stages ho (k + 1)).left ar + t = (stages ho k).left ar; linarith)
    obtain ⟨n, hn⟩ := Elements.Book10.proposition_1 (a := x 0) (c := Kind.of e he)
      (Kind.of_lt.mpr hlt) x rfl hstep
    have hn' : y n < e := Kind.of_lt.mp hn
    cases n with
    | zero => exact absurd hn' (not_lt.mpr hlt.le)
    | succ k => exact result k hn'
  · exact result 0 (by linarith)

/-- The polygon of `4 · 2ᵏ` sides in a circle is less than the circle. -/
theorem exists_gon (har : AreaLike ar) (ho : o.isCentre α) (k : ℕ) :
    ∃ (v : ℕ → Point) (L : ℕ → Line),
      IsGon α o k v L ∧ size (polygon (gonN k) v) < ar (disc α) :=
  ⟨(stages ho k).v, (stages ho k).L, (stages ho k).gon, stage_lt har ho k⟩

/-- `exhaust_stage`, the polygon being named. -/
theorem exhaust_circle (har : AreaLike ar) (ho : o.isCentre α) (e : ℝ) (he : 0 < e) :
    ∃ (k : ℕ) (v : ℕ → Point) (L : ℕ → Line), IsGon α o k v L ∧
      size (polygon (gonN k) v) < ar (disc α) ∧
      ar (disc α) - size (polygon (gonN k) v) < e := by
  obtain ⟨k, hk⟩ := exhaust_stage har ho e he
  exact ⟨k, (stages ho k).v, (stages ho k).L, (stages ho k).gon, stage_lt har ho k, hk⟩

end

/-- A straight line of space is its parts together [C.N. 2, as System E's `between_if`].
-/
theorem dist_between : ∀ (a b c : Space.Point), Space.between a b c →
    Space.dist a b + Space.dist b c = Space.dist a c := by
  intro a b c h
  obtain ⟨L, ha, hc⟩ := Space.line_from_points a c (by euclid_finish)
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply between_if a' b' c'
  euclid_finish

end Elements.Book12
