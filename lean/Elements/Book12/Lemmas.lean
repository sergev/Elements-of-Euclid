import Elements.Book12.Axioms

/-
Book 12's lemmas: figures as sets of points. A triangle is on one side of a straight
line when its angles are; from this, what is contained in what, and how a figure is cut.
-/

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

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

/-- A triangle is on one side of a straight line, or on it, when its angles are. -/
theorem triangle_side : ∀ (a b c p s : Point) (AB BC CA M : Line),
    formTriangle a b c AB BC CA ∧ (p.onLine AB ∨ p.sameSide c AB) ∧
    (p.onLine BC ∨ p.sameSide a BC) ∧ (p.onLine CA ∨ p.sameSide b CA) ∧
    (a.onLine M ∨ a.sameSide s M) ∧ (b.onLine M ∨ b.sameSide s M) ∧
    (c.onLine M ∨ c.sameSide s M) → p.onLine M ∨ p.sameSide s M := by
  rintro a b c p s AB BC CA M ⟨T, h₁, h₂, h₃, ha, hb, hc⟩
  by_cases hp : p = a
  · rw [hp]; exact ha
  obtain ⟨y, hy, hpy⟩ := triangle_ray a b c p AB BC CA ⟨T, h₁, h₂, h₃, hp⟩
  have hy' : y.onLine M ∨ y.sameSide s M := by
    rcases hy with rfl | rfl | hy
    · exact hb
    · exact hc
    · exact between_side b c y s M ⟨hb, hc, hy⟩
  rcases hpy with rfl | hpy
  · exact hy'
  · exact between_side a y p s M ⟨ha, hy', hpy⟩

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

/-! Areas -/

/-- A straight line has points on both sides. -/
theorem exists_opposite : ∀ L : Line, ∃ s t : Point, s.opposingSides t L := by
  intro L
  euclid_apply (line_nonempty L) as a
  euclid_apply (exists_distincts_points_on_line L a) as b
  euclid_apply (Elements.Book1.proposition_1 a b L) as s
  euclid_apply (exists_point_opposite L s) as t
  exact ⟨s, t, by euclid_finish⟩

theorem bounded_disc (α : Circle) : Bounded (disc α) := ⟨α, subset_rfl⟩

theorem Bounded.mono {S T : Set Point} (hT : Bounded T) (h : S ⊆ T) : Bounded S :=
  hT.imp fun _ hα => h.trans hα

/-- A figure on a straight line has no area: cut by the line, it is twice itself. -/
theorem area_on_line (S : Set Point) (L : Line) (hS : Bounded S)
    (h : ∀ p ∈ S, p.onLine L) : areaOf S = 0 := by
  obtain ⟨s, t, hst⟩ := exists_opposite L
  have h₁ := area_cut S L s t hS hst
  have e : ∀ u, S ∩ halfPlane L u = S := fun u =>
    Set.inter_eq_left.mpr fun p hp => Or.inl (h p hp)
  rw [e, e] at h₁
  linarith

/-- An area is not negative. -/
theorem area_nonneg (S : Set Point) (hS : Bounded S) : 0 ≤ areaOf S := by
  obtain ⟨a, -⟩ := arbitrary_point
  obtain ⟨b, hab⟩ := distinct_points a
  obtain ⟨L, -⟩ := line_from_points a b hab
  have h₀ : areaOf ∅ = 0 :=
    area_on_line ∅ L (hS.mono (Set.empty_subset _)) (fun p hp => hp.elim)
  have := area_mono ∅ S hS (Set.empty_subset _)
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
  exact ⟨α, triangle_subset T (convex_disc α) (Or.inl h₁) (Or.inl h₂) (Or.inl h₃)⟩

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

/-- The area of a quadrilateral is the two triangles on its diameter [C.N. 2]. -/
theorem area_quadrangle : ∀ (a b c d : Point) (AB BC CD DA : Line),
    quadrilateral a b c d AB BC CD DA → Bounded (quadrangle a b c d AB BC CD DA) →
    areaOf (quadrangle a b c d AB BC CD DA) = size (□a:b:c:d) := by
  intro a b c d AB BC CD DA Q hQ
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  have hbd : b.opposingSides d AC := by euclid_finish
  have T₁ : formTriangle a b c AB BC AC := by euclid_finish
  have T₂ : formTriangle a c d AC CD DA := by euclid_finish
  have e₁ : quadrangle a b c d AB BC CD DA ∩ halfPlane AC b =
      triangle a b c AB BC AC := by
    apply Set.Subset.antisymm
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
  have e₂ : quadrangle a b c d AB BC CD DA ∩ halfPlane AC d =
      triangle a c d AC CD DA := by
    apply Set.Subset.antisymm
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
  rw [area_cut _ AC b d hQ hbd, e₁, e₂, area_triangle _ _ _ _ _ _ T₁,
    area_triangle _ _ _ _ _ _ T₂, size_quadrilateral]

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
theorem area_cut_segment {X : Set Point} {α : Circle} {L : Line} {c s : Point}
    (hX : X ⊆ disc α) (hcs : c.opposingSides s L) (h : segment α L s ⊆ X) :
    areaOf X = areaOf (X ∩ halfPlane L c) + areaOf (segment α L s) := by
  have e : X ∩ halfPlane L s = segment α L s :=
    Set.Subset.antisymm (fun p hp => ⟨hX hp.1, hp.2⟩) fun p hp => ⟨h hp, hp.2⟩
  rw [area_cut X L c s ((bounded_disc α).mono hX) hcs, e]

/-- What is on the side of `s` of `L`, or on `L`, is not on the other side. -/
theorem not_sameSide_of_mem {L : Line} {p s t : Point} (h : p ∈ halfPlane L s)
    (hst : t.opposingSides s L) : ¬ p.sameSide t L := by
  rcases h with h | h <;> euclid_finish

/-- A circle is the quadrilateral inscribed in it and the four segments on its sides
[C.N. 2]: `s₁`, …, `s₄` are beyond `ab`, `bc`, `cd`, `da`. -/
theorem disc_quadrilateral : ∀ (a b c d s₁ s₂ s₃ s₄ : Point) (AB BC CD DA : Line)
    (α : Circle), quadrilateral a b c d AB BC CD DA ∧ inscribedQuadrilateral a b c d α ∧
    c.opposingSides s₁ AB ∧ d.opposingSides s₂ BC ∧ a.opposingSides s₃ CD ∧
    b.opposingSides s₄ DA →
    areaOf (disc α) = size (□a:b:c:d) + areaOf (segment α AB s₁) +
      areaOf (segment α BC s₂) + areaOf (segment α CD s₃) + areaOf (segment α DA s₄) := by
  rintro a b c d s₁ s₂ s₃ s₄ AB BC CD DA α ⟨Q, I, o₁, o₂, o₃, o₄⟩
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
  have c₁ := area_cut_segment (X := disc α) subset_rfl o₁ (sd AB s₁)
  have c₂ := area_cut_segment (X := disc α ∩ halfPlane AB c) Set.inter_subset_left o₂
    (fun p hp => ⟨hp.1, t₂₁ hp⟩)
  have c₃ := area_cut_segment (X := disc α ∩ halfPlane AB c ∩ halfPlane BC d)
    (fun p hp => hp.1.1) o₃ (fun p hp => ⟨⟨hp.1, t₃₁ hp⟩, t₃₂ hp⟩)
  have c₄ := area_cut_segment
    (X := disc α ∩ halfPlane AB c ∩ halfPlane BC d ∩ halfPlane CD a)
    (fun p hp => hp.1.1.1) o₄ (fun p hp => ⟨⟨⟨hp.1, t₄₁ hp⟩, t₄₂ hp⟩, t₄₃ hp⟩)
  -- what is left is the quadrilateral
  have hq : quadrangle a b c d AB BC CD DA ⊆ disc α :=
    quadrangle_subset a b c d AB BC CD DA _ Q (convex_disc α) ha hb hc hd
  have e : disc α ∩ halfPlane AB c ∩ halfPlane BC d ∩ halfPlane CD a ∩ halfPlane DA b =
      quadrangle a b c d AB BC CD DA :=
    Set.Subset.antisymm (fun p hp => ⟨⟨⟨hp.1.1.1.2, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩)
      fun p hp => ⟨⟨⟨⟨hq hp, hp.1.1.1⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩
  rw [e, area_quadrangle a b c d AB BC CD DA Q ((bounded_disc α).mono hq)] at c₄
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
theorem area_lt_of_corner {S T : Set Point} {M : Line} {u v x y z : Point}
    {XY YZ ZX : Line} (hT : Bounded T) (hST : S ⊆ T) (huv : u.opposingSides v M)
    (hS : S ⊆ halfPlane M u) (D : formTriangle x y z XY YZ ZX)
    (hD : triangle x y z XY YZ ZX ⊆ T ∩ halfPlane M v) : areaOf S < areaOf T := by
  have h₁ := area_cut T M u v hT huv
  have h₂ := area_mono S (T ∩ halfPlane M u) (hT.mono Set.inter_subset_left)
    fun p hp => ⟨hST hp, hS hp⟩
  have h₃ := area_mono _ (T ∩ halfPlane M v) (hT.mono Set.inter_subset_left) hD
  rw [area_triangle x y z XY YZ ZX D] at h₃
  have := area_triangle_pos x y z XY YZ ZX D
  linarith

/-- The segment of a circle on `ab` is in the triangle made by `ab` and the straight
lines touching the circle at `a`, `b`, which meet at `f`, and is less: the straight line
touching the circle between `o` and `f` cuts off a triangle at `f`. -/
theorem segment_lt_corner : ∀ (a b f o : Point) (AB TA TB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    TA.touchesCircleAt α a ∧ TB.touchesCircleAt α b ∧ f.onLine TA ∧ f.onLine TB ∧
    ¬ f.onLine AB →
    areaOf (segment α AB f) < Triangle.area △a:b:f := by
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
  have := area_lt_of_corner (S := segment α AB f) hT
    (fun p hp => ⟨⟨hp.2, s₂ hp.1⟩, s₁ hp.1⟩) hof
    (fun p hp => disc_subset_tangent m o TM α ⟨by euclid_finish, ho⟩ hp.1) D
    (fun p hp => ⟨triangle_subset D cT (cT b f y vb vf hy) vf (cT a f x va vf hx) hp,
      hp.2⟩)
  rwa [area_triangle a b f AB TB TA T] at this

/-- The segment on a side `ab` of the square inscribed in a circle is less than
the triangle `oab` at the centre: the straight lines touching the circle at `a`, `b`
make with the radii a square [Prop. 4.7]. -/
theorem segment_lt_quarter : ∀ (a b o s : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    ∠ a:o:b = ∟ ∧ s.opposingSides o AB →
    areaOf (segment α AB s) < Triangle.area △o:a:b := by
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
  have h₃ := segment_lt_corner a b f o AB TA TB α (by euclid_finish)
  have e : segment α AB s = segment α AB f := by
    unfold segment
    rw [halfPlane_congr (L := AB) (s := s) (t := f) (by euclid_finish)]
  rw [e]
  linarith

/-- The square inscribed in a circle, on two diameters `ac`, `bd` at right angles [Prop.
4.6], is greater than half the circle: each segment is less than the triangle at the
centre on its side. -/
theorem square_gt_half : ∀ (a b c d o : Point) (AB BC CD DA : Line) (α : Circle),
    o.isCentre α ∧ inscribedQuadrilateral a b c d α ∧ between a o c ∧ between b o d ∧
    ∠ a:o:b = ∟ ∧ distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧
    distinctPointsOnLine c d CD ∧ distinctPointsOnLine d a DA →
    quadrilateral a b c d AB BC CD DA ∧
    areaOf (disc α) < size (□a:b:c:d) + size (□a:b:c:d) := by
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
  have k := disc_quadrilateral a b c d s₁ s₂ s₃ s₄ AB BC CD DA α
    ⟨Q, I, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  have k₁ := segment_lt_quarter a b o s₁ AB α ⟨ho, I.1, I.2.1, hAB, hr, h₁⟩
  have k₂ := segment_lt_quarter b c o s₂ BC α ⟨ho, I.2.1, I.2.2.1, hBC, r₁.1, h₂⟩
  have k₃ := segment_lt_quarter c d o s₃ CD α ⟨ho, I.2.2.1, I.2.2.2, hCD, r₁.2.1, h₃⟩
  have k₄ := segment_lt_quarter d a o s₄ DA α ⟨ho, I.2.2.2, I.1, hDA, r₁.2.2, h₄⟩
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
theorem triangle_gt_half : ∀ (a b m o : Point) (AB : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ m.onCircle α ∧
    distinctPointsOnLine a b AB ∧ |(a─m)| = |(m─b)| ∧ m.opposingSides o AB →
    areaOf (segment α AB m) < Triangle.area △a:b:m + Triangle.area △a:b:m := by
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
  have hS : Bounded (segment α AB m) := (bounded_disc α).mono Set.inter_subset_left
  -- cut it by the diameter `a'b`
  have c := area_cut (segment α AB m) X a b' hS hopp'
  have m₁ := area_mono (segment α AB m ∩ halfPlane X a) (triangle a' a b P AB X)
    (bounded_triangle a' a b P AB X T₃) fun p hp => ⟨⟨i₂ hp.1, e₁ ▸ hp.1.2⟩, hp.2⟩
  rw [area_triangle a' a b P AB X T₃] at m₁
  have cT := convex_triangle a' b b' X Q TM
  obtain ⟨va, vb, vb'⟩ := mem_triangle a' b b' X Q TM T₄
  have vy := cT b' m y vb' (cT a' b' m va vb' s₂) s₈
  have m₂ := area_lt_of_corner (S := segment α AB m ∩ halfPlane X b')
    (bounded_triangle a' b b' X Q TM T₄)
    (fun p hp => ⟨⟨hp.2, e₂ ▸ i₃ hp.1⟩, i₁ hp.1.1⟩)
    (by euclid_finish : o.opposingSides b' TB)
    (fun p hp => disc_subset_tangent b o TB α ⟨hTB, ho⟩ hp.1.1) D
    (fun p hp => ⟨triangle_subset D cT vb' vb vy hp,
      hp.1.2⟩)
  rw [area_triangle a' b b' X Q TM T₄] at m₂
  have := area_symm_1 a b m
  linarith

/-- A triangle with its angles in a circle, or on it, is in the circle. -/
theorem triangle_subset_disc {a b c : Point} {AB BC CA : Line} {α : Circle}
    (T : formTriangle a b c AB BC CA) (ha : a ∈ disc α) (hb : b ∈ disc α)
    (hc : c ∈ disc α) : triangle a b c AB BC CA ⊆ disc α :=
  triangle_subset T (convex_disc α) ha hb hc

/-- The triangle on the base `ab` of a segment, with its vertex `m` on the
circumference, is in the segment. -/
theorem triangle_subset_segment : ∀ (a b m : Point) (AB BM MA : Line) (α : Circle),
    formTriangle a b m AB BM MA → a.onCircle α → b.onCircle α → m.onCircle α →
    triangle a b m AB BM MA ⊆ segment α AB m := by
  intro a b m AB BM MA α T ha hb hm p hp
  exact ⟨triangle_subset_disc T (Or.inr ha) (Or.inr hb) (Or.inr hm) hp, hp.1.1⟩

/-! Solids -/

theorem sbounded_sphere (o : Space.Point) (r : ℝ) : SBounded (sphere o r) :=
  ⟨o, r, subset_rfl⟩

theorem SBounded.mono {S T : Set Space.Point} (hT : SBounded T) (h : S ⊆ T) :
    SBounded S :=
  let ⟨o, r, hr⟩ := hT; ⟨o, r, h.trans hr⟩

/-- A solid on a plane has no volume: cut by the plane, it is twice itself. -/
theorem volume_on_plane (S : Set Space.Point) (π : Space.Plane) (hS : SBounded S)
    (h : ∀ p ∈ S, p.onPlane π) : volumeOf S = 0 := by
  obtain ⟨s, hs⟩ := Space.point_off_plane π
  obtain ⟨t, ht, hst⟩ := Space.point_opposite s π hs
  have h₁ := volume_cut S π s t hS hs ht hst
  have e : ∀ u, S ∩ halfSpace π u = S := fun u =>
    Set.inter_eq_left.mpr fun p hp => Or.inl (h p hp)
  rw [e, e] at h₁
  linarith

/-- A volume is not negative. -/
theorem volume_nonneg (S : Set Space.Point) (hS : SBounded S) : 0 ≤ volumeOf S := by
  obtain ⟨π, -⟩ := Space.arbitrary_plane
  have h₀ : volumeOf ∅ = 0 :=
    volume_on_plane ∅ π (hS.mono (Set.empty_subset _)) (fun p hp => hp.elim)
  have := volume_mono ∅ S hS (Set.empty_subset _)
  linarith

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

/-- A pyramid on a triangle in the base of a cone, with the same apex, is in the cone. -/
theorem pyramid_subset_cone {a b c : Point} {AB BC CA : Line} {α : Circle}
    (t : Space.Point) (π : Space.Plane) (T : formTriangle a b c AB BC CA)
    (ha : a ∈ disc α) (hb : b ∈ disc α) (hc : c ∈ disc α) :
    coneOver t π (triangle a b c AB BC CA) ⊆ cone t π α :=
  coneOver_mono (triangle_subset_disc T ha hb hc)

/-- A prism on a triangle in the base of a cylinder, of the same height, is in the
cylinder. -/
theorem prism_subset_cylinder {a b c : Point} {AB BC CA : Line} {α : Circle}
    (t o : Space.Point) (π : Space.Plane) (T : formTriangle a b c AB BC CA)
    (ha : a ∈ disc α) (hb : b ∈ disc α) (hc : c ∈ disc α) :
    columnOver π t (Space.dist t o) (triangle a b c AB BC CA) ⊆ cylinder t o π α :=
  columnOver_mono (triangle_subset_disc T ha hb hc)

/-! The fourth proportional -/

/-- A fourth proportional to three volumes exists: a fact of the model, as
`Area.fourth`. Euclid's "let it be contrived that as `S` is to the cone, so …". -/
theorem volume_fourth (p q r : Volume) : ∃ s : Volume, Proportion p q r s :=
  Positive.fourth p q r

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

end

end Elements.Book12
