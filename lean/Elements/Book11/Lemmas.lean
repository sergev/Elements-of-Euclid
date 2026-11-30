import Elements.Book11.Definitions

/-
Lemmas for Book 11: lengths in space as magnitudes, and Book 1's triangles in space. Two
triangles anywhere in space are pulled back into System E's plane, each from its own
plane, and Book 1 is applied there.
-/

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- `linarith` over volumes: solids and prisms as their tetrahedra, each tetrahedron the
same in any order of its vertices. -/
macro "volume_linarith" : tactic => `(tactic|
  (simp only [size_solid, size_prism, Space.volume_symm_1, Space.volume_symm_2,
    Space.volume_symm_3] at *
   linarith))

theorem dist_pos {a b : Space.Point} (h : a ≠ b) : 0 < Space.dist a b :=
  lt_of_le_of_ne (Space.dist_nonneg a b) fun h' => h (Space.dist_zero a b h'.symm)

/-- The length of the straight line `ab` in space, `a ≠ b`. -/
noncomputable def len (a b : Space.Point) (h : a ≠ b) : Length := ⟨_, dist_pos h⟩

/-! The rules of `π.over` as terms, from the points: `oa.dist ob`, `oa.pull_on oL h`. -/

section
variable {π : Space.Plane} {a' b' c' : Point} {a b c : Space.Point} {L' : Line}
  {L : Space.Line}

theorem _root_.Space.Plane.over.pull_ne (oa : π.over a' a) (ob : π.over b' b) (h : a ≠ b) :
    a' ≠ b' := fun e => h (Space.over_unique π a' a b ⟨oa, e ▸ ob⟩)

theorem _root_.Space.Plane.over.push_ne (oa : π.over a' a) (ob : π.over b' b)
    (h : a' ≠ b') : a ≠ b := fun e => h (Space.over_inj π a' b' b ⟨e ▸ oa, ob⟩)

theorem _root_.Space.Plane.over.pull_on (oa : π.over a' a) (oL : π.overLine L' L)
    (h : a.onLine L) : a'.onLine L' := Space.over_on_line' π a' L' a L ⟨oa, oL, h⟩

theorem _root_.Space.Plane.over.push_on (oa : π.over a' a) (oL : π.overLine L' L)
    (h : a'.onLine L') : a.onLine L := Space.over_on_line π a' L' a L ⟨oa, oL, h⟩

theorem _root_.Space.Plane.over.pull_off (oa : π.over a' a) (oL : π.overLine L' L)
    (h : ¬ a.onLine L) : ¬ a'.onLine L' := fun h' => h (oa.push_on oL h')

theorem _root_.Space.Plane.over.push_off (oa : π.over a' a) (oL : π.overLine L' L)
    (h : ¬ a'.onLine L') : ¬ a.onLine L := fun h' => h (oa.pull_on oL h')

theorem _root_.Space.Plane.over.pull_between (oa : π.over a' a) (ob : π.over b' b)
    (oc : π.over c' c) (h : Space.between a b c) : between a' b' c' :=
  Space.over_between' π a' b' c' a b c ⟨oa, ob, oc, h⟩

theorem _root_.Space.Plane.over.push_between (oa : π.over a' a) (ob : π.over b' b)
    (oc : π.over c' c) (h : between a' b' c') : Space.between a b c :=
  Space.over_between π a' b' c' a b c ⟨oa, ob, oc, h⟩

theorem _root_.Space.Plane.over.dist (oa : π.over a' a) (ob : π.over b' b) :
    Space.dist a b = |(a'─b')| := Space.over_dist π a' b' a b ⟨oa, ob⟩

theorem _root_.Space.Plane.over.angle (oa : π.over a' a) (ob : π.over b' b)
    (oc : π.over c' c) : Space.angle a b c = ∠ a':b':c' :=
  Space.over_angle π a' b' c' a b c ⟨oa, ob, oc⟩

end

/-- The end of a straight line at right angles to a plane is not its foot. -/
theorem RightToPlane.ne {a b : Space.Point} {π : Space.Plane} (R : RightToPlane a b π) :
    a ≠ b := fun e => R.2.1 (e ▸ R.1)

/-- A triangle of space, in System E's plane. -/
theorem pull_triangle : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA →
    ∃ (π : Space.Plane) (a' b' c' : Point) (AB' BC' CA' : Line),
      π.over a' a ∧ π.over b' b ∧ π.over c' c ∧ π.overLine AB' AB ∧ π.overLine BC' BC ∧
      π.overLine CA' CA ∧ formTriangle a' b' c' AB' BC' CA' := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
  exact ⟨π, a', b', c', AB', BC', CA', by euclid_finish⟩

/-- Prop. 1.4 for two triangles in space. -/
theorem proposition_1_4 : ∀ (a b c d e f : Space.Point) (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.dist a b = Space.dist d e ∧ Space.dist a c = Space.dist d f ∧
    Space.angle b a c = Space.angle e d f →
    Space.dist b c = Space.dist e f ∧ Space.angle a b c = Space.angle d e f ∧
    Space.angle a c b = Space.angle d f e ∧ Space.area a b c = Space.area d e f := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply pull_triangle d e f DE EF FD as (σ, d', e', f', DE', EF', FD')
  euclid_apply Elements.Book1.proposition_4 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
  euclid_finish

/-- Prop. 1.8 for two triangles in space. -/
theorem proposition_1_8 : ∀ (a b c d e f : Space.Point) (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.dist a b = Space.dist d e ∧ Space.dist a c = Space.dist d f ∧
    Space.dist b c = Space.dist e f → Space.angle b a c = Space.angle e d f := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply pull_triangle d e f DE EF FD as (σ, d', e', f', DE', EF', FD')
  euclid_apply Elements.Book1.proposition_8 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
  euclid_finish

/-- In System E's plane: a point at right angles to a line at `e` is off the line. -/
theorem off_line_of_right : ∀ (f e x : Point) (L : Line),
    e.onLine L ∧ f.onLine L ∧ e ≠ f ∧ x ≠ e ∧ ∠ f:e:x = ∟ → ¬ x.onLine L := by
  euclid_intros
  have h0 := Elements.Book1.right_angle_pos
  euclid_apply line_from_points e x as M
  have h : ∠ x:e:f = ∟ := by euclid_finish
  exact Elements.Book1.not_on_line_of_angle x e f M L
    ⟨by euclid_finish, by rw [h]; exact h0, by rw [h]; linarith⟩ ‹x.onLine L›

/-- In System E's plane: an angle `gde` with `g` off the line `de` is more than nothing
and less than two right angles. -/
theorem angle_between : ∀ (g d e : Point) (L : Line),
    d.onLine L ∧ e.onLine L ∧ d ≠ e ∧ ¬ g.onLine L → 0 < ∠ g:d:e ∧ ∠ g:d:e < ∟ + ∟ := by
  euclid_intros
  have h₁ : 0 < ∠ g:d:e := by euclid_finish
  have h₂ : ∠ g:d:e ≠ ∟ + ∟ := fun h => by
    euclid_apply flat_angle_if g d e
    euclid_finish
  exact ⟨h₁, lt_of_le_of_ne (angle_range (Angle.ofPoints g d e)).2 h₂⟩

/-- A right angle at `e` with the straight line `ea` is a right angle with every point
of that line. -/
theorem right_on_line : ∀ (f e a g : Space.Point) (L : Space.Line),
    e.onLine L ∧ a.onLine L ∧ g.onLine L ∧ a ≠ e ∧ g ≠ e ∧ ¬ f.onLine L ∧
    Space.angle f e a = ∟ → Space.angle f e g = ∟ := by
  euclid_intros
  obtain ⟨π, hL, hf⟩ := Space.plane_from_line L f
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_from_points e' f' as M'
  euclid_apply right_angle_on_lines a' e' f' g' f' L' M'
  euclid_finish

/-- Angles at `a` towards points `g`, `d` on one ray are the same angle. -/
theorem angle_on_ray : ∀ (f a g d : Space.Point) (L : Space.Line),
    a.onLine L ∧ d.onLine L ∧ Space.between a g d ∧ ¬ f.onLine L →
    Space.angle f a g = Space.angle f a d := by
  euclid_intros
  obtain ⟨π, hL, hf⟩ := Space.plane_from_line L f
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_from_points a' f' as M'
  euclid_finish

/-- Angles at `a` towards two points `g`, `d` of one ray from `a` are the same angle. -/
theorem angle_same_ray : ∀ (f a g d : Space.Point) (L : Space.Line),
    a.onLine L ∧ g.onLine L ∧ d.onLine L ∧ g ≠ a ∧ d ≠ a ∧ ¬ Space.between g a d ∧
    ¬ f.onLine L → Space.angle f a g = Space.angle f a d := by
  euclid_intros
  obtain ⟨π, hL, hf⟩ := Space.plane_from_line L f
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_from_points a' f' as M'
  euclid_finish

/-- A straight line `L` of a plane `τ` not meeting the common section `M` of `τ` and
another plane `ω` has its points on one side of `ω`. -/
theorem same_side_of_no_meet : ∀ (p q : Space.Point) (L M : Space.Line)
    (τ ω : Space.Plane),
    p.onLine L ∧ q.onLine L ∧ L.inPlane τ ∧ M.inPlane τ ∧ M.inPlane ω ∧ τ ≠ ω ∧
    (∀ x : Space.Point, x.onLine L → ¬ x.onLine M) → p.sameSide q ω := by
  intro p q L M τ ω ⟨hp, hq, hL, hMτ, hMω, hτω, h⟩
  euclid_apply Space.pull_line M τ as M'
  euclid_apply line_nonempty M' as m'
  euclid_apply exists_distincts_points_on_line M' m' as n'
  euclid_apply Space.push_point m' τ as m
  euclid_apply Space.push_point n' τ as n
  have hpM := h p hp
  have hqM := h q hq
  -- a point of `L` on `ω` would be on both planes, so on their common section
  have off : ∀ x : Space.Point, x.onLine L → ¬ x.onPlane ω := fun x hx hxω => by
    have := h x hx
    euclid_finish
  have hpω := off p hp
  have hqω := off q hq
  by_contra hs
  euclid_apply Space.cross_plane p q ω as x
  have hxL : x.onLine L := by
    by_cases hpq : p = q
    · subst hpq
      euclid_finish
    euclid_apply Space.line_from_points p q as N
    euclid_finish
  exact off x hxL (by euclid_finish)

/-- A point `x` on the ray from a point `e` of a plane through `p` is on `p`'s side. -/
theorem same_side_on_ray : ∀ (x e p : Space.Point) (L : Space.Line) (σ : Space.Plane),
    e.onPlane σ ∧ ¬ p.onPlane σ ∧ e.onLine L ∧ p.onLine L ∧ x.onLine L ∧ x ≠ e ∧
    ¬ Space.between x e p → x.sameSide p σ := by
  intro x e p L σ ⟨heσ, hpσ, he, hp, hx, hxe, hb⟩
  by_cases hxp : x = p
  · subst hxp
    exact Space.same_side_refl x σ hpσ
  obtain ⟨ρ, hL, -⟩ := Space.plane_from_line L p
  euclid_apply Space.pull_point x ρ as x'
  euclid_apply Space.pull_point e ρ as e'
  euclid_apply Space.pull_point p ρ as p'
  euclid_apply Space.pull_line L ρ as L'
  rcases between_points x' e' p' L' (by euclid_finish) with h | h | h
  · exact absurd (Space.over_between ρ x' e' p' x e p ⟨by euclid_finish, by euclid_finish,
      by euclid_finish, h⟩) hb
  · euclid_finish
  · euclid_finish

/-- Prop. 1.13 in space: the angles on either side of a straight line make two right
angles. -/
theorem proposition_1_13 : ∀ (f g e h : Space.Point) (L : Space.Line),
    g.onLine L ∧ h.onLine L ∧ Space.between g e h ∧ ¬ f.onLine L →
    Space.angle g e f + Space.angle f e h = ∟ + ∟ := by
  euclid_intros
  obtain ⟨π, hL, hf⟩ := Space.plane_from_line L f
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_point h π as h'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_from_points e' f' as M'
  euclid_apply Elements.Book1.proposition_13 f' e' h' g' M' L'
  euclid_finish

theorem Parallel.symm {L M : Space.Line} (h : Parallel L M) : Parallel M L := by
  obtain ⟨π, hL, hM, h⟩ := h
  exact ⟨π, hM, hL, fun p hpM hpL => h p hpL hpM⟩

/-- Straight lines of a plane that don't meet are parallel in System E's plane. -/
theorem pull_parallel : ∀ (L M : Space.Line) (L' M' : Line) (π : Space.Plane),
    π.overLine L' L ∧ π.overLine M' M ∧ (∀ p : Space.Point, p.onLine L → ¬ p.onLine M) →
    ¬ L'.intersectsLine M' := by
  intro L M L' M' π ⟨hL, hM, h⟩ hLM
  euclid_apply intersection_lines L' M' hLM as q'
  euclid_apply Space.push_point q' π as q
  exact h q (by euclid_finish) (by euclid_finish)

/-- Parallel straight lines of System E's plane don't meet in space. -/
theorem push_parallel : ∀ (L M : Space.Line) (L' M' : Line) (π : Space.Plane),
    π.overLine L' L ∧ π.overLine M' M ∧ L ≠ M ∧ ¬ L'.intersectsLine M' →
    ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := by
  intro L M L' M' π ⟨hL, hM, hLM, h⟩ p hpL hpM
  euclid_apply Space.pull_point p π as p'
  euclid_finish

/-- Points of a plane `π` on one side of a plane `σ` are on one side of their common
section, in System E's plane. -/
theorem pull_same_side : ∀ (p q : Space.Point) (L : Space.Line) (p' q' : Point)
    (L' : Line) (π σ : Space.Plane),
    π.over p' p ∧ π.over q' q ∧ π.overLine L' L ∧ L.inPlane σ ∧ p.sameSide q σ →
    p'.sameSide q' L' := by
  intro p q L p' q' L' π σ ⟨hp, hq, hL, hLσ, hpq⟩
  have hpσ := (Space.same_side_not_on p q σ hpq).1
  have hqσ := (Space.same_side_not_on p q σ hpq).2
  by_cases hpq' : p = q
  · subst hpq'
    have := Space.over_inj π p' q' p ⟨hp, hq⟩
    subst this
    euclid_assert ¬ p.onLine L
    euclid_assert ¬ p'.onLine L'
    euclid_finish
  by_contra h
  euclid_assert ¬ p.onLine L
  euclid_assert ¬ p'.onLine L'
  euclid_assert ¬ q.onLine L
  euclid_assert ¬ q'.onLine L'
  euclid_apply line_from_points p' q' as M'
  euclid_apply intersection_lines_opposing p' q' L' M'
  euclid_apply intersection_lines L' M' as x'
  euclid_apply Elements.Book6.between_of_opposite p' x' q' L' M'
  euclid_apply Space.push_point x' π as x
  euclid_assert Space.between p x q
  euclid_assert x.onPlane σ
  euclid_finish

/-- Prop. 1.12 in space: the perpendicular from `a` to a straight line `L`, at right
angles with all of `L`. -/
theorem proposition_1_12 : ∀ (a : Space.Point) (L : Space.Line), ¬ a.onLine L →
    ∃ h : Space.Point, h.onLine L ∧
      ∀ x : Space.Point, x.onLine L → x ≠ h → Space.angle a h x = ∟ := by
  intro a L ha
  obtain ⟨σ, hL, haσ⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply line_nonempty L' as b'
  euclid_apply exists_distincts_points_on_line L' b' as c'
  euclid_apply Space.push_point b' σ as b
  euclid_apply Space.push_point c' σ as c
  obtain ⟨h', hh', hr | hr⟩ := Elements.Book1.proposition_12 b' c' a' L'
    (by euclid_finish)
  · euclid_apply Space.push_point h' σ as h
    refine ⟨h, by euclid_finish, fun x hx hxh => ?_⟩
    have : Space.angle a h b = ∟ := by euclid_finish
    euclid_apply right_on_line a h b x L
    euclid_finish
  · euclid_apply Space.push_point h' σ as h
    refine ⟨h, by euclid_finish, fun x hx hxh => ?_⟩
    have : Space.angle a h c = ∟ := by euclid_finish
    euclid_apply right_on_line a h c x L
    euclid_finish

/-- Prop. 1.11 in space: in a plane `π`, a straight line at right angles to a straight
line `L` of it, at its point `d`. -/
theorem proposition_1_11 : ∀ (d : Space.Point) (L : Space.Line) (π : Space.Plane),
    L.inPlane π ∧ d.onLine L →
    ∃ e : Space.Point, e.onPlane π ∧ ¬ e.onLine L ∧
      ∀ x : Space.Point, x.onLine L → x ≠ d → Space.angle e d x = ∟ := by
  intro d L π ⟨hL, hd⟩
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_line L π as L'
  euclid_apply exists_distincts_points_on_line L' d' as b'
  euclid_apply extend_point L' b' d' as c'
  euclid_apply Elements.Book1.proposition_11 b' c' d' L' as e'
  euclid_apply Space.push_point e' π as e
  euclid_apply Space.push_point b' π as b
  refine ⟨e, by euclid_finish, by euclid_finish, fun x hx hxd => ?_⟩
  have : Space.angle e d b = ∟ := by euclid_finish
  euclid_apply right_on_line e d b x L
  euclid_finish

/-- Prop. 1.31 in space: in a plane `π`, through a point `f` off a straight line `L` of
it, a straight line parallel to `L`. -/
theorem proposition_1_31 : ∀ (f : Space.Point) (L : Space.Line) (π : Space.Plane),
    L.inPlane π ∧ f.onPlane π ∧ ¬ f.onLine L →
    ∃ M : Space.Line, M.inPlane π ∧ f.onLine M ∧
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := by
  intro f L π ⟨hL, hf, hfL⟩
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_nonempty L' as b'
  euclid_apply exists_distincts_points_on_line L' b' as c'
  obtain ⟨M', hfM, hM⟩ := Elements.Book1.proposition_31 f' b' c' L' (by euclid_finish)
  euclid_apply Space.push_line M' π as M
  refine ⟨M, by euclid_finish, by euclid_finish, fun p hpL hpM => ?_⟩
  euclid_apply push_parallel L M L' M' π
  euclid_finish

/-- A proportion holds of figures of the same sizes. -/
theorem Proportional.of_size {X Y Z W X' Y' Z' W' K L : Type} [Magnitude K] [Kind K]
    [Magnitude L] [Kind L] [Figure X K] [Figure Y K] [Figure Z L] [Figure W L]
    [Figure X' K] [Figure Y' K] [Figure Z' L] [Figure W' L] {p : X} {q : Y} {r : Z}
    {s : W} {p' : X'} {q' : Y'} {r' : Z'} {s' : W'} (h : p ∶ q ∷ r ∶ s)
    (h₁ : size p = size p') (h₂ : size q = size q') (h₃ : size r = size r')
    (h₄ : size s = size s') : p' ∶ q' ∷ r' ∶ s' := by
  obtain ⟨hp, hq, hr, hs, h⟩ := h
  refine ⟨h₁ ▸ hp, h₂ ▸ hq, h₃ ▸ hr, h₄ ▸ hs, ?_⟩
  rwa [← mag_congr (hp := hp) h₁, ← mag_congr (hp := hq) h₂, ← mag_congr (hp := hr) h₃,
    ← mag_congr (hp := hs) h₄]

/-- A straight line `bg` at right angles to one of two parallels `GH` is at right angles
to the other, `AB` [Prop. 1.29]. -/
theorem right_of_parallel : ∀ (b g : Space.Point) (AB GH : Space.Line),
    Parallel AB GH ∧ b.onLine AB ∧ g.onLine GH ∧
    (∀ x : Space.Point, x.onLine GH → x ≠ g → Space.angle b g x = ∟) →
    ∀ y : Space.Point, y.onLine AB → y ≠ b → Space.angle g b y = ∟ := by
  rintro b g AB GH ⟨⟨ρ, hAB, hGH, hpar⟩, hb, hg, hR⟩ y hy hyb
  have hbGH := hpar b hb
  have hyGH := hpar y hy
  euclid_apply Space.line_from_points b g as BG
  euclid_apply Space.pull_point b ρ as b'
  euclid_apply Space.pull_point g ρ as g'
  euclid_apply Space.pull_point y ρ as y'
  euclid_apply Space.pull_line AB ρ as AB'
  euclid_apply Space.pull_line GH ρ as GH'
  euclid_apply Space.pull_line BG ρ as BG'
  euclid_apply pull_parallel AB GH AB' GH' ρ
  euclid_apply point_on_line_same_side BG' GH' y' as h'
  euclid_apply Space.push_point h' ρ as h
  have := hR h (by euclid_finish) (by euclid_finish)
  euclid_apply extend_point AB' y' b' as x'
  euclid_apply extend_point GH' h' g' as z'
  euclid_apply extend_point BG' g' b' as w'
  euclid_apply extend_point BG' b' g' as v'
  euclid_apply Elements.Book1.proposition_29 x' y' z' h' w' v' b' g' AB' GH' BG'
  euclid_finish

/-- A straight line at right angles to a plane is so from any of its points `g`. -/
theorem RightToPlane.of_on_line : ∀ (a b g : Space.Point) (L : Space.Line)
    (π : Space.Plane),
    RightToPlane a b π ∧ a.onLine L ∧ b.onLine L ∧ g.onLine L ∧ g ≠ b →
    RightToPlane g b π := by
  rintro a b g L π ⟨⟨hb, ha, hR⟩, haL, hbL, hgL, hgb⟩
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have off : ∀ x : Space.Point, x.onPlane π → x ≠ b → ¬ x.onLine L := fun x hx hxb hxL =>
    ha (by euclid_finish)
  refine ⟨hb, fun hg => off g hg hgb hgL, fun x hx hxb => ?_⟩
  have h₁ := hR x hx hxb
  have h₂ : Space.angle x b a = ∟ := by euclid_finish
  have := right_on_line x b a g L ⟨hbL, haL, hgL, hab, hgb, off x hx hxb, h₂⟩
  euclid_finish

/-- Straight lines `ab`, `gf` of a plane at right angles to its straight line `L` are
parallel [Prop. 1.28]. -/
theorem parallel_of_right : ∀ (a b g f : Space.Point) (AB FG L : Space.Line)
    (σ : Space.Plane),
    AB.inPlane σ ∧ FG.inPlane σ ∧ L.inPlane σ ∧ a.onLine AB ∧ b.onLine AB ∧
    g.onLine FG ∧ f.onLine FG ∧ b.onLine L ∧ f.onLine L ∧ b ≠ f ∧ ¬ a.onLine L ∧
    ¬ g.onLine L ∧ Space.angle a b f = ∟ ∧ Space.angle g f b = ∟ → Parallel AB FG := by
  euclid_intros
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_point b σ as b'
  euclid_apply Space.pull_point f σ as f'
  euclid_apply Space.pull_point g σ as g₀'
  euclid_apply Space.pull_line AB σ as AB'
  euclid_apply Space.pull_line FG σ as FG'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply point_on_line_same_side L' FG' a' as g'
  euclid_apply Space.push_point g' σ as g₂
  euclid_apply right_on_line b f g g₂ FG
  euclid_apply extend_point AB' a' b' as x'
  euclid_apply extend_point FG' g' f' as y'
  euclid_apply extend_point L' f' b' as z'
  euclid_apply extend_point L' b' f' as w'
  euclid_apply Elements.Book1.proposition_28 x' a' y' g' z' w' b' f' AB' FG' L'
  refine ⟨σ, ‹_›, ‹_›, ?_⟩
  euclid_apply push_parallel AB FG AB' FG' σ
  assumption

/-- Prop. 1.25 for two triangles in space. -/
theorem proposition_1_25 : ∀ (a b c d e f : Space.Point) (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.dist a b = Space.dist d e ∧ Space.dist a c = Space.dist d f ∧
    Space.dist b c > Space.dist e f → Space.angle b a c > Space.angle e d f := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply pull_triangle d e f DE EF FD as (σ, d', e', f', DE', EF', FD')
  euclid_apply Elements.Book1.proposition_25 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
  euclid_finish

/-- Prop. 1.20 for a triangle in space. -/
theorem proposition_1_20 : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA →
    Space.dist b a + Space.dist a c > Space.dist b c := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply Elements.Book1.proposition_20 a' b' c' AB' BC' CA'
  euclid_finish

/-- Prop. 1.32 for a triangle in space: its three angles make two right angles. -/
theorem proposition_1_32 : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA →
    Space.angle a b c + Space.angle b c a + Space.angle c a b = ∟ + ∟ := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply extend_point BC' b' c' as d'
  euclid_apply Elements.Book1.proposition_32 a' b' c' d' AB' BC' CA'
  euclid_finish

theorem SolidAngle.swap₁ {a b c d : Space.Point} (h : SolidAngle a b c d) :
    SolidAngle a c b d := fun π ha hc hb => h π ha hb hc

theorem SolidAngle.swap₂ {a b c d : Space.Point} (h : SolidAngle a b c d) :
    SolidAngle a b d c := fun π ha hb hd hc => h π ha hb hc hd

theorem SolidAngle.swap₀ {a b c d : Space.Point} (h : SolidAngle a b c d) :
    SolidAngle b a c d := fun π hb ha hc => h π ha hb hc

/-- The four points of a solid angle are distinct, and no three are on a line. -/
theorem SolidAngle.off_line {a b c d : Space.Point} (h : SolidAngle a b c d)
    (L : Space.Line) (ha : a.onLine L) (hb : b.onLine L) : ¬ c.onLine L := by
  intro hc
  obtain ⟨π, hL, hd⟩ := Space.plane_from_line L d
  exact h π (by euclid_finish) (by euclid_finish) (by euclid_finish) hd

theorem SolidAngle.ne {a b c d : Space.Point} (h : SolidAngle a b c d) : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨π, ha, hc, hd⟩ := Space.plane_from_points a c d
  exact h π ha ha hc hd

/-- The angles of the pyramid `abcd`, with the solid angle at `d`, are distinct. -/
theorem SolidAngle.ne₆ {a b c d : Space.Point} (S : SolidAngle d a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  ⟨S.swap₀.swap₁.ne, S.swap₀.swap₁.swap₀.swap₂.swap₁.ne, S.swap₀.swap₁.swap₂.swap₁.ne, S.ne,
    S.swap₁.ne, S.swap₂.swap₁.ne⟩

/-- An angle `bac` with `c` off the line `ab` is more than nothing and less than two right
angles. -/
theorem angle_pos : ∀ (b a c : Space.Point) (L : Space.Line),
    a.onLine L ∧ b.onLine L ∧ a ≠ b ∧ ¬ c.onLine L →
    0 < Space.angle b a c ∧ Space.angle b a c < ∟ + ∟ := by
  euclid_intros
  obtain ⟨π, hL, hc⟩ := Space.plane_from_line L c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line L π as L'
  have h₁ : 0 < ∠ b':a':c' := by euclid_finish
  have h₂ : ∠ b':a':c' ≠ ∟ + ∟ := fun h => by
    euclid_apply flat_angle_if b' a' c'
    euclid_finish
  have h₃ := (angle_range (Angle.ofPoints b' a' c')).2
  have h₄ : Space.angle b a c = ∠ b':a':c' := by euclid_finish
  constructor
  · linarith
  · rw [h₄]
    exact lt_of_le_of_ne h₃ h₂

/-- Prop. 1.47 for a triangle in space, right-angled at `a`. -/
theorem proposition_1_47 : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.angle b a c = ∟ →
    Space.dist b c * Space.dist b c =
      Space.dist b a * Space.dist b a + Space.dist a c * Space.dist a c := by
  euclid_intros
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply Elements.Book1.proposition_47 a' b' c' AB' BC' CA'
  have e₁ : Space.dist b c = |(b'─c')| := by euclid_finish
  have e₂ : Space.dist b a = |(b'─a')| := by euclid_finish
  have e₃ : Space.dist a c = |(a'─c')| := by euclid_finish
  rw [e₁, e₂, e₃]
  assumption

/-- Prop. 1.8 between a triangle in space and one of System E's plane: the angle `lrm` is
`abc` when the sides are equal. -/
theorem angle_of_sides : ∀ (r l m : Space.Point) (RL LM MR : Space.Line) (b a c : Point)
    (BA AC CB : Line),
    Space.formTriangle r l m RL LM MR ∧ formTriangle b a c BA AC CB ∧
    Space.dist r l = |(b─a)| ∧ Space.dist r m = |(b─c)| ∧ Space.dist l m = |(a─c)| →
    Space.angle l r m = ∠ a:b:c := by
  euclid_intros
  euclid_apply pull_triangle r l m RL LM MR as (π, r', l', m', RL', LM', MR')
  euclid_apply Elements.Book1.proposition_8 r' l' m' b a c RL' LM' MR' BA AC CB
  euclid_finish

/-- In a plane, two straight lines `ba`, `bg` at right angles to the same straight line
`L` at the same point `b` are one straight line. -/
theorem on_line_of_right : ∀ (a b g z : Space.Point) (AB L : Space.Line)
    (σ : Space.Plane),
    AB.inPlane σ ∧ L.inPlane σ ∧ g.onPlane σ ∧ a.onLine AB ∧ b.onLine AB ∧ b.onLine L ∧
    z.onLine L ∧ z ≠ b ∧ a ≠ b ∧ g ≠ b ∧ Space.angle a b z = ∟ ∧
    Space.angle g b z = ∟ → g.onLine AB := by
  euclid_intros
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_point b σ as b'
  euclid_apply Space.pull_point g σ as g'
  euclid_apply Space.pull_point z σ as z'
  euclid_apply Space.pull_line AB σ as AB'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply off_line_of_right z' b' a' L'
  euclid_apply off_line_of_right z' b' g' L'
  by_cases hs : g'.sameSide a' L'
  · euclid_apply on_line_of_eq_angle g' AB' b' a' z' L'
    euclid_finish
  · euclid_apply extend_point AB' a' b' as x'
    euclid_apply Elements.Book1.proposition_13 z' b' a' x' L' AB'
    euclid_apply on_line_of_eq_angle g' AB' b' x' z' L'
    euclid_finish

/-- A parallelogram of space, in System E's plane. -/
theorem pull_pgram : ∀ (a b c d : Space.Point) (AB DC AD BC : Space.Line)
    (π : Space.Plane), PgramIn a b c d AB DC AD BC π →
    ∃ (a' b' c' d' : Point) (AB' DC' AD' BC' : Line),
      π.over a' a ∧ π.over b' b ∧ π.over c' c ∧ π.over d' d ∧ π.overLine AB' AB ∧
      π.overLine DC' DC ∧ π.overLine AD' AD ∧ π.overLine BC' BC ∧
      ¬ AB'.intersectsLine DC' ∧ ¬ AD'.intersectsLine BC' := by
  rintro a b c d AB DC AD BC π
    ⟨ha, hb, hd, hc, ha', hd', hb', hc', hab, had, hAB, hDC, hAD, hBC, h₁, h₂⟩
  obtain ⟨a', oa⟩ := Space.pull_point a π (Space.on_plane_of_in_plane a AB π ⟨ha, hAB⟩)
  obtain ⟨b', ob⟩ := Space.pull_point b π (Space.on_plane_of_in_plane b AB π ⟨hb, hAB⟩)
  obtain ⟨c', oc⟩ := Space.pull_point c π (Space.on_plane_of_in_plane c DC π ⟨hc, hDC⟩)
  obtain ⟨d', od⟩ := Space.pull_point d π (Space.on_plane_of_in_plane d DC π ⟨hd, hDC⟩)
  obtain ⟨AB', oAB⟩ := Space.pull_line AB π hAB
  obtain ⟨DC', oDC⟩ := Space.pull_line DC π hDC
  obtain ⟨AD', oAD⟩ := Space.pull_line AD π hAD
  obtain ⟨BC', oBC⟩ := Space.pull_line BC π hBC
  exact ⟨a', b', c', d', AB', DC', AD', BC', oa, ob, oc, od, oAB, oDC, oAD, oBC,
    pull_parallel AB DC AB' DC' π ⟨oAB, oDC, h₁⟩, pull_parallel AD BC AD' BC' π ⟨oAD, oBC, h₂⟩⟩

/-- A parallelogram in a plane is a parallelogram. -/
theorem PgramIn.isPgram {a b c d : Space.Point} {AB DC AD BC : Space.Line}
    {π : Space.Plane} (h : PgramIn a b c d AB DC AD BC π) : IsPgram a b c d :=
  let ⟨ha, hb, hd, hc, ha', hd', hb', hc', _, _, hAB, hDC, hAD, hBC, h₁, h₂⟩ := h
  ⟨AB, DC, AD, BC, ha, hb, hd, hc, ha', hd', hb', hc', ⟨π, hAB, hDC, h₁⟩,
    ⟨π, hAD, hBC, h₂⟩⟩

/-- The ends of two sides of a parallelogram are off the opposite sides. -/
theorem PgramIn.off {a b c d : Space.Point} {AB DC AD BC : Space.Line} {π : Space.Plane}
    (h : PgramIn a b c d AB DC AD BC π) :
    ¬ a.onLine DC ∧ ¬ b.onLine DC ∧ ¬ a.onLine BC ∧ ¬ d.onLine BC :=
  let ⟨ha, hb, _, _, ha', hd', _, _, _, _, _, _, _, _, h₁, h₂⟩ := h
  ⟨h₁ a ha, h₁ b hb, h₂ a ha', h₂ d hd'⟩

/-- Prop. 1.34 in space: in a parallelogram `abcd` the opposite sides are equal, and the
diagonal `ac` bisects it. -/
theorem proposition_1_34 : ∀ (a b c d : Space.Point) (AB DC AD BC : Space.Line)
    (π : Space.Plane), PgramIn a b c d AB DC AD BC π →
    Space.dist a b = Space.dist d c ∧ Space.dist a d = Space.dist b c ∧
    Space.area a b c = Space.area a c d := by
  intro a b c d AB DC AD BC π G
  obtain ⟨a', b', c', d', AB', DC', AD', BC', oa, ob, oc, od, oAB, oDC, oAD, oBC, n₁, n₂⟩ :=
    pull_pgram a b c d AB DC AD BC π G
  have := G.off
  euclid_apply line_from_points a' c' as AC'
  euclid_apply Elements.Book1.proposition_34 b' a' c' d' AB' DC' BC' AD' AC'
  euclid_finish

/-- The points of a plane `σ` parallel to `π` are on one side of `π`. -/
theorem same_side_of_parallel : ∀ (p q : Space.Point) (π σ : Space.Plane),
    (∀ x : Space.Point, x.onPlane π → ¬ x.onPlane σ) ∧ p.onPlane σ ∧ q.onPlane σ →
    p.sameSide q π := by
  rintro p q π σ ⟨h, hp, hq⟩
  have hpπ : ¬ p.onPlane π := fun h' => h p h' hp
  have hqπ : ¬ q.onPlane π := fun h' => h q h' hq
  by_contra hs
  obtain ⟨x, hx, hb⟩ := Space.cross_plane p q π ⟨hpπ, hqπ, hs⟩
  exact h x hx (Space.between_on_plane p x q σ ⟨hb, hp, hq⟩)

/-- A straight line has a point other than `a`. -/
theorem exists_point_ne (L : Space.Line) (a : Space.Point) :
    ∃ b : Space.Point, b.onLine L ∧ b ≠ a := by
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_nonempty L' as p'
  euclid_apply exists_distincts_points_on_line L' p' as q'
  euclid_apply Space.push_point p' π as p
  euclid_apply Space.push_point q' π as q
  by_cases hp : p = a
  · exact ⟨q, by euclid_finish, fun h => by
      have : p = q := hp.trans h.symm
      euclid_finish⟩
  · exact ⟨p, by euclid_finish, hp⟩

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

/-- A common point of two planes through a straight line `L` is on `L`. -/
theorem on_line_of_planes : ∀ (p c : Space.Point) (L : Space.Line) (π σ : Space.Plane),
    L.inPlane π ∧ L.inPlane σ ∧ c.onPlane π ∧ ¬ c.onPlane σ ∧ p.onPlane π ∧ p.onPlane σ →
    p.onLine L := by
  rintro p c L π σ ⟨hLπ, hLσ, hc, hcσ, hpπ, hpσ⟩
  by_contra hp
  obtain ⟨l₁, hl₁, -⟩ := exists_point_ne L c
  obtain ⟨l₂, hl₂, hl⟩ := exists_point_ne L l₁
  have := Space.plane_unique l₁ l₂ p L π σ ⟨hl.symm, hl₁, hl₂, hp, by euclid_finish,
    by euclid_finish, hpπ, by euclid_finish, by euclid_finish, hpσ⟩
  exact hcσ (this ▸ hc)

/-- On a straight line of space, beyond `y` from `x`, a point [Post. 2]. -/
theorem extend_space : ∀ (x y : Space.Point) (L : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y → ∃ z : Space.Point, z.onLine L ∧
      Space.between x y z := by
  rintro x y L ⟨hx, hy, hxy⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨y₀, oy⟩ := Space.pull_point y ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨z₀, hz₀, hb⟩ := extend_point L₀ x₀ y₀ (by euclid_finish)
  obtain ⟨z, oz⟩ := Space.push_point z₀ ψ
  exact ⟨z, by euclid_finish, Space.over_between ψ _ _ _ _ _ _ ⟨ox, oy, oz, hb⟩⟩

/-- On the ray from `x` through `l`, `xy` equal to `c₀c₁` [Prop. 1.3]. -/
theorem lay_space : ∀ (x l c₀ c₁ : Space.Point) (L : Space.Line),
    x.onLine L ∧ l.onLine L ∧ x ≠ l ∧ c₀ ≠ c₁ →
    ∃ y : Space.Point, y.onLine L ∧ y ≠ x ∧ ¬ Space.between y x l ∧
      Space.dist x y = Space.dist c₀ c₁ := by
  rintro x l c₀ c₁ L ⟨hx, hl, hxl, hc⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨χ, h₀, h₁, -⟩ := Space.plane_from_points c₀ c₁ c₀
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨l₀, ol⟩ := Space.pull_point l ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨d₀, od⟩ := Space.pull_point c₀ χ h₀
  obtain ⟨d₁, od'⟩ := Space.pull_point c₁ χ h₁
  obtain ⟨y₀, hy₀, hyx, hb, hd⟩ := Elements.Book6.lay_on_ray x₀ l₀ d₀ d₁ L₀
    ⟨by euclid_finish, by euclid_finish⟩
  obtain ⟨y, oy⟩ := Space.push_point y₀ ψ
  refine ⟨y, by euclid_finish, by euclid_finish, fun h => hb
    (Space.over_between' ψ _ _ _ _ _ _
    ⟨oy, ox, ol, h⟩), ?_⟩
  rw [Space.over_dist ψ x₀ y₀ x y ⟨ox, oy⟩, Space.over_dist χ d₀ d₁ c₀ c₁ ⟨od, od'⟩]
  exact hd

/-- On a straight line of space, beyond `y` from `x`, `yz` equal to `c₀c₁` [Prop. 1.3]. -/
theorem beyond_space : ∀ (x y c₀ c₁ : Space.Point) (L : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y ∧ c₀ ≠ c₁ →
    ∃ z : Space.Point, z.onLine L ∧ Space.between x y z ∧
      Space.dist y z = Space.dist c₀ c₁ := by
  rintro x y c₀ c₁ L ⟨hx, hy, hxy, hc⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨χ, h₀, h₁, -⟩ := Space.plane_from_points c₀ c₁ c₀
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨y₀, oy⟩ := Space.pull_point y ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨d₀, od⟩ := Space.pull_point c₀ χ h₀
  obtain ⟨d₁, od'⟩ := Space.pull_point c₁ χ h₁
  obtain ⟨z₀, hz₀, hb, hd⟩ := Elements.Book6.lay_beyond x₀ y₀ d₀ d₁ L₀
    ⟨by euclid_finish, by euclid_finish⟩
  obtain ⟨z, oz⟩ := Space.push_point z₀ ψ
  refine ⟨z, by euclid_finish, Space.over_between ψ _ _ _ _ _ _ ⟨ox, oy, oz, hb⟩, ?_⟩
  rw [Space.over_dist ψ y₀ z₀ y z ⟨oy, oz⟩, Space.over_dist χ d₀ d₁ c₀ c₁ ⟨od, od'⟩]
  exact hd

/-- Vertical angles are equal [Prop. 1.15], in space. -/
theorem vertical_space : ∀ (a b k d l : Space.Point) (AB AD : Space.Line),
    a.onLine AB ∧ b.onLine AB ∧ k.onLine AB ∧ a.onLine AD ∧ d.onLine AD ∧ l.onLine AD ∧
    Space.between b a k ∧ Space.between d a l ∧ ¬ d.onLine AB →
    Space.angle l a k = Space.angle d a b := by
  rintro a b k d l AB AD ⟨ha, hb, hk, ha', hd, hl, hbk, hdl, hdAB⟩
  have hab := (Space.between_symm _ _ _ hbk).2.1
  have hak := (Space.between_symm _ _ _ hbk).2.2.2.1
  have had := (Space.between_symm _ _ _ hdl).2.1
  have hal := (Space.between_symm _ _ _ hdl).2.2.2.1
  have hbAD : ¬ b.onLine AD := fun h => hdAB (by
    have : AD = AB := Space.line_unique a b AD AB ⟨hab.symm, ha', h, ha, hb⟩
    exact this ▸ hd)
  have hlAB : ¬ l.onLine AB := fun h => hdAB (by
    have : AD = AB := Space.line_unique a l AD AB ⟨hal, ha', hl, ha, h⟩
    exact this ▸ hd)
  have h₁ := proposition_1_13 b d a l AD ⟨hd, hl, hdl, hbAD⟩
  have h₂ := proposition_1_13 l b a k AB ⟨hb, hk, hbk, hlAB⟩
  have := Space.angle_symm b a l ⟨hab, hal.symm⟩
  linarith

/-- In the plane of parallels `AB`, `EF`, from `g` on `EF` a straight line `gb` at right
angles to `EF` [Prop. 1.11], meeting `AB` at `b`. -/
theorem perp_meets_parallel : ∀ (g : Space.Point) (AB EF : Space.Line) (π : Space.Plane),
    AB.inPlane π ∧ EF.inPlane π ∧ g.onLine EF → Apart AB EF →
    ∃ b : Space.Point, b.onLine AB ∧
      ∀ x : Space.Point, x.onLine EF → x ≠ g → Space.angle b g x = ∟ := by
  rintro g AB EF π ⟨hAB, hEF, hg⟩ hpar
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_line EF π as EF'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply exists_distincts_points_on_line EF' g' as f'
  euclid_apply extend_point EF' f' g' as z'
  euclid_apply Elements.Book1.proposition_11 f' z' g' EF' as h'
  euclid_apply line_from_points g' h' as GH'
  euclid_apply pull_parallel AB EF AB' EF' π
  euclid_apply Elements.Book6.parallel_meets g' AB' EF' GH'
  euclid_apply intersection_lines AB' GH' as b'
  euclid_apply Space.push_point b' π as b
  euclid_apply Space.push_point f' π as f
  have := hpar b (by euclid_finish)
  euclid_apply right_angle_on_lines f' g' h' f' b' EF' GH'
  refine ⟨b, by euclid_finish, fun x hx hxg => ?_⟩
  euclid_apply right_on_line b g f x EF
  euclid_finish

/-- Prop. 1.33 in space: `ab`, `cd` equal and parallel in a plane `τ`, with `a`, `c` on one
side of a plane `σ` through `bd`; then `ac`, `bd` are equal and parallel. -/
theorem proposition_1_33 : ∀ (a b c d : Space.Point) (AB CD AC BD : Space.Line)
    (τ σ : Space.Plane),
    a.onLine AB ∧ b.onLine AB ∧ c.onLine CD ∧ d.onLine CD ∧ a.onLine AC ∧ c.onLine AC ∧
    b.onLine BD ∧ d.onLine BD ∧ a ≠ b ∧ b ≠ d ∧ AB.inPlane τ ∧ CD.inPlane τ ∧
    BD.inPlane σ ∧ a.sameSide c σ ∧ Space.dist a b = Space.dist c d → Apart AB CD →
    Apart AC BD ∧ Space.dist a c = Space.dist b d := by
  rintro a b c d AB CD AC BD τ σ
    ⟨ha, hb, hc, hd, ha', hc', hb', hd', hab, hbd, hAB, hCD, hBD, hs, hl⟩ hpar
  have := hpar a ha
  have := hpar b hb
  euclid_apply Space.pull_point a τ as a'
  euclid_apply Space.pull_point b τ as b'
  euclid_apply Space.pull_point c τ as c'
  euclid_apply Space.pull_point d τ as d'
  euclid_apply Space.pull_line AB τ as AB'
  euclid_apply Space.pull_line CD τ as CD'
  euclid_apply Space.pull_line AC τ as AC'
  euclid_apply Space.pull_line BD τ as BD'
  euclid_apply pull_parallel AB CD AB' CD' τ
  euclid_apply pull_same_side a c BD a' c' BD' τ σ
  euclid_apply Elements.Book1.proposition_33 a' b' c' d' AB' CD' AC' BD'
  exact ⟨push_parallel AC BD AC' BD' τ (by euclid_finish), by euclid_finish⟩

/-- Prop. 6.2 in space: `de` parallel to the side `bc` of the triangle `abc` cuts the
sides `ab`, `ac` proportionally. -/
theorem proposition_6_2 : ∀ (a b c d e : Space.Point) (AB BC CA DE : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.between a d b ∧ Space.between a e c ∧
    d.onLine DE ∧ e.onLine DE → Apart DE BC →
    seg a d ∶ seg d b ∷ seg a e ∶ seg e c := by
  rintro a b c d e AB BC CA DE ⟨hT, hd, he, hdDE, heDE⟩ hpar
  euclid_apply pull_triangle a b c AB BC CA as (π, a', b', c', AB', BC', CA')
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_line DE π as DE'
  euclid_apply pull_parallel DE BC DE' BC' π
  have h := Elements.Book6.proposition_2 a' b' c' d' e' AB' BC' CA' DE' (by euclid_finish)
  exact Proportional.of_size h.inv
    (by show |(d'─a')| = Space.dist a d; euclid_finish)
    (by show |(b'─d')| = Space.dist d b; euclid_finish)
    (by show |(e'─a')| = Space.dist a e; euclid_finish)
    (by show |(c'─e')| = Space.dist e c; euclid_finish)

end Elements.Book11
