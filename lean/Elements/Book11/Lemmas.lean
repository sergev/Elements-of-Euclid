import Elements.Book11.Definitions

/-
Lemmas for Book 11: lengths in space as magnitudes, and Book 1's triangles in space. Two
triangles anywhere in space are pulled back into System E's plane, each from its own
plane, and Book 1 is applied there.
-/

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5

theorem dist_pos {a b : Space.Point} (h : a ≠ b) : 0 < Space.dist a b :=
  lt_of_le_of_ne (Space.dist_nonneg a b) fun h' => h (Space.dist_zero a b h'.symm)

/-- The length of the straight line `ab` in space, `a ≠ b`. -/
noncomputable def len (a b : Space.Point) (h : a ≠ b) : Length := ⟨_, dist_pos h⟩

/-- Prop. 1.4 for two triangles in space. -/
theorem proposition_1_4 : ∀ (a b c d e f : Space.Point) (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.dist a b = Space.dist d e ∧ Space.dist a c = Space.dist d f ∧
    Space.angle b a c = Space.angle e d f →
    Space.dist b c = Space.dist e f ∧ Space.angle a b c = Space.angle d e f ∧
    Space.angle a c b = Space.angle d f e ∧ Space.area a b c = Space.area d e f := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  obtain ⟨σ, hd, he, hf⟩ := Space.plane_from_points d e f
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point d σ as d'
  euclid_apply Space.pull_point e σ as e'
  euclid_apply Space.pull_point f σ as f'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
  euclid_apply Space.pull_line DE σ as DE'
  euclid_apply Space.pull_line EF σ as EF'
  euclid_apply Space.pull_line FD σ as FD'
  euclid_apply Elements.Book1.proposition_4 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
  euclid_finish

/-- Prop. 1.8 for two triangles in space. -/
theorem proposition_1_8 : ∀ (a b c d e f : Space.Point) (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.dist a b = Space.dist d e ∧ Space.dist a c = Space.dist d f ∧
    Space.dist b c = Space.dist e f → Space.angle b a c = Space.angle e d f := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  obtain ⟨σ, hd, he, hf⟩ := Space.plane_from_points d e f
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point d σ as d'
  euclid_apply Space.pull_point e σ as e'
  euclid_apply Space.pull_point f σ as f'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
  euclid_apply Space.pull_line DE σ as DE'
  euclid_apply Space.pull_line EF σ as EF'
  euclid_apply Space.pull_line FD σ as FD'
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

end Elements.Book11
