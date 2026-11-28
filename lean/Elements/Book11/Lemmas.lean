import Elements.Book11.Definitions

/-
Lemmas for Book 11: lengths in space as magnitudes, and Book 1's triangles in space. Two
triangles anywhere in space are pulled back into System E's plane, each from its own
plane, and Book 1 is applied there.
-/

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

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

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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
  euclid_apply Elements.Book1.proposition_25 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
  euclid_finish

/-- Prop. 1.20 for a triangle in space. -/
theorem proposition_1_20 : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA →
    Space.dist b a + Space.dist a c > Space.dist b c := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
  euclid_apply Elements.Book1.proposition_20 a' b' c' AB' BC' CA'
  euclid_finish

/-- Prop. 1.32 for a triangle in space: its three angles make two right angles. -/
theorem proposition_1_32 : ∀ (a b c : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA →
    Space.angle a b c + Space.angle b c a + Space.angle c a b = ∟ + ∟ := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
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
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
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
  obtain ⟨π, hr, hl, hm⟩ := Space.plane_from_points r l m
  euclid_apply Space.pull_point r π as r'
  euclid_apply Space.pull_point l π as l'
  euclid_apply Space.pull_point m π as m'
  euclid_apply Space.pull_line RL π as RL'
  euclid_apply Space.pull_line LM π as LM'
  euclid_apply Space.pull_line MR π as MR'
  euclid_apply Elements.Book1.proposition_8 r' l' m' b a c RL' LM' MR' BA AC CB
  euclid_finish

end Elements.Book11
