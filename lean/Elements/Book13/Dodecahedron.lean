import Elements.Book13.Prop16

set_option systemE.smt false

/-!
The figure of 13.17: the cube with a ridge over each face. Space lemmas first, then the
square face with its ridge, and the relabelings of the figure that carry one face of the
dodecahedron to the others.
-/

namespace Elements.Book13

open Elements.Book11 Elements.Book12

/-! Space lemmas -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Prop. 1.48 in space: the square on `bc` equal to those on `ba`, `ac`, with `c` off the
straight line `ab`: the angle `bac` is right. -/
theorem right_of_sq : ∀ (a b c : Space.Point) (L : Space.Line),
    a.onLine L ∧ b.onLine L ∧ a ≠ b ∧ ¬ c.onLine L ∧
    Space.dist b c * Space.dist b c =
      Space.dist b a * Space.dist b a + Space.dist a c * Space.dist a c →
    Space.angle b a c = ∟ := by
  rintro a b c L ⟨ha, hb, hab, hc, h⟩
  obtain ⟨π, hL, hcπ⟩ := Space.plane_from_line L c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_from_points b' c' as BC'
  euclid_apply line_from_points a' c' as AC'
  have e : |(b'─c')| * |(b'─c')| = |(b'─a')| * |(b'─a')| + |(a'─c')| * |(a'─c')| := by
    rw [← Space.over_dist π b' c' b c ⟨‹_›, ‹_›⟩, ← Space.over_dist π b' a' b a ⟨‹_›,
        ‹_›⟩,
      ← Space.over_dist π a' c' a c ⟨‹_›, ‹_›⟩]
    exact h
  have := Elements.Book1.proposition_48 a' b' c' L' BC' AC' ⟨by euclid_finish, e⟩
  rw [Space.over_angle π b' a' c' b a c ⟨‹_›, ‹_›, ‹_›⟩]
  exact this

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Perpendiculars `fp`, `f'p'` on opposite sides of `ff'`: the square on `pp'` is the
squares on `ff'` and on `fp`, `f'p'` together [Props. 1.3, 1.33, 1.29, 1.47]. -/
theorem perp_opp : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.opposingSides p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ →
    |(p─p')| * |(p─p')| =
      |(f─f')| * |(f─f')| + (|(f─p)| + |(f'─p')|) * (|(f─p)| + |(f'─p')|) := by
  euclid_intros
  euclid_apply line_from_points f p as FP
  euclid_apply line_from_points f' p' as FP'
  euclid_apply Elements.Book6.lay_beyond p f f' p' FP as q
  have hq₁ : ∠ q:f:f' = ∟ := right_angle_on_lines p f f' q f' FP L
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
        by euclid_finish,
      by euclid_finish, ‹_›⟩
  have hq₂ : q.sameSide p' L := by euclid_finish
  have e₁ := perp_equal f f' q p' L ⟨by euclid_finish, hq₂, hq₁, ‹_›, by euclid_finish⟩
  obtain ⟨par, s₁⟩ := perp_parallel f f' q p' L FP FP' (by euclid_finish)
  euclid_apply line_from_points q p' as QP
  have hpar : ¬ QP.intersectsLine L := by
    obtain ⟨-, h, -⟩ := Elements.Book1.proposition_33 q f p' f' FP FP' QP L
      (by euclid_finish)
    exact h
  have r := Elements.Book1.proposition_29_interior p' f' q f QP L FP
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, s₁, hpar⟩
  have hr : ∠ p:q:p' = ∟ := by euclid_finish
  euclid_apply line_from_points p p' as PP
  have h47 := Elements.Book1.proposition_47 q p p' FP PP QP
    ⟨by euclid_finish, hr⟩
  have e₂ : |(p─q)| = |(f─p)| + |(f─q)| := by euclid_finish
  have e₃ : |(f─q)| = |(f'─p')| := by euclid_finish
  have e₄ : |(q─p')| = |(f─f')| := by euclid_finish
  rw [h47, e₂, e₃, e₄]
  ring

/-- A segment through a plane `σ` joins opposite sides of the common section with any
plane `π` through it. -/
theorem pull_opposite : ∀ (p q a b : Space.Point) (L : Space.Line) (p' q' : Point)
    (L' : Line) (π σ : Space.Plane),
    π.over p' p ∧ π.over q' q ∧ π.overLine L' L ∧ L.inPlane σ ∧ a.onLine L ∧
    b.onLine L ∧ a ≠ b ∧ ¬ p.onPlane σ ∧ ¬ q.onPlane σ ∧ ¬ p.sameSide q σ →
    p'.opposingSides q' L' := by
  rintro p q a b L p' q' L' π σ ⟨op, oq, oL, hLσ, ha, hb, hab, hp, hq, hpq⟩
  obtain ⟨x, hxσ, hx⟩ := Space.cross_plane p q σ ⟨hp, hq, hpq⟩
  have hLπ := Space.over_line_in_plane π L' L oL
  have hpπ := Space.over_on_plane π p' p op
  have hqπ := Space.over_on_plane π q' q oq
  have hxπ := Space.between_on_plane p x q π ⟨hx, hpπ, hqπ⟩
  have on := fun (y : Space.Point) (M : Space.Line) (π : Space.Plane) (h : y.onLine M)
    (hM : M.inPlane π) => Space.on_plane_of_in_plane y M π ⟨h, hM⟩
  have hxL : x.onLine L := by
    by_contra h
    have := Space.plane_unique a b x L π σ ⟨hab, ha, hb, h, on a L π ha hLπ,
      on b L π hb hLπ, hxπ, on a L σ ha hLσ, on b L σ hb hLσ, hxσ⟩
    exact hp (this ▸ hpπ)
  obtain ⟨x', ox⟩ := Space.pull_point x π hxπ
  have h₁ := Space.over_between' π p' x' q' p x q ⟨op, ox, oq, hx⟩
  have h₂ := Space.over_on_line' π x' L' x L ⟨ox, oL, hxL⟩
  have h₃ : ¬ p'.onLine L' := fun h =>
    hp (on p L σ (Space.over_on_line π p' L' p L ⟨op, oL, h⟩) hLσ)
  have h₄ : ¬ q'.onLine L' := fun h =>
    hq (on q L σ (Space.over_on_line π q' L' q L ⟨oq, oL, h⟩) hLσ)
  euclid_finish

/-- `s`, `s'` above `f`, `f'` of `π` on opposite sides: the square on `ss'` is the squares
on `ff'` and on the heights together [Props. 11.6, 1.47]. -/
theorem above_opp {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : ¬ s.sameSide s' π) (hff : f ≠ f') :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f + Space.dist s' f') * (Space.dist s f + Space.dist s' f') := by
  have hsf : s ≠ f := fun e => Rs.2.1 (e ▸ Rs.1)
  have hsf' : s' ≠ f' := fun e => Rs'.2.1 (e ▸ Rs'.1)
  obtain ⟨S, sS, fS⟩ := Space.line_from_points s f hsf
  obtain ⟨S', sS', fS'⟩ := Space.line_from_points s' f' hsf'
  obtain ⟨ρ, hSρ, hS'ρ, -⟩ := Elements.Book11.proposition_6 s f s' f' S S' π
    ⟨Rs, Rs', hff, sS, fS, sS', fS'⟩
  have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane ρ) =>
    Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  obtain ⟨F, fF, f'F⟩ := Space.line_from_points f f' hff
  have hFρ := Space.line_in_plane f f' F ρ
    ⟨hff, fF, f'F, on f S fS hSρ, on f' S' fS' hS'ρ⟩
  have hFπ := Space.line_in_plane f f' F π ⟨hff, fF, f'F, Rs.1, Rs'.1⟩
  obtain ⟨s₂, os⟩ := Space.pull_point s ρ (on s S sS hSρ)
  obtain ⟨f₂, of⟩ := Space.pull_point f ρ (on f S fS hSρ)
  obtain ⟨s₂', os'⟩ := Space.pull_point s' ρ (on s' S' sS' hS'ρ)
  obtain ⟨f₂', of'⟩ := Space.pull_point f' ρ (on f' S' fS' hS'ρ)
  obtain ⟨F₂, oF⟩ := Space.pull_line F ρ hFρ
  have a₁ : ∠ s₂:f₂:f₂' = ∟ := by
    rw [← Space.over_angle ρ s₂ f₂ f₂' s f f' ⟨os, of, of'⟩]
    exact Rs.2.2 f' Rs'.1 hff.symm
  have a₂ : ∠ s₂':f₂':f₂ = ∟ := by
    rw [← Space.over_angle ρ s₂' f₂' f₂ s' f' f ⟨os', of', of⟩]
    exact Rs'.2.2 f Rs.1 hff
  have sd := pull_opposite s s' f f' F s₂ s₂' F₂ ρ π
    ⟨os, os', oF, hFπ, fF, f'F, hff, Rs.2.1, Rs'.2.1, hss⟩
  have := perp_opp f₂ f₂' s₂ s₂' F₂ ⟨⟨Space.over_on_line' ρ f₂ F₂ f F ⟨of, oF, fF⟩,
    Space.over_on_line' ρ f₂' F₂ f' F ⟨of', oF, f'F⟩,
    fun e => hff (Space.over_unique ρ f₂ f f' ⟨of, e ▸ of'⟩)⟩, sd, a₁, a₂⟩
  rw [← Space.over_dist ρ s₂ s₂' s s' ⟨os, os'⟩,
    ← Space.over_dist ρ f₂ f₂' f f' ⟨of, of'⟩,
    ← Space.over_dist ρ f₂ s₂ f s ⟨of, os⟩, ← Space.over_dist ρ f₂' s₂' f' s' ⟨of', os'⟩]
    at this
  rw [Space.dist_symm s f, Space.dist_symm s' f']
  exact this

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `x` with `ax`, `xb` together equal to `ab` is between `a` and `b`: off the straight
line, the two would be greater [Prop. 1.20]. -/
theorem between_of_sum : ∀ (a x b : Space.Point), a ≠ x ∧ x ≠ b ∧ a ≠ b ∧
    Space.dist a x + Space.dist x b = Space.dist a b → Space.between a x b := by
  rintro a x b ⟨hax, hxb, hab, h⟩
  obtain ⟨L, aL, bL⟩ := Space.line_from_points a b hab
  by_cases hx : x.onLine L
  · obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
    euclid_apply Space.pull_point a π as a'
    euclid_apply Space.pull_point x π as x'
    euclid_apply Space.pull_point b π as b'
    euclid_apply Space.pull_line L π as L'
    have e : |(a'─x')| + |(x'─b')| = |(a'─b')| := by
      rw [← Space.over_dist π a' x' a x ⟨‹_›, ‹_›⟩, ← Space.over_dist π x' b' x b ⟨‹_›,
          ‹_›⟩,
        ← Space.over_dist π a' b' a b ⟨‹_›, ‹_›⟩]
      exact h
    have n₁ : a' ≠ x' := fun e => hax (Space.over_unique π a' a x ⟨‹_›, e ▸ ‹_›⟩)
    have n₂ : x' ≠ b' := fun e => hxb (Space.over_unique π x' x b ⟨‹_›, e ▸ ‹_›⟩)
    have n₃ : b' ≠ a' := fun e => hab (Space.over_unique π a' a b ⟨‹_›, e ▸ ‹_›⟩)
    have p₁ := length_pos_of_ne a' x' n₁
    have p₂ := length_pos_of_ne x' b' n₂
    have q₁ := segment_symmetric a' x'
    have q₂ := segment_symmetric a' b'
    have q₃ := segment_symmetric x' b'
    rcases between_points a' x' b' L' ⟨n₁, n₂, n₃, by euclid_finish, by euclid_finish,
      by euclid_finish⟩ with h' | h' | h'
    · exact Space.over_between π a' x' b' a x b ⟨‹_›, ‹_›, ‹_›, h'⟩
    · have := between_if x' a' b' h'
      linarith
    · have := between_if a' b' x' h'
      linarith
  · obtain ⟨XA, xX, aX⟩ := Space.line_from_points x a hax.symm
    obtain ⟨BX, bB, xB⟩ := Space.line_from_points b x hxb.symm
    have := Elements.Book11.proposition_1_20 x a b XA L BX (by euclid_finish)
    linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Points `x`, `y` between `a`, `b` at equal distances from `a` are one. -/
theorem eq_of_between : ∀ (a b x y : Space.Point), Space.between a x b ∧
    Space.between a y b ∧ Space.dist a x = Space.dist a y → x = y := by
  rintro a b x y ⟨hx, hy, h⟩
  obtain ⟨L, aL, bL⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point x π as x'
  euclid_apply Space.pull_point y π as y'
  euclid_apply Space.pull_line L π as L'
  have e : |(a'─x')| = |(a'─y')| := by
    rw [← Space.over_dist π a' x' a x ⟨‹_›, ‹_›⟩, ← Space.over_dist π a' y' a y ⟨‹_›,
        ‹_›⟩]
    exact h
  have h₁ : between a' x' b' := Space.over_between' π a' x' b' a x b ⟨‹_›, ‹_›, ‹_›, hx⟩
  have h₂ : between a' y' b' := Space.over_between' π a' y' b' a y b ⟨‹_›, ‹_›, ‹_›, hy⟩
  have : x' = y' := by
    by_contra hne
    have n₁ : a' ≠ x' := by euclid_finish
    have n₂ : a' ≠ y' := by euclid_finish
    rcases between_points a' x' y' L' ⟨n₁, hne, Ne.symm n₂, by euclid_finish,
      by euclid_finish, by euclid_finish⟩ with h' | h' | h'
    · have := between_if a' x' y' h'
      have := length_pos_of_ne x' y' hne
      linarith
    · euclid_finish
    · have := between_if a' y' x' h'
      have := length_pos_of_ne y' x' (Ne.symm hne)
      linarith
  subst this
  exact Space.over_unique π x' x y ⟨‹_›, ‹_›⟩

/-- Two points, each at `r` from both ends of `ab`, `ab` being `2r`, are one: the middle
of `ab`. -/
theorem mid_unique {a b x y : Space.Point} {r : ℝ} (hr : 0 < r)
    (h₁ : Space.dist a x = r) (h₂ : Space.dist x b = r) (h₃ : Space.dist a y = r)
    (h₄ : Space.dist y b = r) (h : Space.dist a b = r + r) : x = y := by
  have ne : ∀ {p q : Space.Point}, Space.dist p q = r → p ≠ q := fun e => ne_of_dist e hr
  have hab : a ≠ b := ne_of_dist h (by linarith)
  exact eq_of_between a b x y ⟨between_of_sum a x b ⟨ne h₁, ne h₂, hab, by linarith⟩,
    between_of_sum a y b ⟨ne h₃, ne h₄, hab, by linarith⟩, by rw [h₁, h₃]⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Three points each two of whose distances are together greater than the third are a
triangle. -/
theorem tri_of_lt : ∀ (a b c : Space.Point), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    Space.dist a b < Space.dist b c + Space.dist c a ∧
    Space.dist b c < Space.dist c a + Space.dist a b ∧
    Space.dist c a < Space.dist a b + Space.dist b c →
    ∃ AB BC CA : Space.Line, Space.formTriangle a b c AB BC CA := by
  rintro a b c ⟨hab, hbc, hca, l₁, l₂, l₃⟩
  obtain ⟨AB, aA, bA⟩ := Space.line_from_points a b hab
  obtain ⟨BC, bB, cB⟩ := Space.line_from_points b c hbc
  obtain ⟨CA, cC, aC⟩ := Space.line_from_points c a hca
  have hc : ¬ c.onLine AB := by
    intro hc
    obtain ⟨π, hL, -⟩ := Space.plane_from_line AB a
    euclid_apply Space.pull_point a π as a'
    euclid_apply Space.pull_point b π as b'
    euclid_apply Space.pull_point c π as c'
    euclid_apply Space.pull_line AB π as AB'
    have e₁ := Space.over_dist π a' b' a b ⟨‹_›, ‹_›⟩
    have e₂ := Space.over_dist π b' c' b c ⟨‹_›, ‹_›⟩
    have e₃ := Space.over_dist π c' a' c a ⟨‹_›, ‹_›⟩
    rw [e₁, e₂, e₃] at l₁ l₂ l₃
    have q₁ := segment_symmetric c' a'
    have q₂ := segment_symmetric a' b'
    have q₃ := segment_symmetric b' c'
    rcases between_points a' b' c' AB' ⟨by euclid_finish, by euclid_finish,
        by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish⟩ with h | h | h
    · have := between_if a' b' c' h
      linarith
    · have := between_if b' a' c' h
      linarith
    · have := between_if a' c' b' h
      linarith
  refine ⟨AB, BC, CA, aA, bA, hab, bB, cB, cC, aC, ?_, ?_, ?_⟩
  · exact fun e => hc (e ▸ cB)
  · intro e
    subst e
    exact hc (Space.line_unique a b BC AB ⟨hab, aC, bB, aA, bA⟩ ▸ cB)
  · exact fun e => hc (e ▸ cC)

/-- Triangles in space with the same three sides `s`, `s`, `c` (`c` less than `s`, `s`
together) have equal angles at the vertex [Prop. 1.8]. -/
theorem angle_eq_of_sides {x y z x₀ y₀ z₀ : Space.Point} {s c : ℝ} (hc : 0 < c)
    (hcs : c < s + s) (h₁ : Space.dist y x = s) (h₂ : Space.dist y z = s)
    (h₃ : Space.dist x z = c) (h₄ : Space.dist y₀ x₀ = s) (h₅ : Space.dist y₀ z₀ = s)
    (h₆ : Space.dist x₀ z₀ = c) : Space.angle x y z = Space.angle x₀ y₀ z₀ := by
  have hs : 0 < s := by linarith
  have tri : ∀ {x y z : Space.Point}, Space.dist y x = s → Space.dist y z = s →
      Space.dist x z = c → ∃ AB BC CA : Space.Line,
        Space.formTriangle y x z AB BC CA := by
    intro x y z h₁ h₂ h₃
    have := Space.dist_symm z y
    have := Space.dist_symm x z
    exact tri_of_lt y x z ⟨ne_of_dist h₁ hs, ne_of_dist h₃ hc,
      fun e => by subst e; rw [Space.dist_self] at h₂; linarith,
      by linarith, by linarith, by linarith⟩
  obtain ⟨L₁, L₂, L₃, T⟩ := tri h₁ h₂ h₃
  obtain ⟨M₁, M₂, M₃, T₀⟩ := tri h₄ h₅ h₆
  exact Elements.Book11.proposition_1_8 y x z y₀ x₀ z₀ L₁ L₂ L₃ M₁ M₂ M₃
    ⟨T, T₀, by rw [h₁, h₄], by rw [h₂, h₅], by rw [h₃, h₆]⟩

/-! The square face -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Prop. 1.47 for a right angle `xyz`. -/
theorem sq_of_right : ∀ (x y z : Point), x ≠ y ∧ z ≠ y ∧ ∠ x:y:z = ∟ →
    |(x─z)| * |(x─z)| = |(x─y)| * |(x─y)| + |(y─z)| * |(y─z)| := by
  euclid_intros
  euclid_apply line_from_points y x as YX
  euclid_apply off_line_of_right x y z YX
  euclid_apply line_from_points x z as XZ
  euclid_apply line_from_points z y as ZY
  have := Elements.Book1.proposition_47 y x z YX XZ ZY ⟨by euclid_finish, ‹_›⟩
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Perpendiculars `fp`, `f'p'` of equal length on one side of `ff'` make a rectangle:
`pp'` is `ff'`, and the angles at `p`, `p'` are right [Props. 1.33, 1.47, 1.48]. -/
theorem rect_side : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ ∧
    |(f─p)| = |(f'─p')| → |(p─p')| = |(f─f')| ∧ ∠ f:p:p' = ∟ ∧ ∠ f':p':p = ∟ := by
  euclid_intros
  have e := perp_equal f f' p p' L ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›⟩
  euclid_apply line_from_points f p as FP
  euclid_apply line_from_points f' p' as FP'
  obtain ⟨par, -⟩ := perp_parallel f f' p p' L FP FP' (by euclid_finish)
  euclid_apply line_from_points p p' as PP
  euclid_apply line_from_points f p' as FQ
  euclid_apply line_from_points f' p as FQ'
  have h₁ := sq_of_right f f' p' ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩
  have h₂ := sq_of_right f' f p ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩
  have r₁ := Elements.Book1.proposition_48 p f p' FP FQ PP
    ⟨by euclid_finish, by rw [h₁]; euclid_finish⟩
  have r₂ := Elements.Book1.proposition_48 p' f' p FP' FQ' PP
    ⟨by euclid_finish, by rw [h₂]; euclid_finish⟩
  exact ⟨e, r₁, r₂⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The square `abcd` with the side `2h`, the middles `n`, `m`, `k` of `da`, `bc`, `dc`,
the centre `p` the middle of `nm`, and `r`, `s` on `nm` at `g` from `p` towards `n`, `m`
(Euclid's `R`, `S` on `NO`, his `P`, `H` here `p`, `k`): the lines in it. -/
theorem square_frame : ∀ (a b c d n m p k r s : Point) (NM AB : Line) (h g : ℝ),
    |(a─b)| = h + h ∧ |(b─c)| = h + h ∧ |(c─d)| = h + h ∧ |(d─a)| = h + h ∧
    ∠ d:a:b = ∟ ∧ ∠ a:b:c = ∟ ∧ ∠ b:c:d = ∟ ∧ ∠ c:d:a = ∟ ∧ 0 < h ∧ 0 < g ∧
    between d n a ∧ |(d─n)| = |(n─a)| ∧ between b m c ∧ |(b─m)| = |(m─c)| ∧
    between n p m ∧ |(n─p)| = |(p─m)| ∧ between n r p ∧ |(r─p)| = g ∧
    between p s m ∧ |(p─s)| = g ∧ between d k c ∧ |(d─k)| = |(k─c)| ∧
    n.onLine NM ∧ m.onLine NM ∧ a.onLine AB ∧ b.onLine AB →
    ∠ d:n:p = ∟ ∧ |(n─p)| = h ∧ |(n─r)| = h - g ∧
    |(d─r)| * |(d─r)| = h * h + (h - g) * (h - g) ∧
    |(a─r)| * |(a─r)| = h * h + (h - g) * (h - g) ∧ ¬ NM.intersectsLine AB ∧
    ∠ d:k:p = ∟ ∧ |(k─p)| = h ∧
    |(c─s)| * |(c─s)| = h * h + (h - g) * (h - g) ∧
    |(d─s)| * |(d─s)| = h * h + (h + g) * (h + g) ∧
    |(c─r)| * |(c─r)| = h * h + (h + g) * (h + g) ∧
    |(k─r)| * |(k─r)| = h * h + g * g ∧ |(k─s)| * |(k─s)| = h * h + g * g ∧
    |(r─s)| = g + g ∧ ∠ r:p:k = ∟ ∧ ∠ s:p:k = ∟ ∧
    |(p─d)| * |(p─d)| = h * h + h * h ∧ |(p─b)| * |(p─b)| = h * h + h * h ∧
    |(d─b)| * |(d─b)| = (h + h) * (h + h) + (h + h) * (h + h) := by
  rintro a b c d n m p k r s NM AB h g ⟨ab, bc, cd, da, A, B, C, D, hh, hg, bn, en, bm,
    em,
    bp, ep, br, er, bs, es, bk, ek, nN, mN, aA, bA⟩
  have l₁ := between_if d n a bn
  have l₂ := between_if b m c bm
  have l₃ := between_if d k c bk
  have q₁ : |(n─a)| = h := by linarith [segment_symmetric d a]
  have q₂ : |(b─m)| = h := by linarith
  have q₃ : |(d─k)| = h := by linarith [segment_symmetric c d]
  have ne : ∀ x y : Point, |(x─y)| = h + h → x ≠ y := fun x y e hxy => by
    have := zero_segment_onlyif x y hxy
    linarith
  have nab := ne a b ab
  have nbc := ne b c bc
  have ncd := ne c d cd
  have nda := ne d a da
  euclid_apply line_from_points d a as DA
  euclid_apply line_from_points b c as BC
  euclid_apply line_from_points c d as CD
  have A' : ∠ b:a:d = ∟ := by euclid_finish
  have B' : ∠ c:b:a = ∟ := by euclid_finish
  have C' : ∠ d:c:b = ∟ := by euclid_finish
  have D' : ∠ a:d:c = ∟ := by euclid_finish
  have o₁ := off_line_of_right d a b DA ⟨by euclid_finish, by euclid_finish, nda.symm,
    nab.symm, A⟩
  have o₂ := off_line_of_right a d c DA ⟨by euclid_finish, by euclid_finish, nda,
    ncd, D'⟩
  have o₃ := off_line_of_right b a d AB ⟨aA, bA, nab, nda, A'⟩
  have o₄ := off_line_of_right a b c AB ⟨bA, aA, nab.symm, nbc.symm, B⟩
  obtain ⟨p₁, s₁⟩ := perp_parallel a d b c DA AB CD (by euclid_finish)
  obtain ⟨p₂, s₂⟩ := perp_parallel a b d c AB DA BC (by euclid_finish)
  -- the rectangle `abmn`
  obtain ⟨r₁, r₂, r₃⟩ := rect_side a b n m AB ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by rw [segment_symmetric a n, q₁, q₂]⟩
  have q₄ : |(n─p)| = h := by
    have := between_if n p m bp
    linarith
  have a₁ : ∠ d:n:p = ∟ := right_angle_on_lines a n m d p DA NM
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, nN, mN, by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish, r₂⟩
  -- the rectangle `dnpk`
  obtain ⟨r₄, r₅, r₆⟩ := rect_side d n k p DA ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by rw [q₃, q₄]⟩
  have q₅ : |(k─p)| = h := by rw [r₄]; linarith
  have q₆ : |(n─r)| = h - g := by
    have := between_if n r p br
    linarith
  have q₇ : |(m─s)| = h - g := by
    have := between_if p s m bs
    linarith [segment_symmetric m s, segment_symmetric p m]
  have q₈ : |(n─s)| = h + g := by
    have : between n p s := by euclid_finish
    have := between_if n p s this
    linarith
  have q₉ : |(m─r)| = h + g := by
    have : between m p r := by euclid_finish
    have := between_if m p r this
    linarith [segment_symmetric m p, segment_symmetric p r]
  have q₁₀ : |(r─s)| = g + g := by
    have : between r p s := by euclid_finish
    have := between_if r p s this
    linarith
  -- the right angles at `n`, `m`, `p`
  euclid_apply line_from_points p k as PK
  have a₂ : ∀ x, x.onLine NM → x ≠ m → ∠ c:m:x = ∟ := fun x hx hxm =>
    right_angle_on_lines b m n c x BC NM ⟨by euclid_finish, by euclid_finish,
      by euclid_finish, mN, nN, hx, by euclid_finish, by euclid_finish, by euclid_finish,
      hxm, by euclid_finish, r₃⟩
  have a₃ : ∀ x, x.onLine NM → x ≠ p → ∠ x:p:k = ∟ := fun x hx hxp =>
    right_angle_on_lines n p k x k NM PK ⟨by euclid_finish, nN, hx, by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish, hxp, by euclid_finish,
      by euclid_finish, by euclid_finish, r₆⟩
  have a₄ : ∠ r:p:k = ∟ := a₃ r (by euclid_finish) (by euclid_finish)
  have a₅ : ∠ s:p:k = ∟ := a₃ s (by euclid_finish) (by euclid_finish)
  have a₆ : ∠ k:p:r = ∟ := by euclid_finish
  have a₇ : ∠ k:p:s = ∟ := by euclid_finish
  have a₈ : ∠ c:m:s = ∟ := a₂ s (by euclid_finish) (by euclid_finish)
  have a₉ : ∠ c:m:r = ∟ := a₂ r (by euclid_finish) (by euclid_finish)
  have t₁ : |(d─r)| * |(d─r)| = h * h + (h - g) * (h - g) := by
    rw [sq_of_right d n r ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₆]
    rw [show |(d─n)| = h by linarith]
  have t₂ : |(a─r)| * |(a─r)| = h * h + (h - g) * (h - g) := by
    rw [sq_of_right a n r ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₆,
      segment_symmetric a n, q₁]
  have t₃ : |(c─s)| * |(c─s)| = h * h + (h - g) * (h - g) := by
    rw [sq_of_right c m s ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₇]
    rw [show |(c─m)| = h by linarith [segment_symmetric c m]]
  have t₄ : |(d─s)| * |(d─s)| = h * h + (h + g) * (h + g) := by
    rw [sq_of_right d n s ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₈]
    rw [show |(d─n)| = h by linarith]
  have t₅ : |(c─r)| * |(c─r)| = h * h + (h + g) * (h + g) := by
    rw [sq_of_right c m r ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₉]
    rw [show |(c─m)| = h by linarith [segment_symmetric c m]]
  have t₆ : |(k─r)| * |(k─r)| = h * h + g * g := by
    rw [sq_of_right k p r ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₅,
      segment_symmetric p r, er]
  have t₇ : |(k─s)| * |(k─s)| = h * h + g * g := by
    rw [sq_of_right k p s ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩, q₅, es]
  have t₈ : |(p─d)| * |(p─d)| = h * h + h * h := by
    rw [sq_of_right p n d ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩,
      segment_symmetric p n, q₄]
    rw [show |(n─d)| = h by linarith [segment_symmetric n d]]
  have t₉ : |(p─b)| * |(p─b)| = h * h + h * h := by
    rw [sq_of_right p m b ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩,
      show |(p─m)| = h by linarith, segment_symmetric m b, q₂]
  have t₁₀ : |(d─b)| * |(d─b)| = (h + h) * (h + h) + (h + h) * (h + h) := by
    rw [sq_of_right d a b ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩,
      da, ab]
  obtain ⟨p₃, -⟩ := perp_parallel n a m b DA NM AB (by euclid_finish)
  exact ⟨a₁, q₄, q₆, t₁, t₂, by euclid_finish, r₅, q₅, t₃, t₄, t₅, t₆, t₇, q₁₀,
    a₄, a₅, t₈, t₉, t₁₀⟩

set_option maxHeartbeats 4000000 in
/-- `square_frame` for a square face in space, in its plane `τ`. -/
theorem ridge_frame : ∀ (a b c d n m p k r s : Space.Point) (τ : Space.Plane) (h g : ℝ),
    a.onPlane τ ∧ b.onPlane τ ∧ c.onPlane τ ∧ d.onPlane τ ∧
    Space.dist a b = h + h ∧ Space.dist b c = h + h ∧ Space.dist c d = h + h ∧
    Space.dist d a = h + h ∧ Space.angle d a b = ∟ ∧ Space.angle a b c = ∟ ∧
    Space.angle b c d = ∟ ∧ Space.angle c d a = ∟ ∧ 0 < h ∧ 0 < g ∧
    Space.between d n a ∧ Space.dist d n = Space.dist n a ∧ Space.between b m c ∧
    Space.dist b m = Space.dist m c ∧ Space.between n p m ∧
    Space.dist n p = Space.dist p m ∧ Space.between n r p ∧ Space.dist r p = g ∧
    Space.between p s m ∧ Space.dist p s = g ∧ Space.between d k c ∧
    Space.dist d k = Space.dist k c →
    Space.angle d n p = ∟ ∧ Space.dist n p = h ∧ Space.dist n r = h - g ∧
    Space.dist d r * Space.dist d r = h * h + (h - g) * (h - g) ∧
    Space.dist a r * Space.dist a r = h * h + (h - g) * (h - g) ∧
    (∃ NM AB : Space.Line, n.onLine NM ∧ p.onLine NM ∧ a.onLine AB ∧ b.onLine AB ∧
      Parallel NM AB) ∧
    Space.angle d k p = ∟ ∧ Space.dist k p = h ∧
    Space.dist c s * Space.dist c s = h * h + (h - g) * (h - g) ∧
    Space.dist d s * Space.dist d s = h * h + (h + g) * (h + g) ∧
    Space.dist c r * Space.dist c r = h * h + (h + g) * (h + g) ∧
    Space.dist k r * Space.dist k r = h * h + g * g ∧
    Space.dist k s * Space.dist k s = h * h + g * g ∧
    Space.dist r s = g + g ∧ Space.angle r p k = ∟ ∧ Space.angle s p k = ∟ ∧
    Space.dist p d * Space.dist p d = h * h + h * h ∧
    Space.dist p b * Space.dist p b = h * h + h * h ∧
    Space.dist d b * Space.dist d b = (h + h) * (h + h) + (h + h) * (h + h) := by
  rintro a b c d n m p k r s τ h g ⟨ha, hb, hc, hd, ab, bc, cd, da, A, B, C, D, hh, hg,
    bn, en, bm, em, bp, ep, br, er, bs, es, bk, ek⟩
  have on := fun (x y z : Space.Point) (hxyz : Space.between x y z) (hx : x.onPlane τ)
    (hz : z.onPlane τ) => Space.between_on_plane x y z τ ⟨hxyz, hx, hz⟩
  have hn := on d n a bn hd ha
  have hm := on b m c bm hb hc
  have hp := on n p m bp hn hm
  have hr := on n r p br hn hp
  have hs := on p s m bs hp hm
  have hk := on d k c bk hd hc
  obtain ⟨a', oa⟩ := Space.pull_point a τ ha
  obtain ⟨b', ob⟩ := Space.pull_point b τ hb
  obtain ⟨c', oc⟩ := Space.pull_point c τ hc
  obtain ⟨d', od⟩ := Space.pull_point d τ hd
  obtain ⟨n', on'⟩ := Space.pull_point n τ hn
  obtain ⟨m', om⟩ := Space.pull_point m τ hm
  obtain ⟨p', op⟩ := Space.pull_point p τ hp
  obtain ⟨k', ok⟩ := Space.pull_point k τ hk
  obtain ⟨r', or⟩ := Space.pull_point r τ hr
  obtain ⟨s', os⟩ := Space.pull_point s τ hs
  have D' := fun {x y : Space.Point} {x' y' : Point} (hx : τ.over x' x) (hy : τ.over y'
      y) =>
    Space.over_dist τ x' y' x y ⟨hx, hy⟩
  have A' := fun {x y z : Space.Point} {x' y' z' : Point} (hx : τ.over x' x)
    (hy : τ.over y' y) (hz : τ.over z' z) => Space.over_angle τ x' y' z' x y z ⟨hx, hy,
      hz⟩
  have B' := fun {x y z : Space.Point} {x' y' z' : Point} (hx : τ.over x' x)
    (hy : τ.over y' y) (hz : τ.over z' z) (h : Space.between x y z) =>
    Space.over_between' τ x' y' z' x y z ⟨hx, hy, hz, h⟩
  have hnm : n ≠ m := by
    have := Elements.Book12.dist_between n p m bp
    intro e; subst e
    rw [Space.dist_self] at this
    have := Space.dist_nonneg n p
    have := Space.dist_nonneg p n
    have h₁ := Elements.Book12.dist_between n r p br
    have := Space.dist_nonneg n r
    have := Space.dist_nonneg r p
    linarith
  have hab : a ≠ b := fun e => by subst e; rw [Space.dist_self] at ab; linarith
  obtain ⟨NM, nN, mN⟩ := Space.line_from_points n m hnm
  obtain ⟨AB, aA, bA⟩ := Space.line_from_points a b hab
  have hNM := Space.line_in_plane n m NM τ ⟨hnm, nN, mN, hn, hm⟩
  have hAB := Space.line_in_plane a b AB τ ⟨hab, aA, bA, ha, hb⟩
  obtain ⟨NM', oNM⟩ := Space.pull_line NM τ hNM
  obtain ⟨AB', oAB⟩ := Space.pull_line AB τ hAB
  have F := square_frame a' b' c' d' n' m' p' k' r' s' NM' AB' h g
    ⟨by rw [← D' oa ob]; exact ab, by rw [← D' ob oc]; exact bc,
      by rw [← D' oc od]; exact cd,
      by rw [← D' od oa]; exact da, by rw [← A' od oa ob]; exact A,
      by rw [← A' oa ob oc]; exact B, by rw [← A' ob oc od]; exact C,
      by rw [← A' oc od oa]; exact D, hh, hg,
      B' od on' oa bn, by rw [← D' od on', ← D' on' oa]; exact en,
      B' ob om oc bm, by rw [← D' ob om, ← D' om oc]; exact em,
      B' on' op om bp, by rw [← D' on' op, ← D' op om]; exact ep,
      B' on' or op br, by rw [← D' or op]; exact er,
      B' op os om bs, by rw [← D' op os]; exact es,
      B' od ok oc bk, by rw [← D' od ok, ← D' ok oc]; exact ek,
      Space.over_on_line' τ n' NM' n NM ⟨on', oNM, nN⟩,
      Space.over_on_line' τ m' NM' m NM ⟨om, oNM, mN⟩,
      Space.over_on_line' τ a' AB' a AB ⟨oa, oAB, aA⟩,
      Space.over_on_line' τ b' AB' b AB ⟨ob, oAB, bA⟩⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂, f₁₃, f₁₄, f₁₅, f₁₆, f₁₇, f₁₈,
    f₁₉⟩ := F
  have pN : p.onLine NM := by
    have : p'.onLine NM' := by
      have := Space.over_on_line' τ n' NM' n NM ⟨on', oNM, nN⟩
      have := Space.over_on_line' τ m' NM' m NM ⟨om, oNM, mN⟩
      have := B' on' op om bp
      euclid_finish
    exact Space.over_on_line τ p' NM' p NM ⟨op, oNM, this⟩
  have hne : NM ≠ AB := by
    intro e
    have a₁ := Space.over_on_line' τ a' AB' a AB ⟨oa, oAB, aA⟩
    have b₁ := Space.over_on_line' τ b' AB' b AB ⟨ob, oAB, bA⟩
    have m₁ := Space.over_on_line' τ m' AB' m AB ⟨om, oAB, e ▸ mN⟩
    have hbc : b ≠ c := fun e => by subst e; rw [Space.dist_self] at bc; linarith
    have n₁ : a' ≠ b' := fun e => hab (Space.over_unique τ a' a b ⟨oa, e ▸ ob⟩)
    have n₂ : c' ≠ b' := fun e => hbc (Space.over_unique τ b' b c ⟨ob, e ▸ oc⟩)
    have hc' := off_line_of_right a' b' c' AB' ⟨b₁, a₁, n₁.symm, n₂,
      by rw [← A' oa ob oc]; exact B⟩
    have := B' ob om oc bm
    euclid_finish
  refine ⟨by rw [A' od on' op]; exact f₁, by rw [D' on' op]; exact f₂,
    by rw [D' on' or]; exact f₃, by rw [D' od or]; exact f₄, by rw [D' oa or]; exact f₅,
    ⟨NM, AB, nN, pN, aA, bA, τ, hNM, hAB,
      push_parallel NM AB NM' AB' τ ⟨oNM, oAB, hne, f₆⟩⟩,
    by rw [A' od ok op]; exact f₇, by rw [D' ok op]; exact f₈, by rw [D' oc os]; exact f₉,
    by rw [D' od os]; exact f₁₀, by rw [D' oc or]; exact f₁₁, by rw [D' ok or]; exact f₁₂,
    by rw [D' ok os]; exact f₁₃, by rw [D' or os]; exact f₁₄,
    by rw [A' or op ok]; exact f₁₅, by rw [A' os op ok]; exact f₁₆,
    by rw [D' op od]; exact f₁₇, by rw [D' op ob]; exact f₁₈, by rw [D' od ob]; exact f₁₉⟩

/-! The figure turned

The figure is the cube `v 0`–`v 7` with a ridge over each face, `v 8`–`v 19`; turning it
about the axes through the middles of opposite faces, and about the diagonals, carries
the ridges to ridges, and the face `(0, 8, 1, 13, 12)` to each face of the dodecahedron
(`dodecahedronFaces`). So one face proved is all twelve proved, Euclid's "similarly". -/

/-- The figure turned by `σ`: `v ∘ turn σ` has at `i` the point of `v` at `σ`'s `i`th. -/
def turn (σ : List ℕ) (i : ℕ) : ℕ := σ.getD i i

/-- A square face read from its next corner. -/
def rot4 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ | (a, b, c, d) => (b, c, d, a)

/-- A square face read backwards. -/
def rev4 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ | (a, b, c, d) => (d, c, b, a)

/-- The eight readings of a square face. -/
def readings (f : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [f, rot4 f, rot4 (rot4 f), rot4 (rot4 (rot4 f)), rev4 f, rev4 (rot4 f),
    rev4 (rot4 (rot4 f)), rev4 (rot4 (rot4 (rot4 f)))]

/-- A face turned by `σ`. -/
def map4 (σ : List ℕ) : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (a, b, c, d) => (turn σ a, turn σ b, turn σ c, turn σ d)

/-- `σ` carries each face of the cube to a face of the cube. -/
def CubeTurn (σ : List ℕ) : Prop :=
  ∀ f ∈ cubeFaces, ∃ f' ∈ cubeFaces, map4 σ f ∈ readings f'

instance (σ : List ℕ) : Decidable (CubeTurn σ) := by unfold CubeTurn; infer_instance

theorem SquareFace.rot {v : ℕ → Space.Point} {s : ℝ} {f : ℕ × ℕ × ℕ × ℕ}
    (F : SquareFace v s f) : SquareFace v s (rot4 f) := by
  obtain ⟨a, b, c, d⟩ := f
  obtain ⟨⟨π, ha, hb, hc, hd⟩, ab, bc, cd, da, A, B, C, D⟩ := F
  exact ⟨⟨π, hb, hc, hd, ha⟩, bc, cd, da, ab, B, C, D, A⟩

theorem SquareFace.rev {v : ℕ → Space.Point} {s : ℝ} (hs : 0 < s) {f : ℕ × ℕ × ℕ × ℕ}
    (F : SquareFace v s f) : SquareFace v s (rev4 f) := by
  obtain ⟨a, b, c, d⟩ := f
  obtain ⟨⟨π, ha, hb, hc, hd⟩, ab, bc, cd, da, A, B, C, D⟩ := F
  have sy := Space.dist_symm
  have ne := fun {x y : Space.Point} (h : Space.dist x y = s) => ne_of_dist h hs
  have an := Space.angle_symm
  refine ⟨⟨π, hd, hc, hb, ha⟩, by rw [sy]; exact cd, by rw [sy]; exact bc,
    by rw [sy]; exact ab, by rw [sy]; exact da, ?_, ?_, ?_, ?_⟩
  · rw [an (v a) (v d) (v c) ⟨(ne da).symm, ne cd⟩]; exact D
  · rw [an (v d) (v c) (v b) ⟨(ne cd).symm, ne bc⟩]; exact C
  · rw [an (v c) (v b) (v a) ⟨(ne bc).symm, ne ab⟩]; exact B
  · rw [an (v b) (v a) (v d) ⟨(ne ab).symm, ne da⟩]; exact A

theorem SquareFace.reading {v : ℕ → Space.Point} {s : ℝ} (hs : 0 < s)
    {f x : ℕ × ℕ × ℕ × ℕ} (F : SquareFace v s f) (hx : x ∈ readings f) :
    SquareFace v s x := by
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact F
  · exact F.rot
  · exact F.rot.rot
  · exact F.rot.rot.rot
  · exact F.rev hs
  · exact F.rot.rev hs
  · exact F.rot.rot.rev hs
  · exact F.rot.rot.rot.rev hs

/-- The cube turned is a cube. -/
theorem Cube.turn {v : ℕ → Space.Point} {s : ℝ} (σ : List ℕ) (hσ : CubeTurn σ)
    (C : Cube v s) : Cube (fun i => v (turn σ i)) s := by
  refine ⟨C.1, fun f hf => ?_⟩
  obtain ⟨f', hf', hx⟩ := hσ f hf
  have := (C.2 f' hf').reading C.1 hx
  obtain ⟨a, b, c, d⟩ := f
  exact this

/-- The ridge over the square face `abcd` of `v`, parallel to `ab`, its ends `u`, `w`
over `r`, `s` (Euclid's `U`, `V` over `R`, `S`): `n`, `m` the middles of `da`, `bc`, `p`
the centre, the middle of `nm`, `r`, `s` on `nm` at `g` from `p`, `u`, `w` at the height
`g` on the side away from the cube, whose edges `a a'`, … stand at right angles. -/
structure RidgeFacts (h g : ℝ) (a b c d a' b' c' d' u w : Space.Point) (τ : Space.Plane)
    (n m p r s : Space.Point) : Prop where
  ha : a.onPlane τ
  hb : b.onPlane τ
  hc : c.onPlane τ
  hd : d.onPlane τ
  bn : Space.between d n a
  en : Space.dist d n = Space.dist n a
  bm : Space.between b m c
  em : Space.dist b m = Space.dist m c
  bp : Space.between n p m
  ep : Space.dist n p = Space.dist p m
  br : Space.between n r p
  er : Space.dist r p = g
  bs : Space.between p s m
  es : Space.dist p s = g
  Ru : RightToPlane u r τ
  Rw : RightToPlane w s τ
  eu : Space.dist r u = g
  ew : Space.dist s w = g
  Ra : RightToPlane a' a τ
  Rb : RightToPlane b' b τ
  Rc : RightToPlane c' c τ
  Rd : RightToPlane d' d τ
  ua : ¬ u.sameSide a' τ
  ub : ¬ u.sameSide b' τ
  uc : ¬ u.sameSide c' τ
  ud : ¬ u.sameSide d' τ
  wa : ¬ w.sameSide a' τ
  wb : ¬ w.sameSide b' τ
  wc : ¬ w.sameSide c' τ
  wd : ¬ w.sameSide d' τ

/-- A ridge over a face: the face `abcd`, the corners `a'`–`d'` over it, its ends. -/
def RidgeOver (v : ℕ → Space.Point) (h g : ℝ) :
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Space.Point → Space.Point → Prop
  | (a, b, c, d, a', b', c', d'), u, w =>
    ∃ (τ : Space.Plane) (n m p r s : Space.Point),
      RidgeFacts h g (v a) (v b) (v c) (v d) (v a') (v b') (v c') (v d') u w τ n m p r s

/-- The ridge read from the opposite corner. -/
theorem RidgeOver.rot {v : ℕ → Space.Point} {h g : ℝ} {a b c d a' b' c' d' : ℕ}
    {u w : Space.Point} (R : RidgeOver v h g (a, b, c, d, a', b', c', d') u w) :
    RidgeOver v h g (c, d, a, b, c', d', a', b') w u := by
  obtain ⟨τ, n, m, p, r, s, F⟩ := R
  have bs := Space.between_symm
  have sy := Space.dist_symm
  refine ⟨τ, m, n, p, s, r, F.hc, F.hd, F.ha, F.hb, F.bm, F.em, F.bn, F.en,
    (bs _ _ _ F.bp).1, by rw [sy, ← F.ep, sy], (bs _ _ _ F.bs).1, by rw [sy]; exact F.es,
    (bs _ _ _ F.br).1, by rw [sy]; exact F.er, F.Rw, F.Ru, F.ew, F.eu, F.Rc, F.Rd, F.Ra,
    F.Rb, F.wc, F.wd, F.wa, F.wb, F.uc, F.ud, F.ua, F.ub⟩

/-- The six ridges, as the turns carry the first. -/
def ridges : List ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  [((1, 2, 3, 0, 5, 6, 7, 4), 8, 9), ((6, 5, 4, 7, 2, 1, 0, 3), 11, 10),
   ((4, 5, 1, 0, 7, 6, 2, 3), 12, 13), ((6, 2, 1, 5, 7, 3, 0, 4), 15, 14),
   ((3, 2, 6, 7, 0, 1, 5, 4), 16, 17), ((3, 7, 4, 0, 2, 6, 5, 1), 18, 19)]

/-- A ridge turned by `σ`. -/
def mapR (σ : List ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ →
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ
  | ((a, b, c, d, a', b', c', d'), u, w) =>
    ((turn σ a, turn σ b, turn σ c, turn σ d, turn σ a', turn σ b', turn σ c', turn σ d'),
      turn σ u, turn σ w)

/-- A ridge read from the opposite corner. -/
def rotR : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ →
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ
  | ((a, b, c, d, a', b', c', d'), u, w) => ((c, d, a, b, c', d', a', b'), w, u)

/-- `σ` carries each ridge to a ridge. -/
def RidgeTurn (σ : List ℕ) : Prop :=
  ridges.all (fun r => ridges.contains (mapR σ r) || ridges.contains (rotR (mapR σ r)))

/-- The figure of 13.17: the cube with the side `2h`, a ridge over each face, `g` the
greater piece of `h`. -/
def Ridged (v : ℕ → Space.Point) (h g : ℝ) : Prop :=
  Cube v (h + h) ∧ ∀ r ∈ ridges, RidgeOver v h g r.1 (v r.2.1) (v r.2.2)

/-- The figure turned. -/
theorem Ridged.turn {v : ℕ → Space.Point} {h g : ℝ} (σ : List ℕ) (h₁ : CubeTurn σ)
    (h₂ : RidgeTurn σ) (R : Ridged v h g) : Ridged (fun i => v (turn σ i)) h g := by
  refine ⟨R.1.turn σ h₁, fun r hr => ?_⟩
  have h₃ := List.all_eq_true.mp h₂ r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h₃
  rcases h₃ with h | h
  · have := R.2 _ h
    obtain ⟨⟨a, b, c, d, a', b', c', d'⟩, u, w⟩ := r
    exact this
  · have := (R.2 _ h).rot
    obtain ⟨⟨a, b, c, d, a', b', c', d'⟩, u, w⟩ := r
    exact this

/-- The twelve turns: the face `(0, 8, 1, 13, 12)` turned by the `k`th is the `k`th of
`dodecahedronFaces`. -/
def turns : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
   [0, 3, 7, 4, 1, 2, 6, 5, 18, 19, 14, 15, 8, 9, 16, 17, 10, 11, 12, 13],
   [0, 4, 5, 1, 3, 7, 6, 2, 12, 13, 16, 17, 18, 19, 10, 11, 14, 15, 8, 9],
   [2, 1, 5, 6, 3, 0, 4, 7, 14, 15, 18, 19, 9, 8, 13, 12, 11, 10, 17, 16],
   [5, 1, 0, 4, 6, 2, 3, 7, 13, 12, 17, 16, 15, 14, 8, 9, 19, 18, 10, 11],
   [2, 3, 0, 1, 6, 7, 4, 5, 9, 8, 11, 10, 17, 16, 18, 19, 13, 12, 14, 15],
   [2, 6, 7, 3, 1, 5, 4, 0, 17, 16, 13, 12, 14, 15, 11, 10, 18, 19, 9, 8],
   [7, 3, 2, 6, 4, 0, 1, 5, 16, 17, 12, 13, 19, 18, 9, 8, 15, 14, 11, 10],
   [5, 4, 7, 6, 1, 0, 3, 2, 10, 11, 8, 9, 13, 12, 19, 18, 17, 16, 15, 14],
   [7, 4, 0, 3, 6, 5, 1, 2, 19, 18, 15, 14, 11, 10, 12, 13, 9, 8, 16, 17],
   [5, 6, 2, 1, 4, 7, 3, 0, 15, 14, 19, 18, 10, 11, 17, 16, 8, 9, 13, 12],
   [7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 16, 17, 15, 14, 12, 13, 19, 18]]

theorem turns_cube : ∀ σ ∈ turns, CubeTurn σ := by unfold CubeTurn; decide

theorem turns_ridge : ∀ σ ∈ turns, RidgeTurn σ := by unfold RidgeTurn; decide

end Elements.Book13
