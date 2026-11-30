import Elements.Book12.Solids
import Elements.Book12.Prop16

/-
12.17's polyhedron: the order of the vertices of a polygon about the centre, straight
lines at right angles to a straight line or a plane, and the equator.
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- Angles `xoy`, `yoz` on opposite sides of `oy`, together less than two right angles,
make the angle `xoz`, and `oy` is within it. -/
theorem opposite_sum : ∀ (o x y z : Point) (OX OY OZ : Line),
    distinctPointsOnLine o x OX ∧ distinctPointsOnLine o y OY ∧
    distinctPointsOnLine o z OZ ∧ x.opposingSides z OY ∧
    ∠ x:o:y + ∠ y:o:z < ∟ + ∟ →
    ∠ x:o:z = ∠ x:o:y + ∠ y:o:z ∧ x.sameSide y OZ ∧ z.sameSide y OX := by
  euclid_intros
  euclid_apply line_from_points x z as XZ
  have hc : XZ.intersectsLine OY := by euclid_finish
  euclid_apply intersection_lines XZ OY hc as w
  have hw : between x w z := by euclid_finish
  by_cases hwo : w = o
  · subst hwo
    exfalso
    have := flat_angle_onlyif x w z hw
    have := Elements.Book1.proposition_13 y w x z OY XZ
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
    euclid_finish
  by_cases hs : w.sameSide y OX
  · have h₁ := sum_angles_onlyif o x z w OX OZ (by euclid_finish)
    have e₁ : ∠ x:o:w = ∠ x:o:y := by euclid_finish
    have e₂ : ∠ w:o:z = ∠ y:o:z := by euclid_finish
    refine ⟨by linarith, by euclid_finish, by euclid_finish⟩
  · exfalso
    have hb : between w o y := by euclid_finish
    have h₁ := sum_angles_onlyif o x z w OX OZ (by euclid_finish)
    have h₂ := Elements.Book1.proposition_13 x o y w OX OY
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, hb⟩
    have h₃ := Elements.Book1.proposition_13 z o y w OZ OY
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, hb⟩
    have h₄ := (angle_range (Angle.ofPoints x o z)).2
    euclid_finish

/-- Two points `x`, `z` of a circle equally distant from a third `y` are on opposite
sides of the radius `oy`: the circle about `y` through `x` cuts the circle at `x`,
`z`, on opposite sides of the line of the centres. -/
theorem chord_sides : ∀ (o y x z : Point) (α : Circle) (OY : Line),
    o.isCentre α ∧ y.onCircle α ∧ x.onCircle α ∧ z.onCircle α ∧
    distinctPointsOnLine o y OY ∧ |(y─x)| = |(y─z)| ∧ x ≠ z ∧ x ≠ y ∧ z ≠ y ∧
    ∠ y:o:x < ∟ + ∟ ∧ ∠ y:o:z < ∟ + ∟ → x.opposingSides z OY := by
  euclid_intros
  have hx : ¬ x.onLine OY := by
    intro h
    have : between x o y := by euclid_finish
    have := flat_angle_onlyif x o y this
    euclid_finish
  have hz : ¬ z.onLine OY := by
    intro h
    have : between z o y := by euclid_finish
    have := flat_angle_onlyif z o y this
    euclid_finish
  euclid_apply circle_from_points y x as β
  have := circles_intersections_diff_side o y x z α β OY (by euclid_finish)
  exact ⟨hx, hz, this⟩

section
variable {α : Circle} {o : Point} {n : ℕ} {θ : ℝ} {v : ℕ → Point} {L : ℕ → Line}

/-- The sides of a polygon about the centre are equal [Prop. 1.4]. -/
theorem Gon.chord (ho : o.isCentre α) (G : Gon α o n θ v L) (i : ℕ) :
    |(v (i + 1)─v i)| = |(v (i + 1)─v (i + 2))| := by
  have s₁ := G.2.2.2.2.1 i 0 (Nat.zero_lt_succ n)
  have s₂ := G.2.2.2.2.1 (i + 1) n (Nat.lt_succ_self n)
  have e : i + 1 + 2 + n = i + (n + 3) := by omega
  rw [e, G.1 i] at s₂
  have h₁ := G.2.2.2.2.2 i
  have h₂ := G.2.2.2.2.2 (i + 1)
  have := (gon_angle (v i) (v (i + 1)) (v (i + 2)) o (L i) (L (i + 1)) α
    ⟨ho, G.2.2.1 i, G.2.2.1 (i + 1), G.2.2.1 (i + 2), G.2.2.2.1 i, G.2.2.2.1 (i + 1),
      by euclid_finish, by euclid_finish, by rw [h₁, h₂]⟩).1
  euclid_finish

/-- Vertices two apart are distinct. -/
theorem Gon.ne_two (G : Gon α o n θ v L) (i : ℕ) : v i ≠ v (i + 2) := by
  have s₁ := G.2.2.2.2.1 i 0 (Nat.zero_lt_succ n)
  have h := G.2.2.2.1 i
  intro e
  rw [← e] at s₁
  euclid_finish

/-- The angular order of a polygon about the centre: the vertex `m` on from `v l` makes
with it the angle `m θ`, while that is less than two right angles; and the vertex before
it is within the angle [Props. 1.13, 3.? , `opposite_sum`]. -/
theorem Gon.order (ho : o.isCentre α) (G : Gon α o n θ v L) (hθ : 0 < θ) (l : ℕ) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) * θ < ∟ + ∟ →
      ∠ (v l):o:(v (l + m)) = m * θ ∧ v l ≠ v (l + m) ∧
      (2 ≤ m → ∀ M : Line, o.onLine M → (v (l + m)).onLine M →
        (v l).sameSide (v (l + m - 1)) M) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    refine ⟨by simpa using G.2.2.2.2.2 l, (G.2.2.2.1 l).2.2, fun h => by omega⟩
  | succ m hm ih =>
    intro hlt
    have hlt' : (m : ℝ) * θ < ∟ + ∟ := by push_cast at hlt; nlinarith
    obtain ⟨a₁, d₁, s₁⟩ := ih hlt'
    have e₀ : l + m - 1 + 1 = l + m := by omega
    have e₁ : l + m - 1 + 2 = l + (m + 1) := by omega
    have e₂ : l + m + 1 = l + (m + 1) := by omega
    have hy := G.2.2.1 (l + m)
    have hz := G.2.2.1 (l + (m + 1))
    have hx := G.2.2.1 (l + m - 1)
    have hl := G.2.2.1 l
    have hyo : v (l + m) ≠ o := by euclid_finish
    obtain ⟨MY, hMY⟩ := line_from_points o (v (l + m)) hyo.symm
    have ch := G.chord ho (l + m - 1)
    rw [e₀, e₁] at ch
    have hxz := G.ne_two (l + m - 1)
    rw [e₁] at hxz
    have hxy := (G.2.2.2.1 (l + m - 1)).2.2
    rw [e₀] at hxy
    have hyz := (G.2.2.2.1 (l + m)).2.2
    rw [e₂] at hyz
    have g₁ := G.2.2.2.2.2 (l + m - 1)
    rw [e₀] at g₁
    have g₂ := G.2.2.2.2.2 (l + m)
    rw [e₂] at g₂
    have hθ₂ : θ < ∟ + ∟ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have op := chord_sides o (v (l + m)) (v (l + m - 1)) (v (l + (m + 1))) α MY
      ⟨ho, hy, hx, hz, ⟨hMY.1, hMY.2, hyo.symm⟩, ch, hxz, hxy, hyz.symm,
        by
          have hxo : v (l + m - 1) ≠ o := by euclid_finish
          have := angle_symm (v (l + m)) o (v (l + m - 1)) ⟨hyo, hxo.symm⟩
          linarith, by rw [g₂]; exact hθ₂⟩
    have hop : (v l).opposingSides (v (l + (m + 1))) MY := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have e : l + m - 1 = l := by omega
        rw [e] at op
        exact op
      · have := s₁ h MY hMY.1 hMY.2
        refine ⟨by euclid_finish, op.2.1, by euclid_finish⟩
    have hlo : v l ≠ o := by euclid_finish
    have hzo : v (l + (m + 1)) ≠ o := by euclid_finish
    obtain ⟨OL, hOL⟩ := line_from_points o (v l) hlo.symm
    have sum : ∀ OZ : Line, o.onLine OZ → (v (l + (m + 1))).onLine OZ →
        ∠ (v l):o:(v (l + (m + 1))) =
          ∠ (v l):o:(v (l + m)) + ∠ (v (l + m)):o:(v (l + (m + 1)))
          ∧ (v l).sameSide (v (l + m)) OZ := by
      intro OZ h₁ h₂
      obtain ⟨r₁, r₂, -⟩ := opposite_sum o (v l) (v (l + m)) (v (l + (m + 1))) OL MY OZ
        ⟨⟨hOL.1, hOL.2, hlo.symm⟩, ⟨hMY.1, hMY.2, hyo.symm⟩, ⟨h₁, h₂, hzo.symm⟩, hop,
          by rw [a₁, g₂]; push_cast at hlt; linarith⟩
      exact ⟨r₁, r₂⟩
    obtain ⟨OZ, hOZ⟩ := line_from_points o (v (l + (m + 1))) hzo.symm
    refine ⟨?_, ?_, fun _ M h₁ h₂ => ?_⟩
    · rw [(sum OZ hOZ.1 hOZ.2).1, a₁, g₂]; push_cast; ring
    · intro e
      have := hop.2.2
      rw [← e] at this
      exact this (by euclid_finish)
    · have e : l + (m + 1) - 1 = l + m := by omega
      rw [e]
      exact (sum M h₁ h₂).2

end

/-- Perpendiculars `fp`, `f'p'` of equal length on the same side of `ff'` make a
rectangle: `pp'` is `ff'` [Props. 1.28, 1.33]. -/
theorem perp_equal : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ ∧
    |(f─p)| = |(f'─p')| → |(p─p')| = |(f─f')| := by
  euclid_intros
  euclid_apply line_from_points p f as PF
  euclid_apply line_from_points p' f' as PF'
  obtain ⟨par, -⟩ := perp_parallel f f' p p' L PF PF' (by euclid_finish)
  have hpp : p ≠ p' := by
    intro h
    subst h
    have hne : PF ≠ PF' := by
      intro e; subst e; euclid_finish
    exact par (intersection_symm _ _ (intersection_lines_common_point p PF PF'
      ⟨by euclid_finish, by euclid_finish, hne⟩))
  euclid_apply line_from_points p p' as PP
  have := Elements.Book1.proposition_33 p f p' f' PF PF' PP L (by euclid_finish)
  euclid_finish

/-- Perpendiculars `fp`, `f'p'` on the same side of `ff'`: the square on `pp'` is the
squares on `ff'` and on the excess of `fp` over `f'p'` [Props. 1.3, 1.33, 1.29, 1.47]. -/
theorem perp_pair : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ ∧
    |(f'─p')| < |(f─p)| →
    |(p─p')| * |(p─p')| =
      |(f─f')| * |(f─f')| + (|(f─p)| - |(f'─p')|) * (|(f─p)| - |(f'─p')|) := by
  euclid_intros
  euclid_apply line_from_points f p as FP
  euclid_apply line_from_points f' p' as FP'
  obtain ⟨q, hq, hfq⟩ := Elements.Book1.proposition_3 f p f' p' FP FP' (by euclid_finish)
  have hq₁ : ∠ q:f:f' = ∟ := by euclid_finish
  have hq₂ : q.sameSide p' L := by euclid_finish
  have e₁ := perp_equal f f' q p' L ⟨by euclid_finish, hq₂, hq₁, ‹_›, hfq⟩
  euclid_apply line_from_points q p' as QP
  have hpar : ¬ QP.intersectsLine L := by
    obtain ⟨-, h, -⟩ := Elements.Book1.proposition_33 q f p' f' FP FP' QP L
      (by
        obtain ⟨par, -⟩ := perp_parallel f f' q p' L FP FP' (by euclid_finish)
        euclid_finish)
    exact h
  obtain ⟨-, s₁⟩ := perp_parallel f f' p p' L FP FP' (by euclid_finish)
  have hqp' : q ≠ p' := by euclid_finish
  have hbq : between p q f := by euclid_finish
  have r := Elements.Book1.proposition_29_exterior p' f' p q f QP L FP
    ⟨⟨by euclid_finish, by euclid_finish, hqp'⟩, by euclid_finish, by euclid_finish, hbq,
      s₁, hpar⟩
  euclid_apply line_from_points p p' as PP
  have h47 := Elements.Book1.proposition_47 q p p' FP PP QP
    ⟨by euclid_finish, by euclid_finish⟩
  have e₂ : |(f─p)| = |(f─q)| + |(q─p)| := by euclid_finish
  have e₃ : |(p─q)| = |(q─p)| := by euclid_finish
  rw [h47, e₃, e₁, show |(q─p)| = |(f─p)| - |(f'─p')| by linarith]
  ring

/-- The same in space: `s`, `s'` above `f`, `f'` of `π` on one side, the higher `s`: the
square on `ss'` is the squares on `ff'` and on the excess of the heights [Prop. 11.6]. -/
theorem above_pair {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f')
    (hlt : Space.dist s' f' < Space.dist s f) :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f - Space.dist s' f') * (Space.dist s f - Space.dist s' f') := by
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
  have sd := pull_same_side s s' F s₂ s₂' F₂ ρ π ⟨os, os', oF, hFπ, hss⟩
  have := perp_pair f₂ f₂' s₂ s₂' F₂ ⟨⟨Space.over_on_line' ρ f₂ F₂ f F ⟨of, oF, fF⟩,
    Space.over_on_line' ρ f₂' F₂ f' F ⟨of', oF, f'F⟩,
    fun e => hff (Space.over_unique ρ f₂ f f' ⟨of, e ▸ of'⟩)⟩, sd, a₁, a₂, by
      rw [← Space.over_dist ρ f₂' s₂' f' s' ⟨of', os'⟩,
        ← Space.over_dist ρ f₂ s₂ f s ⟨of, os⟩,
        Space.dist_symm f' s', Space.dist_symm f s]
      exact hlt⟩
  rw [← Space.over_dist ρ s₂ s₂' s s' ⟨os, os'⟩,
    ← Space.over_dist ρ f₂ f₂' f f' ⟨of, of'⟩,
    ← Space.over_dist ρ f₂ s₂ f s ⟨of, os⟩, ← Space.over_dist ρ f₂' s₂' f' s' ⟨of', os'⟩]
    at this
  rw [Space.dist_symm s f, Space.dist_symm s' f']
  exact this

/-- `s`, `s'` above `f`, `f'` of `π` on one side at equal heights: `ss'` is `ff'`. -/
theorem above_equal {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f')
    (he : Space.dist s' f' = Space.dist s f) : Space.dist s s' = Space.dist f f' := by
  have hsf : s ≠ f := fun e => Rs.2.1 (e ▸ Rs.1)
  have hsf' : s' ≠ f' := fun e => Rs'.2.1 (e ▸ Rs'.1)
  obtain ⟨S, sS, fS⟩ := Space.line_from_points s f hsf
  obtain ⟨S', sS', fS'⟩ := Space.line_from_points s' f' hsf'
  obtain ⟨ρ, hSρ, hS'ρ, -⟩ := Elements.Book11.proposition_6 s f s' f' S S' π
    ⟨Rs, Rs', hff, sS, fS, sS', fS'⟩
  have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane ρ) => Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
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
  have sd := pull_same_side s s' F s₂ s₂' F₂ ρ π ⟨os, os', oF, hFπ, hss⟩
  have := perp_equal f₂ f₂' s₂ s₂' F₂ ⟨⟨Space.over_on_line' ρ f₂ F₂ f F ⟨of, oF, fF⟩,
    Space.over_on_line' ρ f₂' F₂ f' F ⟨of', oF, f'F⟩,
    fun e => hff (Space.over_unique ρ f₂ f f' ⟨of, e ▸ of'⟩)⟩, sd, a₁, a₂, by
      rw [← Space.over_dist ρ f₂' s₂' f' s' ⟨of', os'⟩,
        ← Space.over_dist ρ f₂ s₂ f s ⟨of, os⟩, Space.dist_symm f' s',
        Space.dist_symm f s]
      exact he.symm⟩
  rw [← Space.over_dist ρ s₂ s₂' s s' ⟨os, os'⟩,
    ← Space.over_dist ρ f₂ f₂' f f' ⟨of, of'⟩] at this
  exact this

/-- The polygon of `4 · 2ᵏ` sides. -/
theorem gonN_add (k : ℕ) : gonN k + 3 = 4 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gonN, pow_succ]; omega

/-- The equator of the polyhedron: the polygon `v` of `4 · 2ᵏ` sides in the circle `α`
about `o'`, placed on the plane `π` at `K`, the centre at `o`. -/
structure Equator (π : Space.Plane) (o : Space.Point) (o' : Point) (α : Circle) (k : ℕ)
    (v : ℕ → Point) (L : ℕ → Line) (K : ℕ → Space.Point) : Prop where
  ho : o'.isCentre α
  oo : π.over o' o
  G : IsGon α o' k v L
  oK : ∀ i, π.over (v i) (K i)
  hθ : ∟ / 2 ^ k < ∟

namespace Equator
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

theorem right_pos (E : Equator π o o' α k v L K) : 0 < ∟ := by
  have h := E.hθ
  by_contra h'
  have : ∟ ≤ ∟ / 2 ^ k := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

theorem θ_pos (E : Equator π o o' α k v L K) : 0 < ∟ / 2 ^ k :=
  div_pos E.right_pos (by positivity)

/-- The vertex `m` on from `v j`, for `m` up to half the sides, makes with it the angle
`m θ`. -/
theorem angle (E : Equator π o o' α k v L K) (j m : ℕ) (h₁ : 1 ≤ m) (h₂ : m < 2 * 2 ^ k) :
    ∠ (v j):o':(v (j + m)) = m * (∟ / 2 ^ k) ∧ v j ≠ v (j + m) := by
  have hlt : (m : ℝ) * (∟ / 2 ^ k) < ∟ + ∟ := by
    have : (m : ℝ) < 2 * 2 ^ k := by exact_mod_cast h₂
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [E.right_pos]
  have := E.G.order E.ho E.θ_pos j m h₁ hlt
  exact ⟨this.1, this.2.1⟩

/-- A quarter of the polygon is a right angle. -/
theorem quarter (E : Equator π o o' α k v L K) (j : ℕ) :
    ∠ (v j):o':(v (j + 2 ^ k)) = ∟ := by
  have := (E.angle j (2 ^ k) (Nat.one_le_two_pow)
    (by have := Nat.one_le_two_pow (n := k); omega)).1
  rw [this]; push_cast; field_simp

/-- The vertex `v (j + i)` is off the radius to `v j`. -/
theorem off (E : Equator π o o' α k v L K) (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 * 2 ^ k)
    (M : Line) (hoM : o'.onLine M) (hvM : (v j).onLine M) : ¬ (v (j + i)).onLine M := by
  obtain ⟨a, d⟩ := E.angle j i h₁ h₂
  have hlt : (i : ℝ) * (∟ / 2 ^ k) < ∟ + ∟ := by
    have : (i : ℝ) < 2 * 2 ^ k := by exact_mod_cast h₂
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [E.right_pos]
  have := E.G.2.2.1 j
  have := E.G.2.2.1 (j + i)
  have := E.ho
  intro h
  have hb : between (v (j + i)) o' (v j) := by euclid_finish
  have := flat_angle_onlyif _ _ _ hb
  have hvo : v j ≠ o' := by euclid_finish
  have hwo : v (j + i) ≠ o' := by euclid_finish
  have := angle_symm (v j) o' (v (j + i)) ⟨hvo, hwo.symm⟩
  linarith

/-- The foot `f` of the perpendicular from `v (j + i)`, `0 < i` less than a quarter, on
the radius to `v j` [Props. 1.12, `foot_between`]. -/
theorem foot (E : Equator π o o' α k v L K) (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    ∃ f : Point, between o' f (v j) ∧ ∠ o':f:(v (j + i)) = ∟ ∧
      ∠ (v j):f:(v (j + i)) = ∟ := by
  have hj := E.G.2.2.1 j
  have := E.ho
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  have hx := E.off j i h₁ (by omega) M hoM hvM
  obtain ⟨a, -⟩ := E.angle j i h₁ (by omega)
  have hacute : ∠ (v j):o':(v (j + i)) < ∟ := by
    rw [a]
    have : (i : ℝ) < 2 ^ k := by exact_mod_cast h₂
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [E.right_pos]
  obtain ⟨h, hM, hh⟩ := Elements.Book1.proposition_12 o' (v j) (v (j + i)) M
    ⟨⟨hoM, hvM, hvo.symm⟩, hx⟩
  obtain ⟨m, hmM, hmo, hr⟩ : ∃ m, m.onLine M ∧ m ≠ o' ∧ ∠ o':m:(v (j + i)) = ∟ := by
    rcases hh with ⟨hho, hr⟩ | ⟨hhy, hr⟩
    · exact ⟨h, hM, hho, hr⟩
    · by_cases hho : h = o'
      · subst hho; linarith
      have hhx : h ≠ v (j + i) := fun e => hx (e ▸ hM)
      obtain ⟨N, hN⟩ := line_from_points h (v (j + i)) hhx
      exact ⟨h, hM, hho, right_angle_on_lines (v j) h (v (j + i)) o' (v (j + i)) M N
        (by euclid_finish)⟩
  have hb := foot_between o' (v j) (v (j + i)) m M ⟨⟨hoM, hvM, hvo.symm⟩, hx, hmM, hmo,
    by have := E.G.2.2.1 (j + i); euclid_finish, hr, hacute⟩
  have hmx : m ≠ v (j + i) := fun e => hx (e ▸ hmM)
  obtain ⟨N, hN⟩ := line_from_points m (v (j + i)) hmx
  exact ⟨m, hb, hr, right_angle_on_lines o' m (v (j + i)) (v j) (v (j + i)) M N
    (by euclid_finish)⟩

/-- Vertices within half the polygon on from `v j` are on one side of its radius. -/
theorem side (E : Equator π o o' α k v L K) (j i i' : ℕ) (h₁ : 1 ≤ i) (h₂ : i < i')
    (h₃ : i' < 2 * 2 ^ k) (M : Line) (hoM : o'.onLine M) (hvM : (v j).onLine M) :
    (v (j + i)).sameSide (v (j + i')) M := by
  have hj := E.G.2.2.1 j
  have hi := E.G.2.2.1 (j + i)
  have hi' := E.G.2.2.1 (j + i')
  have := E.ho
  have q₁ := E.angle j i h₁ (by omega)
  have q₂ := E.angle j i' (by omega) (by omega)
  have q₃ := E.angle (j + i) (i' - i) (by omega) (by omega)
  have e : j + i + (i' - i) = j + i' := by omega
  rw [e] at q₃
  have hvo : v (j + i') ≠ o' := by euclid_finish
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v (j + i')) hvo.symm
  have x₁ := E.off j i h₁ (by omega) M hoM hvM
  have x₂ := E.off j i' (by omega) (by omega) M hoM hvM
  have x₃ : ¬ (v (j + i)).onLine M' := by
    have := E.off (j + i) (i' - i) (by omega) (by omega)
    rw [e] at this
    intro h
    have hio : v (j + i) ≠ o' := by euclid_finish
    obtain ⟨M'', h₁', h₂'⟩ := line_from_points o' (v (j + i)) hio.symm
    have : M'' = M' := by euclid_finish
    subst this
    exact this M'' h₁' h₂' hvM'
  have hs : ∠ (v j):o':(v (j + i')) =
      ∠ (v j):o':(v (j + i)) + ∠ (v (j + i)):o':(v (j + i')) := by
    rw [q₁.1, q₂.1, q₃.1]; push_cast [Nat.cast_sub h₂.le]; ring
  have := (sum_angles_if o' (v j) (v (j + i')) (v (j + i)) M M' ⟨hoM, hoM', hvM, hvM',
    by euclid_finish, hvo.symm, x₁, x₃, fun h => x₂ (h ▸ hvM'), hs⟩).2
  euclid_finish

end Equator

/-- The points of the equator turned up about the radii towards the pole `P`: the foot
`f j i` of the perpendicular from `v (j + i)` on the radius to `v j`, placed at `F j i`,
and `S j i` above it at the height of `v (j + i)` from it, on the side of `P`. -/
def Turned (π : Space.Plane) (o' : Point) (v : ℕ → Point) (P : Space.Point) (n : ℕ)
    (f : ℕ → ℕ → Point) (F S : ℕ → ℕ → Space.Point) : Prop :=
  ∀ j i, 1 ≤ i → i < n → between o' (f j i) (v j) ∧ ∠ (v j):(f j i):(v (j + i)) = ∟ ∧
    π.over (f j i) (F j i) ∧ RightToPlane (S j i) (F j i) π ∧ (S j i).sameSide P π ∧
    Space.dist (S j i) (F j i) = |(f j i─v (j + i))|

theorem Equator.exists_turned {π : Space.Plane} {o : Space.Point} {o' : Point}
    {α : Circle} {k : ℕ} {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}
    (E : Equator π o o' α k v L K) (P : Space.Point) (hP : ¬ P.onPlane π) :
    ∃ (f : ℕ → ℕ → Point) (F S : ℕ → ℕ → Space.Point), Turned π o' v P (2 ^ k) f F S := by
  have H : ∀ j i, ∃ (x : Point) (X Y : Space.Point), 1 ≤ i → i < 2 ^ k →
      between o' x (v j) ∧ ∠ (v j):x:(v (j + i)) = ∟ ∧ π.over x X ∧
      RightToPlane Y X π ∧ Y.sameSide P π ∧ Space.dist Y X = |(x─v (j + i))| := by
    intro j i
    by_cases hi : 1 ≤ i ∧ i < 2 ^ k
    · obtain ⟨x, hb, -, hr⟩ := E.foot j i hi.1 hi.2
      obtain ⟨X, oX⟩ := Space.push_point x π
      obtain ⟨Kx, oKx⟩ := Space.push_point (v (j + i)) π
      have hxv : X ≠ Kx := by
        intro e
        rw [e] at oX
        have := Space.over_inj π x (v (j + i)) Kx ⟨oX, oKx⟩
        subst this
        have h₁ := E.G.2.2.1 (j + i)
        have h₂ := E.G.2.2.1 j
        have := E.ho
        have hin := circle_points_between o' (v j) (v (j + i)) α
          ⟨by euclid_finish, by euclid_finish, hb⟩
        euclid_finish
      obtain ⟨Y, RY, sY, hY⟩ := raise (Space.over_on_plane π x X oX) hP hxv
      refine ⟨x, X, Y, fun _ _ => ⟨hb, hr, oX, RY, sY, ?_⟩⟩
      rw [hY, Space.over_dist π x (v (j + i)) X Kx ⟨oX, oKx⟩]
    · obtain ⟨x⟩ : Nonempty Point := ⟨o'⟩
      obtain ⟨X⟩ : Nonempty Space.Point := ⟨P⟩
      exact ⟨x, X, X, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hi⟩
  choose f F S h using H
  exact ⟨f, F, S, fun j i h₁ h₂ => h j i h₁ h₂⟩

/-- The point `i` of the meridian through `v j`: the equator at `0`, the pole at `n`. -/
def merid (n : ℕ) (K : ℕ → Space.Point) (P : Space.Point) (S : ℕ → ℕ → Space.Point)
    (j i : ℕ) : Space.Point :=
  if i = 0 then K j else if i = n then P else S j i

/-- The foot for the point `i` of the meridian: the centre at the pole. -/
def ftE (n : ℕ) (o' : Point) (f : ℕ → ℕ → Point) (j i : ℕ) : Point :=
  if i = n then o' else f j i

/-- The foot placed on `π`. -/
def FtE (n : ℕ) (o : Space.Point) (F : ℕ → ℕ → Space.Point) (j i : ℕ) : Space.Point :=
  if i = n then o else F j i

/-- The square on `xs` is those on `xf`, `fs`, `s` above `f` [Prop. 1.47]. -/
theorem above_dist {π : Space.Plane} {s f x : Space.Point} (Rs : RightToPlane s f π)
    (hx : x.onPlane π) (hxf : x ≠ f) :
    Space.dist x s * Space.dist x s =
      Space.dist x f * Space.dist x f + Space.dist f s * Space.dist f s := by
  have hsf : s ≠ f := fun e => Rs.2.1 (e ▸ Rs.1)
  have hsx : s ≠ x := fun e => Rs.2.1 (e ▸ hx)
  obtain ⟨T⟩ := (⟨tri_of_off Rs.1 hx (Ne.symm hxf) Rs.2.1⟩ :
    Nonempty (∃ AB BT TA : Space.Line, Space.formTriangle f x s AB BT TA))
  obtain ⟨AB, BT, TA, hT⟩ := T
  have := Elements.Book11.proposition_1_47 f x s AB BT TA ⟨hT, by
    rw [Space.angle_symm x f s ⟨hxf, hsf⟩]; exact Rs.2.2 x hx hxf⟩
  exact this

theorem sq_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- Points `x`, `x'` of `π` at right angles to `M` at `a`, `a'`, on one side, turned up
to `s`, `s'` above `a`, `a'` at the same heights, on one side of `π`: `ss'` is `xx'`
(`perp_pair`, `above_pair`). -/
theorem turn_pair {π : Space.Plane} {a a' x x' : Point} {A A' s s' : Space.Point}
    {M : Line} (oA : π.over a A) (oA' : π.over a' A') (haM : a.onLine M)
    (ha'M : a'.onLine M) (hne : a ≠ a') (hxs : x.sameSide x' M) (r₁ : ∠ x:a:a' = ∟)
    (r₂ : ∠ x':a':a = ∟) (Rs : RightToPlane s A π) (Rs' : RightToPlane s' A' π)
    (hss : s.sameSide s' π) (d₁ : Space.dist s A = |(a─x)|)
    (d₂ : Space.dist s' A' = |(a'─x')|) : Space.dist s s' = |(x─x')| := by
  have hAA : A ≠ A' := fun e => hne (Space.over_inj π a a' A ⟨oA, e ▸ oA'⟩)
  have eAA := Space.over_dist π a a' A A' ⟨oA, oA'⟩
  have hM : distinctPointsOnLine a a' M := ⟨haM, ha'M, hne⟩
  have n₁ := Space.dist_nonneg s s'
  have n₂ : 0 ≤ |(x─x')| := segment_gte_zero (x─x')
  rcases lt_trichotomy |(a'─x')| |(a─x)| with h | h | h
  · have p₁ := perp_pair a a' x x' M ⟨hM, hxs, r₁, r₂, h⟩
    have p₂ := above_pair Rs Rs' hss hAA (by rw [d₁, d₂]; exact h)
    rw [d₁, d₂, eAA] at p₂
    exact sq_inj n₁ n₂ (by rw [p₂, p₁])
  · have := above_equal Rs Rs' hss hAA (by rw [d₁, d₂, h])
    rw [this, eAA]
    exact (perp_equal a a' x x' M ⟨hM, hxs, r₁, r₂, h.symm⟩).symm
  · have p₁ := perp_pair a' a x' x M ⟨⟨ha'M, haM, hne.symm⟩, by euclid_finish, r₂, r₁, h⟩
    have p₂ := above_pair Rs' Rs (Space.same_side_symm s s' π hss) hAA.symm
      (by rw [d₁, d₂]; exact h)
    rw [d₁, d₂, Space.over_dist π a' a A' A ⟨oA', oA⟩] at p₂
    have e₁ := Space.dist_symm s' s
    have e₂ : |(x'─x)| = |(x─x')| := by euclid_finish
    have e₃ : |(a'─a)| = |(a─a')| := by euclid_finish
    rw [e₁, e₃] at p₂
    rw [e₂, e₃] at p₁
    exact sq_inj n₁ n₂ (by rw [p₂, p₁])

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The point `i` of a meridian, `1 ≤ i ≤ n`, is above its foot. -/
theorem col (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|) (j i : ℕ) (h₁ : 1 ≤ i)
    (h₂ : i ≤ 2 ^ k) :
    (ftE (2 ^ k) o' f j i = o' ∨ between o' (ftE (2 ^ k) o' f j i) (v j)) ∧
    ∠ (v j):(ftE (2 ^ k) o' f j i):(v (j + i)) = ∟ ∧
    π.over (ftE (2 ^ k) o' f j i) (FtE (2 ^ k) o F j i) ∧
    RightToPlane (merid (2 ^ k) K P S j i) (FtE (2 ^ k) o F j i) π ∧
    (merid (2 ^ k) K P S j i).sameSide P π ∧
    Space.dist (merid (2 ^ k) K P S j i) (FtE (2 ^ k) o F j i) =
      |(ftE (2 ^ k) o' f j i─v (j + i))| := by
  have hi0 : i ≠ 0 := by omega
  unfold merid ftE FtE
  rcases lt_or_eq_of_le h₂ with h | h
  · have hn : i ≠ 2 ^ k := by omega
    simp only [hi0, hn, ↓reduceIte]
    obtain ⟨a, b, c, d, e, g⟩ := T j i h₁ h
    exact ⟨Or.inr a, b, c, d, e, g⟩
  · subst h
    simp only [hi0, ↓reduceIte]
    refine ⟨Or.inl trivial, ?_, E.oo, RP, Space.same_side_refl P π RP.2.1, ?_⟩
    · exact E.quarter j
    · rw [hP]
      have := E.ho
      have := E.G.2.2.1 0
      have := E.G.2.2.1 (j + 2 ^ k)
      euclid_finish

variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

/-- The foot of the point `i` of the meridian, `1 ≤ i ≤ n`, is on the radius, inside the
circle, and not at `v j`. -/
theorem foot_on (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ 2 ^ k) (M : Line) (hoM : o'.onLine M)
    (hvM : (v j).onLine M) :
    (ftE (2 ^ k) o' f j i).onLine M ∧ ftE (2 ^ k) o' f j i ≠ v j ∧
      (ftE (2 ^ k) o' f j i).insideCircle α := by
  have h := (col E T RP hP j i h₁ h₂).1
  have := E.ho
  have := E.G.2.2.1 j
  rcases h with e | e
  · rw [e]; exact ⟨hoM, by euclid_finish, by euclid_finish⟩
  · exact ⟨by euclid_finish, by euclid_finish,
      circle_points_between o' (v j) _ α ⟨by euclid_finish, by euclid_finish, e⟩⟩

/-- The points of the meridian are on the sphere. -/
theorem merid_radius (j i : ℕ) (h : i ≤ 2 ^ k) :
    Space.dist o (merid (2 ^ k) K P S j i) = |(o'─v (j + i))| := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [merid, ↓reduceIte, add_zero]
    exact Space.over_dist π o' (v j) o (K j) ⟨E.oo, E.oK j⟩
  obtain ⟨-, r, oA, R, -, d⟩ := col E T RP hP j i hi h
  have := E.ho
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨aM, avj, ain⟩ := foot_on E T RP hP j i hi h M hoM hvM
  by_cases ha : ftE (2 ^ k) o' f j i = o'
  · have hA : FtE (2 ^ k) o F j i = o := by
      rw [ha] at oA; exact Space.over_unique π o' _ _ ⟨oA, E.oo⟩
    rw [hA] at d
    rw [Space.dist_symm, d, ha]
  · set a := ftE (2 ^ k) o' f j i
    set A := FtE (2 ^ k) o F j i
    have hAo : o ≠ A := fun e => ha (Space.over_inj π a o' o ⟨e ▸ oA, E.oo⟩)
    have e₁ := above_dist R (Space.over_on_plane π o' o E.oo) hAo
    rw [Space.dist_symm A, d, Space.over_dist π o' a o A ⟨E.oo, oA⟩] at e₁
    have hi' := E.G.2.2.1 (j + i)
    have hxM : ¬ (v (j + i)).onLine M := by
      rcases lt_or_eq_of_le h with h' | h'
      · exact E.off j i hi (by omega) M hoM hvM
      · subst h'; exact E.off j (2 ^ k) hi (by omega) M hoM hvM
    have hax : a ≠ v (j + i) := fun e => hxM (e ▸ aM)
    obtain ⟨AX, hAX⟩ := line_from_points a (v (j + i)) hax
    have r' := right_angle_on_lines (v j) a (v (j + i)) o' (v (j + i)) M AX
      (by euclid_finish)
    obtain ⟨OX, hOX⟩ := line_from_points o' (v (j + i)) (by euclid_finish)
    have q := Elements.Book1.proposition_47 a o' (v (j + i)) M OX AX
      ⟨by euclid_finish, r'⟩
    exact sq_inj (Space.dist_nonneg _ _) (segment_gte_zero _) (by
      rw [e₁, q])

omit T RP hP in
/-- The vertices a quarter on or less are off the radius. -/
theorem vert_off (j i : ℕ) (hi : 1 ≤ i) (h : i ≤ 2 ^ k) (M : Line) (hoM : o'.onLine M)
    (hvM : (v j).onLine M) : ¬ (v (j + i)).onLine M := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact E.off j i hi (by omega) M hoM hvM
  · subst h'; exact E.off j (2 ^ k) hi (by omega) M hoM hvM

/-- The points of a meridian are as far apart as the vertices of the equator they are
turned up from. -/
theorem merid_dist (j i i' : ℕ) (h₁ : i < i') (h₂ : i' ≤ 2 ^ k) :
    Space.dist (merid (2 ^ k) K P S j i) (merid (2 ^ k) K P S j i') =
      |(v (j + i)─v (j + i'))| := by
  have := E.ho
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨-, r', oA', R', s', d'⟩ := col E T RP hP j i' (by omega) h₂
  obtain ⟨a'M, a'v, a'in⟩ := foot_on E T RP hP j i' (by omega) h₂ M hoM hvM
  have hx' := vert_off E j i' (by omega) h₂ M hoM hvM
  have hi' := E.G.2.2.1 (j + i')
  set a' := ftE (2 ^ k) o' f j i'
  set A' := FtE (2 ^ k) o F j i'
  have ha'x : a' ≠ v (j + i') := fun e => hx' (e ▸ a'M)
  obtain ⟨AX', hAX'⟩ := line_from_points a' (v (j + i')) ha'x
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- from the equator
    have hm : merid (2 ^ k) K P S j 0 = K j := by simp [merid]
    rw [hm, add_zero]
    have hKA : K j ≠ A' := fun e => a'v (Space.over_inj π a' (v j) A' ⟨oA', e ▸ E.oK j⟩)
    have e₁ := above_dist R' (Space.over_on_plane π (v j) (K j) (E.oK j)) hKA
    rw [Space.dist_symm A', d', Space.over_dist π (v j) a' (K j) A' ⟨E.oK j, oA'⟩] at e₁
    obtain ⟨VX, hVX⟩ := line_from_points (v j) (v (j + i')) (by euclid_finish)
    have q := Elements.Book1.proposition_47 a' (v j) (v (j + i')) M VX AX'
      ⟨by euclid_finish, r'⟩
    exact sq_inj (Space.dist_nonneg _ _) (segment_gte_zero _) (by rw [e₁, q])
  · obtain ⟨-, r, oA, R, s₀, d⟩ := col E T RP hP j i hi (by omega)
    obtain ⟨aM, av, ain⟩ := foot_on E T RP hP j i hi (by omega) M hoM hvM
    have hx := vert_off E j i hi (by omega) M hoM hvM
    have hxs := E.side j i i' hi h₁ (by omega) M hoM hvM
    have hii := E.G.2.2.1 (j + i)
    set a := ftE (2 ^ k) o' f j i
    set A := FtE (2 ^ k) o F j i
    have hax : a ≠ v (j + i) := fun e => hx (e ▸ aM)
    obtain ⟨AX, hAX⟩ := line_from_points a (v (j + i)) hax
    have hne : a ≠ a' := by
      intro e
      have hxx : v (j + i) ≠ v (j + i') := by
        have := (E.angle (j + i) (i' - i) (by omega) (by omega)).2
        rwa [show j + i + (i' - i) = j + i' by omega] at this
      have e' : AX = AX' := by
        rw [← e] at hAX'
        exact perp_unique a (v j) (v (j + i)) (v (j + i')) M AX AX'
          ⟨aM, hvM, av, hx, hx', by euclid_finish, by rw [e]; euclid_finish,
            ⟨hAX.2, hAX.1, hax.symm⟩, ⟨hAX'.2, hAX'.1, by rw [e]; exact ha'x.symm⟩⟩
      rw [← e'] at hAX'
      have := circle_line_intersections a (v (j + i)) (v (j + i')) AX α
        ⟨hAX.1, hAX.2, hAX'.2, ain, hii, hi', hxx⟩
      euclid_finish
    have q₁ := right_angle_on_lines (v j) a (v (j + i)) a' (v (j + i)) M AX
      (by euclid_finish)
    have q₂ := right_angle_on_lines (v j) a' (v (j + i')) a (v (j + i')) M AX'
      (by euclid_finish)
    exact turn_pair oA oA' aM a'M hne hxs (by euclid_finish) (by euclid_finish) R R'
      (Space.same_side_trans _ P _ π ⟨s₀, Space.same_side_symm _ P π s'⟩) d d'

end

/-! The faces in their circles -/

/-- The perpendicular `xh` on `ab` from a point equally distant from `a`, `b`, falling at
`h` other than `a`, falls on the middle of `ab` [Prop. 1.47]. -/
theorem foot_middle_of : ∀ (x a b h : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ x.onLine AB ∧ |(x─a)| = |(x─b)| ∧ h.onLine AB ∧
    h ≠ a ∧ ∠ a:h:x = ∟ →
    between a h b ∧ ∠ x:h:a = ∟ ∧ ∠ x:h:b = ∟ ∧ |(h─a)| = |(h─b)| := by
  euclid_intros
  have hxh : x ≠ h := by euclid_finish
  euclid_apply line_from_points x h as XH
  euclid_apply line_from_points x a as XA
  have q₁ := Elements.Book1.proposition_47 h x a XH XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have hhb : h ≠ b := by
    intro e
    subst e
    have hp : 0 < |(h─a)| := by euclid_finish
    rw [‹|(x─a)| = |(x─h)|›] at q₁
    nlinarith [mul_pos hp hp]
  euclid_apply line_from_points x b as XB
  have r := right_angle_on_lines a h x b x AB XH (by euclid_finish)
  have q₂ := Elements.Book1.proposition_47 h x b XH XB AB
    ⟨by euclid_finish, by euclid_finish⟩
  have e : |(h─a)| = |(h─b)| := by
    rw [‹|(x─a)| = |(x─b)|›] at q₁
    exact sq_inj (segment_gte_zero _) (segment_gte_zero _) (by linarith)
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, e⟩

/-- The perpendicular `xm` from a point equally distant from `a`, `b` falls on the middle
of `ab` [Props. 1.12, 1.47]. -/
theorem foot_middle : ∀ (x a b : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ x.onLine AB ∧ |(x─a)| = |(x─b)| →
    ∃ m : Point, between a m b ∧ ∠ x:m:a = ∟ ∧ ∠ x:m:b = ∟ ∧ |(m─a)| = |(m─b)| := by
  euclid_intros
  obtain ⟨h, hh, hr⟩ := Elements.Book1.proposition_12 a b x AB (by euclid_finish)
  rcases hr with ⟨hha, hr⟩ | ⟨hhb, hr⟩
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := foot_middle_of x a b h AB (by euclid_finish)
    exact ⟨h, b₁, b₂, b₃, b₄⟩
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := foot_middle_of x b a h AB (by euclid_finish)
    exact ⟨h, by euclid_finish, b₃, b₂, b₄.symm⟩

/-- A straight line `N` through `x` at right angles to `AB` at `m` meets the parallel
`DC` at `z`, at right angles [Props. 1.29, 1.30]. -/
theorem perp_cross : ∀ (x m a y : Point) (AB DC N : Line),
    m.onLine AB ∧ a.onLine AB ∧ a ≠ m ∧ ¬ x.onLine AB ∧ ∠ x:m:a = ∟ ∧ x.onLine N ∧
    m.onLine N ∧ y.onLine DC ∧ ¬ AB.intersectsLine DC ∧ ¬ m.onLine DC ∧
    ¬ x.onLine DC →
    ∃ z : Point, z.onLine DC ∧ z.onLine N ∧
      ∀ w : Point, w.onLine DC → w ≠ z → ∠ x:z:w = ∟ := by
  euclid_intros
  have hxm : x ≠ m := by euclid_finish
  have hc : N.intersectsLine DC := by
    by_contra h
    have := parallel_line_unique m DC AB N ⟨‹_›, ‹_›, ‹_›,
      fun h' => ‹¬ AB.intersectsLine DC› (intersection_symm _ _ h'),
      fun h' => h (intersection_symm _ _ h')⟩
    subst this
    contradiction
  obtain ⟨z, hzN, hzD⟩ := intersection_lines N DC hc
  have hzm : z ≠ m := by euclid_finish
  have haN : ¬ a.onLine N := by euclid_finish
  obtain ⟨y', hy'D, hy'z⟩ : ∃ y' : Point, y'.onLine DC ∧ y' ≠ z := by
    obtain ⟨p, hp⟩ := exists_distincts_points_on_line DC z
    exact ⟨p, hp.2, hp.1.symm⟩
  obtain ⟨d', hd'D, hd'⟩ : ∃ d' : Point, d'.onLine DC ∧ a.opposingSides d' N := by
    have hy'N : ¬ y'.onLine N := by euclid_finish
    by_cases hs : a.sameSide y' N
    · obtain ⟨w, hw⟩ := extend_point DC y' z ⟨hy'D, hzD, hy'z⟩
      exact ⟨w, by euclid_finish, by euclid_finish⟩
    · exact ⟨y', hy'D, haN, hy'N, hs⟩
  have hd'z : d' ≠ z := by euclid_finish
  have e := Elements.Book1.proposition_29_alternate a d' m z AB DC N
    ⟨⟨‹_›, ‹_›, ‹_›⟩, ⟨hzD, hd'D, hd'z.symm⟩, ⟨‹_›, hzN, hzm.symm⟩, hd', ‹_›⟩
  have r₁ := right_angle_on_lines a m x a z AB N (by euclid_finish)
  refine ⟨z, hzD, hzN, fun w hwD hwz => ?_⟩
  have hxz : x ≠ z := fun e => ‹¬ x.onLine DC› (e ▸ hzD)
  have hND : N ≠ DC := fun e => ‹¬ x.onLine DC› (e ▸ ‹x.onLine N›)
  exact right_angle_on_lines m z d' x w N DC
    ⟨hzN, ‹_›, ‹_›, hzD, hd'D, hwD, hzm.symm, hxz, hd'z, hwz, hND, by linarith⟩

/-- A point `a` nearer to `d` than to `c` is on the side of `d` of the straight line
`N` at right angles to `dc` at its middle `z` [Props. 1.4, 1.20]. -/
theorem nearer_side : ∀ (a d c z x : Point) (N DC : Line),
    distinctPointsOnLine d c DC ∧ between d z c ∧ |(z─d)| = |(z─c)| ∧ z.onLine N ∧
    x.onLine N ∧ ¬ x.onLine DC ∧ ∠ x:z:d = ∟ ∧ ∠ x:z:c = ∟ ∧ |(a─d)| < |(a─c)| →
    a.sameSide d N := by
  rintro a d c z x N DC ⟨⟨hd, hc, hdc⟩, hb, hzz, hzN, hxN, hxD, r₁, r₂, hlt⟩
  have hzD : z.onLine DC := by euclid_finish
  have hzd : z ≠ d := by euclid_finish
  have hzc : z ≠ c := by euclid_finish
  have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
  have hND : N ≠ DC := fun e => hxD (e ▸ hxN)
  have hdN : ¬ d.onLine N := fun h => hzd (by
    by_contra h'
    exact hND (two_points_determine_line z d N DC ⟨⟨hzN, h, h'⟩, hzD, hd⟩))
  have hcN : ¬ c.onLine N := fun h => hzc (by
    by_contra h'
    exact hND (two_points_determine_line z c N DC ⟨⟨hzN, h, h'⟩, hzD, hc⟩))
  -- a point `w` of `N` is equally distant from `d`, `c`
  have eq : ∀ w : Point, w.onLine N → |(w─d)| = |(w─c)| := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz; exact hzz
    have hwd : w ≠ d := fun e => hdN (e ▸ hw)
    have hwc : w ≠ c := fun e => hcN (e ▸ hw)
    obtain ⟨WD, hWD⟩ := line_from_points w d hwd
    obtain ⟨WC, hWC⟩ := line_from_points w c hwc
    have q₁ := right_angle_on_lines x z d w d N DC
      ⟨hzN, hxN, hw, hzD, hd, hd, hxz, hwz, hzd.symm, hzd.symm, hND, r₁⟩
    have q₂ := right_angle_on_lines x z c w c N DC
      ⟨hzN, hxN, hw, hzD, hc, hc, hxz, hwz, hzc.symm, hzc.symm, hND, r₂⟩
    have := Elements.Book1.proposition_4 z w d z w c N WD DC N WC DC (by euclid_finish)
    euclid_finish
  have haN : ¬ a.onLine N := fun h => by have := eq a h; linarith
  by_contra hs
  have hdc' : ¬ d.sameSide c N := by euclid_finish
  have hac : a.sameSide c N := by
    rcases same_side_pigeon_hole a d c N ⟨haN, hdN, hcN⟩ with h | h | h
    · exact absurd h hs
    · exact h
    · exact absurd h hdc'
  obtain ⟨AD, hAD⟩ := line_from_points a d (by euclid_finish)
  have hcr : AD.intersectsLine N := by euclid_finish
  obtain ⟨w, hwAD, hwN⟩ := intersection_lines AD N hcr
  have hw : between a w d := by euclid_finish
  have e₁ : |(a─d)| = |(a─w)| + |(w─d)| := by euclid_finish
  have e₂ := dist_le a w c
  have e₃ := eq w hwN
  linarith

/-- The squares of 12.17's face: `a`, `b` the half bases, `p`, `q` the distances of the
centre from them, `H` the height. -/
theorem trap_alg {p q a b C R H : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (h₁ : R * R = p * p + a * a) (h₂ : R * R = q * q + b * b)
    (hC : C * C = H * H + (a - b) * (a - b)) (hH : H = p + q ∨ H = q - p ∨ H = p - q)
    (h₃ : 2 * a ≤ C) (h₄ : 2 * b < C) : 2 * (R * R) < C * C := by
  rcases hH with rfl | rfl | rfl
  · by_contra hc
    have hc := not_lt.mp hc
    have e₁ : a * a ≤ p * p := by nlinarith
    have e₂ : b * b < q * q := by nlinarith
    have e₃ : a ≤ p := by nlinarith
    have e₄ : b < q := by nlinarith
    have : a * b < p * q := by nlinarith
    nlinarith
  · exfalso
    rcases le_total b a with h | h
    · have : p ≤ q := by nlinarith
      nlinarith
    · have : q ≤ p := by nlinarith
      nlinarith
  · exfalso
    rcases le_total b a with h | h
    · have : p ≤ q := by nlinarith
      nlinarith
    · have : q ≤ p := by nlinarith
      nlinarith

/-- A trapezoid `abcd` in a circle about `x`, the sides `ab`, `dc` parallel, the side `ad`
not less than `ab` and greater than `dc`, and less than the diagonal `ac`: the square on
`ad` is greater than double the square on the radius. Euclid: the circumferences on the
greater sides are each greater than a quarter of the circle. The perpendicular from `x`
falls on the middles of `ab`, `dc` [Props. 1.12, 1.29], and the rest is the squares of
the right-angled triangles [Prop. 1.47]. -/
theorem trapezoid_circle : ∀ (a b c d x : Point) (AB DC : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine d c DC ∧ ¬ AB.intersectsLine DC ∧
    ¬ d.onLine AB ∧ |(a─b)| ≤ |(a─d)| ∧ |(d─c)| < |(a─d)| ∧ |(a─d)| < |(a─c)| ∧
    |(x─a)| = |(x─b)| ∧ |(x─a)| = |(x─c)| ∧ |(x─a)| = |(x─d)| →
    2 * (|(x─a)| * |(x─a)|) < |(a─d)| * |(a─d)| := by
  rintro a b c d x AB DC ⟨⟨ha, hb, hab⟩, ⟨hd, hc, hdc⟩, par, hdA, l₁, l₂, l₃, e₁, e₂, e₃⟩
  have hC : 0 < |(a─d)| := by
    have : 0 ≤ |(d─c)| := segment_gte_zero _
    linarith
  have nR : 0 ≤ |(x─a)| := segment_gte_zero _
  by_cases hxA : x.onLine AB
  · have : between a x b := by euclid_finish
    have : |(a─b)| = |(x─a)| + |(x─b)| := by euclid_finish
    nlinarith
  by_cases hxD : x.onLine DC
  · have : between d x c := by euclid_finish
    have : |(d─c)| = |(x─d)| + |(x─c)| := by euclid_finish
    nlinarith
  obtain ⟨m, hm, rm₁, rm₂, em⟩ := foot_middle x a b AB ⟨⟨ha, hb, hab⟩, hxA, e₁⟩
  have hmA : m.onLine AB := by euclid_finish
  have hma : m ≠ a := by euclid_finish
  have hxm : x ≠ m := fun e => hxA (e ▸ hmA)
  obtain ⟨N, hxN, hmN⟩ := line_from_points x m hxm
  have hAD : AB ≠ DC := fun e => hdA (e ▸ hd)
  have hmD : ¬ m.onLine DC := fun h => par (intersection_lines_common_point m AB DC
    ⟨hmA, h, hAD⟩)
  obtain ⟨z, hzD, hzN, rz⟩ := perp_cross x m a d AB DC N
    ⟨hmA, ha, hma.symm, hxA, rm₁, hxN, hmN, hd, par, hmD, hxD⟩
  have hzd : z ≠ d := by
    intro e
    subst e
    have r := rz c hc hdc.symm
    obtain ⟨XZ, hXZ⟩ := line_from_points x z (fun e => hxD (e ▸ hzD))
    obtain ⟨XC, hXC⟩ := line_from_points x c (fun e => hxD (e ▸ hc))
    have q := Elements.Book1.proposition_47 z x c XZ XC DC ⟨by euclid_finish, r⟩
    have : 0 < |(z─c)| := by euclid_finish
    have : |(x─z)| = |(x─a)| := by rw [e₃]
    nlinarith
  obtain ⟨hz, rz₁, rz₂, ez⟩ := foot_middle_of x d c z DC
    ⟨⟨hd, hc, hdc⟩, hxD, by rw [← e₃, ← e₂], hzD, hzd, by
      have := rz d hd hzd.symm
      have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
      euclid_finish⟩
  have hside := nearer_side a d c z x N DC
    ⟨⟨hd, hc, hdc⟩, hz, ez, hzN, hxN, hxD, rz₁, rz₂, l₃⟩
  have hmz : m ≠ z := fun e => hmD (e ▸ hzD)
  have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
  -- the squares about `m` and `z`
  obtain ⟨XA, hXA⟩ := line_from_points x a (fun e => hxA (e ▸ ha))
  obtain ⟨XD, hXD⟩ := line_from_points x d (fun e => hxD (e ▸ hd))
  have q₁ := Elements.Book1.proposition_47 m x a N XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have q₂ := Elements.Book1.proposition_47 z x d N XD DC
    ⟨by euclid_finish, by euclid_finish⟩
  have ra := right_angle_on_lines x m a z a N AB (by euclid_finish)
  have rd := right_angle_on_lines x z d m d N DC (by euclid_finish)
  have hN : distinctPointsOnLine m z N := ⟨hmN, hzN, hmz⟩
  have hsq : |(a─d)| * |(a─d)| = |(m─z)| * |(m─z)| +
      (|(m─a)| - |(z─d)|) * (|(m─a)| - |(z─d)|) := by
    rcases lt_trichotomy |(z─d)| |(m─a)| with h | h | h
    · exact perp_pair m z a d N ⟨hN, hside, by euclid_finish, by euclid_finish, h⟩
    · rw [perp_equal m z a d N ⟨hN, hside, by euclid_finish, by euclid_finish, h.symm⟩, h]
      ring
    · have := perp_pair z m d a N
        ⟨⟨hzN, hmN, hmz.symm⟩, by euclid_finish, by euclid_finish, by euclid_finish, h⟩
      have s₁ : |(d─a)| = |(a─d)| := by euclid_finish
      have s₂ : |(z─m)| = |(m─z)| := by euclid_finish
      rw [s₁, s₂] at this
      rw [this]; ring
  have hH : |(m─z)| = |(x─m)| + |(x─z)| ∨ |(m─z)| = |(x─z)| - |(x─m)| ∨
      |(m─z)| = |(x─m)| - |(x─z)| := by
    rcases between_points x m z N ⟨hxm, hmz, hxz.symm, hxN, hmN, hzN⟩ with h | h | h
    · right; left; euclid_finish
    · left; euclid_finish
    · right; right; euclid_finish
  have hab2 : |(a─b)| = |(m─a)| + |(m─a)| := by euclid_finish
  have hdc2 : |(d─c)| = |(z─d)| + |(z─d)| := by euclid_finish
  have s₃ : |(x─a)| * |(x─a)| = |(x─m)| * |(x─m)| + |(m─a)| * |(m─a)| := q₁
  have s₄ : |(x─a)| * |(x─a)| = |(x─z)| * |(x─z)| + |(z─d)| * |(z─d)| := by
    rw [e₃]; exact q₂
  exact trap_alg (by euclid_finish) (by euclid_finish) (by euclid_finish)
    (by euclid_finish)
    s₃ s₄ hsq hH (by linarith) (by linarith)

/-- The squares of 12.17's top face: `u` the half base, `p` the distance of the centre
from it, `h` the height. -/
theorem tri_alg {u p h R C : ℝ} (hu : 0 < u) (hp : 0 < p) (hh : 0 < h) (hR : 0 < R)
    (h₁ : R * R = p * p + u * u) (h₂ : C * C = h * h + u * u)
    (hH : h = R + p ∨ p = R + h ∨ R = h + p) (h₃ : 2 * u < C) :
    2 * (R * R) < C * C := by
  rcases hH with rfl | rfl | rfl
  · nlinarith
  · nlinarith
  · exfalso
    nlinarith

/-- An isosceles triangle `pab` in a circle about `x`, the base `ab` less than the sides:
the square on a side is greater than double the square on the radius. -/
theorem isosceles_circle : ∀ (a b p x : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ p.onLine AB ∧ |(p─a)| = |(p─b)| ∧ |(a─b)| < |(p─a)| ∧
    |(x─a)| = |(x─b)| ∧ |(x─a)| = |(x─p)| →
    2 * (|(x─a)| * |(x─a)|) < |(p─a)| * |(p─a)| := by
  rintro a b p x AB ⟨⟨ha, hb, hab⟩, hpA, e₀, l₁, e₁, e₂⟩
  have hC : 0 < |(p─a)| := by
    have : 0 ≤ |(a─b)| := segment_gte_zero _
    linarith
  have nR : 0 ≤ |(x─a)| := segment_gte_zero _
  by_cases hxA : x.onLine AB
  · have : between a x b := by euclid_finish
    have : |(a─b)| = |(x─a)| + |(x─b)| := by euclid_finish
    nlinarith
  obtain ⟨m, hm, rm₁, rm₂, em⟩ := foot_middle x a b AB ⟨⟨ha, hb, hab⟩, hxA, e₁⟩
  obtain ⟨m', hm', rp₁, rp₂, em'⟩ := foot_middle p a b AB ⟨⟨ha, hb, hab⟩, hpA, e₀⟩
  have hmm : m = m' := by euclid_finish
  subst hmm
  have hmA : m.onLine AB := by euclid_finish
  have hma : m ≠ a := by euclid_finish
  have hxm : x ≠ m := fun e => hxA (e ▸ hmA)
  have hpm : p ≠ m := fun e => hpA (e ▸ hmA)
  obtain ⟨N, hxN, hmN⟩ := line_from_points x m hxm
  obtain ⟨PM, hpPM, hmPM⟩ := line_from_points p m hpm
  have hPN : PM = N := perp_unique m a p x AB PM N
    ⟨hmA, ha, hma, hpA, hxA, by euclid_finish, by euclid_finish, ⟨hpPM, hmPM, hpm⟩,
      ⟨hxN, hmN, hxm⟩⟩
  subst hPN
  have hxp : x ≠ p := by
    intro e
    have h0 : |(x─a)| = 0 := by rw [e₂]; exact zero_segment_onlyif x p e
    exact hxA (by euclid_finish)
  obtain ⟨XA, hXA⟩ := line_from_points x a (fun e => hxA (e ▸ ha))
  obtain ⟨PA, hPA⟩ := line_from_points p a (fun e => hpA (e ▸ ha))
  have q₁ := Elements.Book1.proposition_47 m x a PM XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have q₂ := Elements.Book1.proposition_47 m p a PM PA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have hab2 : |(a─b)| = |(m─a)| + |(m─a)| := by euclid_finish
  have hH : |(p─m)| = |(x─a)| + |(x─m)| ∨ |(x─m)| = |(x─a)| + |(p─m)| ∨
      |(x─a)| = |(p─m)| + |(x─m)| := by
    rcases between_points p x m PM ⟨hxp.symm, hxm, hpm.symm, hpPM, hxN, hmPM⟩
      with h | h | h
    · left; rw [e₂]; euclid_finish
    · right; left; rw [e₂]; euclid_finish
    · right; right; rw [e₂]; euclid_finish
  exact tri_alg (u := |(m─a)|) (p := |(x─m)|) (h := |(p─m)|) (by euclid_finish)
    (by euclid_finish) (by euclid_finish) (by euclid_finish) q₁ q₂ hH (by linarith)

/-! Latitudes -/
section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The foot of the perpendicular from `v (j + i)` makes with it the angle `i θ` at the
centre, and a right angle at the foot. -/
theorem foot_angle (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    ∃ M : Line, o'.onLine M ∧ (f j i).onLine M ∧ ¬ (v (j + i)).onLine M ∧
      ∠ (v (j + i)):o':(f j i) = i * (∟ / 2 ^ k) ∧ ∠ o':(f j i):(v (j + i)) = ∟ := by
  obtain ⟨hb, r, -⟩ := T j i h₁ h₂
  have := E.ho
  have hj := E.G.2.2.1 j
  have hji := E.G.2.2.1 (j + i)
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  have hx := E.off j i h₁ (by omega) M hoM hvM
  have hfM : (f j i).onLine M := by euclid_finish
  have hfx : f j i ≠ v (j + i) := fun e => hx (e ▸ hfM)
  obtain ⟨N, hN⟩ := line_from_points (f j i) (v (j + i)) hfx
  have r' := right_angle_on_lines (v j) (f j i) (v (j + i)) o' (v (j + i)) M N
    (by euclid_finish)
  have a := (E.angle j i h₁ (by omega)).1
  have hxo : v (j + i) ≠ o' := by euclid_finish
  have hfo : f j i ≠ o' := by euclid_finish
  obtain ⟨X, hX⟩ := line_from_points o' (v (j + i)) hxo.symm
  have e₀ := equal_angles o' (f j i) (v j) (v (j + i)) (v (j + i)) M X
    ⟨hoM, hfM, hvM, hX.1, hX.2, hX.2, hfo, hvo, hxo, hxo, by euclid_finish,
      by euclid_finish⟩
  have e₁ := angle_symm (v (j + i)) o' (f j i) ⟨hxo, hfo.symm⟩
  have e₂ := angle_symm (v (j + i)) o' (v j) ⟨hxo, hvo.symm⟩
  exact ⟨M, hoM, hfM, hx, by rw [e₁, e₀, a], r'⟩

/-- The feet on the radii from two vertices `i` on from them are equally far from the
centre, and the vertices from them [Prop. 1.26]. -/
theorem feet_congr (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j j' i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    |(o'─f j i)| = |(o'─f j' i)| ∧ |(f j i─v (j + i))| = |(f j' i─v (j' + i))| := by
  obtain ⟨M, hoM, hfM, hxM, a₁, r₁⟩ := foot_angle E T j i h₁ h₂
  obtain ⟨M', hoM', hfM', hxM', a₂, r₂⟩ := foot_angle E T j' i h₁ h₂
  have := E.ho
  have hx := E.G.2.2.1 (j + i)
  have hx' := E.G.2.2.1 (j' + i)
  have hb := (T j i h₁ h₂).1
  have hb' := (T j' i h₁ h₂).1
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 j'
  have hxo : v (j + i) ≠ o' := by euclid_finish
  have hxo' : v (j' + i) ≠ o' := by euclid_finish
  have hfo : f j i ≠ o' := by euclid_finish
  have hfo' : f j' i ≠ o' := by euclid_finish
  have hfx : f j i ≠ v (j + i) := by euclid_finish
  have hfx' : f j' i ≠ v (j' + i) := by euclid_finish
  obtain ⟨XO, hXO⟩ := line_from_points (v (j + i)) o' hxo
  obtain ⟨XF, hXF⟩ := line_from_points (v (j + i)) (f j i) hfx.symm
  obtain ⟨XO', hXO'⟩ := line_from_points (v (j' + i)) o' hxo'
  obtain ⟨XF', hXF'⟩ := line_from_points (v (j' + i)) (f j' i) hfx'.symm
  have c := Elements.Book1.proposition_26 (v (j + i)) o' (f j i) (v (j' + i)) o' (f j' i)
    XO M XF XO' M' XF' ⟨by euclid_finish, by euclid_finish, by rw [a₁, a₂],
      by rw [r₁, r₂], Or.inr (by euclid_finish)⟩
  exact ⟨c.2.1, by
    have := c.2.2.1
    have e₁ : |(f j i─v (j + i))| = |(v (j + i)─f j i)| := by euclid_finish
    have e₂ : |(f j' i─v (j' + i))| = |(v (j' + i)─f j' i)| := by euclid_finish
    rw [e₁, e₂, this]⟩

end

section
variable {X Y Z W K : Type} [Magnitude K] [Kind K] [Figure X K] [Figure Y K] [Figure Z K]
  [Figure W K]

/-- If the third is less than the fourth, the first is less than the second [Def. 5.5].
-/
theorem Proportional.lt_of_lt {p : X} {q : Y} {r : Z} {s : W} (h : p ∶ q ∷ r ∶ s)
    (hrs : size r < size s) : size p < size q := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  have := (H.lt 1 1).mpr (by
    rw [Magnitude.one_mult, Magnitude.one_mult]; exact mag_lt.mpr hrs)
  rw [Magnitude.one_mult, Magnitude.one_mult] at this
  exact mag_lt.mp this

end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The feet on two radii `i` back from the vertices: the straight line joining them is
less than the side [Props. 6.4, 5.14]. -/
theorem feet_chord (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    f j i ≠ f (j + 1) i ∧ |(f j i─f (j + 1) i)| < |(v j─v (j + 1))| := by
  have := E.ho
  obtain ⟨e₁, -⟩ := feet_congr E T j (j + 1) i h₁ h₂
  have hb := (T j i h₁ h₂).1
  have hb' := (T (j + 1) i h₁ h₂).1
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 (j + 1)
  have hvo : v j ≠ o' := by euclid_finish
  have hvo' : v (j + 1) ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v (j + 1)) hvo'.symm
  have x₁ := E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M hoM hvM
  have hfM : (f j i).onLine M := by euclid_finish
  have hfM' : (f (j + 1) i).onLine M' := by euclid_finish
  have hfo : f j i ≠ o' := by euclid_finish
  have hfo' : f (j + 1) i ≠ o' := by euclid_finish
  have hMM : M ≠ M' := fun e => x₁ (e ▸ hvM')
  have hne : f j i ≠ f (j + 1) i := by
    intro e
    rw [← e] at hfM'
    exact hfo (by
      by_contra h
      exact hMM (two_points_determine_line o' (f j i) M M' ⟨⟨hoM, hfM, (Ne.symm h)⟩,
        hoM', hfM'⟩))
  refine ⟨hne, ?_⟩
  obtain ⟨FF, hFF⟩ := line_from_points (f j i) (f (j + 1) i) hne
  obtain ⟨VV, hVV⟩ := line_from_points (v j) (v (j + 1)) (E.G.2.2.2.1 j).2.2
  have ea := equal_angles o' (f j i) (v j) (f (j + 1) i) (v (j + 1)) M M'
    ⟨hoM, hfM, hvM, hoM', hfM', hvM', hfo, hvo, hfo', hvo', by euclid_finish,
      by euclid_finish⟩
  have r := chord_ratio o' (f j i) (f (j + 1) i) o' (v j) (v (j + 1)) FF VV
    ⟨⟨hFF.1, hFF.2, hne⟩, by euclid_finish, ⟨hVV.1, hVV.2, (E.G.2.2.2.1 j).2.2⟩,
      by euclid_finish, e₁, by euclid_finish, ea⟩
  exact Proportional.lt_of_lt r (by show |(o'─f j i)| < |(o'─v j)|; euclid_finish)

end

/-! Parallels of the faces -/
/-- `s`, `s'` above `f`, `f'` of `π` on one side at equal heights: `ss'` is parallel to
`ff'` [Props. 11.6, 1.33]. -/
theorem above_parallel {π : Space.Plane} {f f' s s' : Space.Point}
    (Rs : RightToPlane s f π) (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π)
    (hff : f ≠ f')
    (he : Space.dist s' f' = Space.dist s f) (SS FF : Space.Line) (sS : s.onLine SS)
    (s'S : s'.onLine SS) (fF : f.onLine FF) (f'F : f'.onLine FF) :
    ∃ ρ : Space.Plane, SS.inPlane ρ ∧ FF.inPlane ρ ∧
      ∀ p : Space.Point, p.onLine SS → ¬ p.onLine FF := by
  have hsf : s ≠ f := fun e => Rs.2.1 (e ▸ Rs.1)
  have hsf' : s' ≠ f' := fun e => Rs'.2.1 (e ▸ Rs'.1)
  obtain ⟨S, sS₁, fS⟩ := Space.line_from_points s f hsf
  obtain ⟨S', sS', fS'⟩ := Space.line_from_points s' f' hsf'
  obtain ⟨ρ, hSρ, hS'ρ, -⟩ := Elements.Book11.proposition_6 s f s' f' S S' π
    ⟨Rs, Rs', hff, sS₁, fS, sS', fS'⟩
  have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane ρ) => Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  have sρ := on s S sS₁ hSρ
  have fρ := on f S fS hSρ
  have s'ρ := on s' S' sS' hS'ρ
  have f'ρ := on f' S' fS' hS'ρ
  have hss' : s ≠ s' := by
    intro e
    rw [← e] at Rs'
    have d₁ := above_dist Rs Rs'.1 hff.symm
    have d₂ := above_dist Rs' Rs.1 hff
    have : Space.dist f' f = Space.dist f f' := Space.dist_symm _ _
    have : Space.dist f f' = 0 := by nlinarith [Space.dist_nonneg f f']
    exact hff (Space.dist_zero f f' this)
  have hFρ := Space.line_in_plane f f' FF ρ ⟨hff, fF, f'F, fρ, f'ρ⟩
  have hSSρ := Space.line_in_plane s s' SS ρ ⟨hss', sS, s'S, sρ, s'ρ⟩
  have hFπ := Space.line_in_plane f f' FF π ⟨hff, fF, f'F, Rs.1, Rs'.1⟩
  obtain ⟨s₂, os⟩ := Space.pull_point s ρ sρ
  obtain ⟨f₂, of⟩ := Space.pull_point f ρ fρ
  obtain ⟨s₂', os'⟩ := Space.pull_point s' ρ s'ρ
  obtain ⟨f₂', of'⟩ := Space.pull_point f' ρ f'ρ
  obtain ⟨F₂, oF⟩ := Space.pull_line FF ρ hFρ
  obtain ⟨S₂, oS⟩ := Space.pull_line SS ρ hSSρ
  have a₁ : ∠ s₂:f₂:f₂' = ∟ := by
    rw [← Space.over_angle ρ s₂ f₂ f₂' s f f' ⟨os, of, of'⟩]
    exact Rs.2.2 f' Rs'.1 hff.symm
  have a₂ : ∠ s₂':f₂':f₂ = ∟ := by
    rw [← Space.over_angle ρ s₂' f₂' f₂ s' f' f ⟨os', of', of⟩]
    exact Rs'.2.2 f Rs.1 hff
  have sd := pull_same_side s s' FF s₂ s₂' F₂ ρ π ⟨os, os', oF, hFπ, hss⟩
  have hf₂ : f₂ ≠ f₂' := fun e => hff (Space.over_unique ρ f₂ f f' ⟨of, e ▸ of'⟩)
  have hs₂ : s₂ ≠ s₂' := fun e => hss' (Space.over_unique ρ s₂ s s' ⟨os, e ▸ os'⟩)
  have f₂F := Space.over_on_line' ρ f₂ F₂ f FF ⟨of, oF, fF⟩
  have f₂'F := Space.over_on_line' ρ f₂' F₂ f' FF ⟨of', oF, f'F⟩
  have s₂S := Space.over_on_line' ρ s₂ S₂ s SS ⟨os, oS, sS⟩
  have s₂'S := Space.over_on_line' ρ s₂' S₂ s' SS ⟨os', oS, s'S⟩
  have e₂ : |(f₂─s₂)| = |(f₂'─s₂')| := by
    rw [← Space.over_dist ρ f₂ s₂ f s ⟨of, os⟩,
      ← Space.over_dist ρ f₂' s₂' f' s' ⟨of', os'⟩,
      Space.dist_symm f s, Space.dist_symm f' s', he]
  obtain ⟨PF, hPF⟩ := line_from_points s₂ f₂ (fun e => Rs.2.1 (by
    rw [Space.over_unique ρ s₂ s f ⟨os, e ▸ of⟩]; exact Rs.1))
  obtain ⟨PF', hPF'⟩ := line_from_points s₂' f₂' (fun e => Rs'.2.1 (by
    rw [Space.over_unique ρ s₂' s' f' ⟨os', e ▸ of'⟩]; exact Rs'.1))
  obtain ⟨par, -⟩ := perp_parallel f₂ f₂' s₂ s₂' F₂ PF PF' (by euclid_finish)
  obtain ⟨-, h, -⟩ := Elements.Book1.proposition_33 s₂ f₂ s₂' f₂' PF PF' S₂ F₂
    (by euclid_finish)
  have hSF : SS ≠ FF := fun e => Rs.2.1 (Space.on_plane_of_in_plane s FF π ⟨e ▸ sS, hFπ⟩)
  exact ⟨ρ, hSSρ, hFρ, push_parallel SS FF S₂ F₂ ρ ⟨oS, oF, hSF, h⟩⟩

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The straight line joining the feet `i` back from two vertices is parallel to the side
joining them [Prop. 6.2]. -/
theorem feet_parallel (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) (FF VV : Line)
    (hF : (f j i).onLine FF ∧ (f (j + 1) i).onLine FF)
    (hV : (v j).onLine VV ∧ (v (j + 1)).onLine VV) : ¬ FF.intersectsLine VV := by
  have := E.ho
  obtain ⟨e₁, -⟩ := feet_congr E T j (j + 1) i h₁ h₂
  have hb := (T j i h₁ h₂).1
  have hb' := (T (j + 1) i h₁ h₂).1
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 (j + 1)
  have hvo : v j ≠ o' := by euclid_finish
  have hvo' : v (j + 1) ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v (j + 1)) hvo'.symm
  have x₁ := E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M hoM hvM
  have hvv := (E.G.2.2.2.1 j).2.2
  have T₀ : formTriangle o' (v j) (v (j + 1)) M VV M' := by euclid_finish
  have hfo : f j i ≠ o' := by euclid_finish
  have hfo' : f (j + 1) i ≠ o' := by euclid_finish
  have hfv : f j i ≠ v j := by euclid_finish
  have hfv' : f (j + 1) i ≠ v (j + 1) := by euclid_finish
  have e₂ : |(v j─f j i)| = |(v (j + 1)─f (j + 1) i)| := by
    have : |(o'─v j)| = |(o'─f j i)| + |(f j i─v j)| := by euclid_finish
    have : |(o'─v (j + 1))| = |(o'─f (j + 1) i)| + |(f (j + 1) i─v (j + 1))| := by
      euclid_finish
    have : |(o'─v j)| = |(o'─v (j + 1))| := by euclid_finish
    have : |(v j─f j i)| = |(f j i─v j)| := by euclid_finish
    have : |(v (j + 1)─f (j + 1) i)| = |(f (j + 1) i─v (j + 1))| := by euclid_finish
    linarith
  have r : (v j─f j i) ∶ (f j i─o') ∷ (v (j + 1)─f (j + 1) i) ∶ (f (j + 1) i─o') :=
    Proportional.of_size (Proportional.refl (size_segment_pos.mpr hfv.symm)
      (size_segment_pos.mpr hfo)) rfl rfl e₂
      (by show |(f j i─o')| = |(f (j + 1) i─o')|
          have : |(f j i─o')| = |(o'─f j i)| := by euclid_finish
          have : |(f (j + 1) i─o')| = |(o'─f (j + 1) i)| := by euclid_finish
          linarith)
  exact Elements.Book6.proposition_2' o' (v j) (v (j + 1)) (f j i) (f (j + 1) i) M VV M'
    FF
    ⟨T₀, hb, hb', hF.1, hF.2, r⟩

end

/-! The planes of the faces -/
/-- Points of `σ` all at the distance `r` from `o`: their distances from the foot `x` of
the perpendicular from `o` (or `o` itself, in `σ`) are equal, and the square on `r` is
those on it and on the perpendicular [Props. 11.11, 1.47]. -/
theorem sphere_section {σ : Space.Plane} {o : Space.Point} :
    ∃ x : Space.Point, x.onPlane σ ∧
      (∀ p : Space.Point, p.onPlane σ →
        Space.dist o p * Space.dist o p =
          Space.dist o x * Space.dist o x + Space.dist x p * Space.dist x p) := by
  by_cases ho : o.onPlane σ
  · refine ⟨o, ho, fun p _ => ?_⟩
    rw [Space.dist_self]; ring
  · obtain ⟨x, R⟩ := Elements.Book11.proposition_11 o σ ho
    refine ⟨x, R.1, fun p hp => ?_⟩
    by_cases hpx : p = x
    · subst hpx; rw [Space.dist_self]; ring
    have := above_dist R hp hpx
    rw [Space.dist_symm o p, this, Space.dist_symm x o, Space.dist_symm p x]
    ring

/-- A face `abcd` of 12.17's polyhedron in its plane `σ`, the vertices on the sphere about
`o` with the radius `r`: `ab`, `dc` parallel, the side `ad` not less than `ab`, greater
than `dc`, less than the diagonal `ac`. The square on the distance of any point of `σ`
from `o` is greater than the square on the radius less half the square on `ad`
(`trapezoid_circle`). -/
theorem face_clear {σ : Space.Plane} {o a b c d : Space.Point} {r : ℝ}
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (hc : Space.dist o c = r)
    (hd : Space.dist o d = r) (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ)
    (dσ : d.onPlane σ) (AB DC : Space.Line) (aAB : a.onLine AB) (bAB : b.onLine AB)
    (dDC : d.onLine DC) (cDC : c.onLine DC) (hABσ : AB.inPlane σ) (hDCσ : DC.inPlane σ)
    (hab : a ≠ b) (hdc : d ≠ c) (par : ∀ p : Space.Point, p.onLine AB → ¬ p.onLine DC)
    (hdAB : ¬ d.onLine AB) (l₁ : Space.dist a b ≤ Space.dist a d)
    (l₂ : Space.dist d c < Space.dist a d) (l₃ : Space.dist a d < Space.dist a c) :
    ∀ p : Space.Point, p.onPlane σ →
      r * r - Space.dist a d * Space.dist a d / 2 < Space.dist o p * Space.dist o p := by
  obtain ⟨x, xσ, H⟩ := sphere_section (σ := σ) (o := o)
  have Ha := H a aσ
  have Hb := H b bσ
  have Hc := H c cσ
  have Hd := H d dσ
  rw [ha] at Ha
  rw [hb] at Hb
  rw [hc] at Hc
  rw [hd] at Hd
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨c', oc⟩ := Space.pull_point c σ cσ
  obtain ⟨d', od⟩ := Space.pull_point d σ dσ
  obtain ⟨x', ox⟩ := Space.pull_point x σ xσ
  obtain ⟨AB', oAB⟩ := Space.pull_line AB σ hABσ
  obtain ⟨DC', oDC⟩ := Space.pull_line DC σ hDCσ
  have dist := fun (p q : Space.Point) (p' q' : Point) (op : σ.over p' p)
      (oq : σ.over q' q) =>
    Space.over_dist σ p' q' p q ⟨op, oq⟩
  have n := fun (p q : Space.Point) => Space.dist_nonneg p q
  have exa : Space.dist x a = Space.dist x b := sq_inj (n _ _) (n _ _) (by linarith)
  have exc : Space.dist x a = Space.dist x c := sq_inj (n _ _) (n _ _) (by linarith)
  have exd : Space.dist x a = Space.dist x d := sq_inj (n _ _) (n _ _) (by linarith)
  have T := trapezoid_circle a' b' c' d' x' AB' DC' ⟨⟨Space.over_on_line' σ a' AB' a AB
      ⟨oa, oAB, aAB⟩, Space.over_on_line' σ b' AB' b AB ⟨ob, oAB, bAB⟩,
      fun e => hab (Space.over_unique σ a' a b ⟨oa, e ▸ ob⟩)⟩,
    ⟨Space.over_on_line' σ d' DC' d DC ⟨od, oDC, dDC⟩,
      Space.over_on_line' σ c' DC' c DC ⟨oc, oDC, cDC⟩,
      fun e => hdc (Space.over_unique σ d' d c ⟨od, e ▸ oc⟩)⟩,
    pull_parallel AB DC AB' DC' σ ⟨oAB, oDC, par⟩,
    fun h => hdAB (Space.over_on_line σ d' AB' d AB ⟨od, oAB, h⟩),
    by rw [← dist a b a' b' oa ob, ← dist a d a' d' oa od]; exact l₁,
    by rw [← dist d c d' c' od oc, ← dist a d a' d' oa od]; exact l₂,
    by rw [← dist a d a' d' oa od, ← dist a c a' c' oa oc]; exact l₃,
    by rw [← dist x a x' a' ox oa, ← dist x b x' b' ox ob]; exact exa,
    by rw [← dist x a x' a' ox oa, ← dist x c x' c' ox oc]; exact exc,
    by rw [← dist x a x' a' ox oa, ← dist x d x' d' ox od]; exact exd⟩
  rw [← dist x a x' a' ox oa, ← dist a d a' d' oa od] at T
  intro p hp
  have Hp := H p hp
  nlinarith [n x p]

/-- The same for a triangle `pab`, the base `ab` less than the equal sides
(`isosceles_circle`). -/
theorem face_clear_tri {σ : Space.Plane} {o a b t : Space.Point} {r : ℝ}
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (ht : Space.dist o t = r)
    (aσ : a.onPlane σ) (bσ : b.onPlane σ) (tσ : t.onPlane σ) (AB : Space.Line)
    (aAB : a.onLine AB) (bAB : b.onLine AB) (hABσ : AB.inPlane σ) (hab : a ≠ b)
    (htAB : ¬ t.onLine AB) (e : Space.dist t a = Space.dist t b)
    (l : Space.dist a b < Space.dist t a) :
    ∀ p : Space.Point, p.onPlane σ →
      r * r - Space.dist t a * Space.dist t a / 2 < Space.dist o p * Space.dist o p := by
  obtain ⟨x, xσ, H⟩ := sphere_section (σ := σ) (o := o)
  have Ha := H a aσ
  have Hb := H b bσ
  have Ht := H t tσ
  rw [ha] at Ha
  rw [hb] at Hb
  rw [ht] at Ht
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨t', ot⟩ := Space.pull_point t σ tσ
  obtain ⟨x', ox⟩ := Space.pull_point x σ xσ
  obtain ⟨AB', oAB⟩ := Space.pull_line AB σ hABσ
  have dist := fun (p q : Space.Point) (p' q' : Point) (op : σ.over p' p)
      (oq : σ.over q' q) =>
    Space.over_dist σ p' q' p q ⟨op, oq⟩
  have n := fun (p q : Space.Point) => Space.dist_nonneg p q
  have exb : Space.dist x a = Space.dist x b := sq_inj (n _ _) (n _ _) (by linarith)
  have ext : Space.dist x a = Space.dist x t := sq_inj (n _ _) (n _ _) (by linarith)
  have T := isosceles_circle a' b' t' x' AB' ⟨⟨Space.over_on_line' σ a' AB' a AB
      ⟨oa, oAB, aAB⟩, Space.over_on_line' σ b' AB' b AB ⟨ob, oAB, bAB⟩,
      fun e => hab (Space.over_unique σ a' a b ⟨oa, e ▸ ob⟩)⟩,
    fun h => htAB (Space.over_on_line σ t' AB' t AB ⟨ot, oAB, h⟩),
    by rw [← dist t a t' a' ot oa, ← dist t b t' b' ot ob]; exact e,
    by rw [← dist a b a' b' oa ob, ← dist t a t' a' ot oa]; exact l,
    by rw [← dist x a x' a' ox oa, ← dist x b x' b' ox ob]; exact exb,
    by rw [← dist x a x' a' ox oa, ← dist x t x' t' ox ot]; exact ext⟩
  rw [← dist x a x' a' ox oa, ← dist t a t' a' ot oa] at T
  intro p hp
  have Hp := H p hp
  nlinarith [n x p]

/-! Latitudes and meridians in space -/
section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

theorem merid_mid (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    merid (2 ^ k) K P S j i = S j i := by
  unfold merid
  simp only [show i ≠ 0 by omega, show i ≠ 2 ^ k by omega, ↓reduceIte]

/-- Points of two meridians at the same latitude: the straight line joining them is the
one joining their feet, and parallel to it [Props. 11.6, 1.33]. -/
theorem lat_chord (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    S j i ≠ S (j + 1) i ∧ F j i ≠ F (j + 1) i ∧
    Space.dist (S j i) (S (j + 1) i) = |(f j i─f (j + 1) i)| ∧
    ∀ (SS FF : Space.Line), (S j i).onLine SS → (S (j + 1) i).onLine SS →
      (F j i).onLine FF → (F (j + 1) i).onLine FF →
      ∃ ρ : Space.Plane, SS.inPlane ρ ∧ FF.inPlane ρ ∧
        ∀ p : Space.Point, p.onLine SS → ¬ p.onLine FF := by
  obtain ⟨-, -, oA, RA, sA, dA⟩ := T j i h₁ h₂
  obtain ⟨-, -, oB, RB, sB, dB⟩ := T (j + 1) i h₁ h₂
  obtain ⟨hff, -⟩ := feet_chord E T j i h₁ h₂
  obtain ⟨-, e⟩ := feet_congr E T j (j + 1) i h₁ h₂
  have hFF : F j i ≠ F (j + 1) i := fun h => hff (Space.over_inj π _ _ _ ⟨oA, h ▸ oB⟩)
  have hss := Space.same_side_trans _ P _ π ⟨sA, Space.same_side_symm _ P π sB⟩
  have he : Space.dist (S (j + 1) i) (F (j + 1) i) = Space.dist (S j i) (F j i) := by
    rw [dA, dB, e]
  have d := above_equal RA RB hss hFF he
  rw [Space.over_dist π _ _ _ _ ⟨oA, oB⟩] at d
  have hpos : 0 < Space.dist (F j i) (F (j + 1) i) := dist_pos hFF
  refine ⟨fun h => ?_, hFF, d, fun SS FF h₁ h₂ h₃ h₄ =>
    above_parallel RA RB hss hFF he SS FF h₁ h₂ h₃ h₄⟩
  have := above_equal RA RB hss hFF he
  rw [h, Space.dist_self] at this
  linarith

/-- The plane of the meridian through `v j`, at right angles to `π` on the radius: it has
the points of the meridian, and not those of the next between the equator and the pole
[Props. 11.6, 11.3]. -/
theorem merid_plane (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|) (j : ℕ) :
    ∃ (σ : Space.Plane) (M : Space.Line), M.inPlane σ ∧ M.inPlane π ∧ π ≠ σ ∧
      o.onLine M ∧ (K j).onLine M ∧
      (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine M)) ∧
      (∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S j i).onPlane σ) ∧
      (∀ i, 1 ≤ i → i < 2 ^ k → ¬ (merid (2 ^ k) K P S (j + 1) i).onPlane σ) ∧
      ¬ (K (j + 1)).onPlane σ := by
  have := E.ho
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨M, oM⟩ := Space.push_line M' π
  obtain ⟨σ, hMσ, hne, V⟩ := upright_plane oM
  have hMπ := Space.over_line_in_plane π M' M oM
  have oMo := Space.over_on_line π o' M' o M ⟨E.oo, oM, hoM'⟩
  have KM := Space.over_on_line π (v j) M' (K j) M ⟨E.oK j, oM, hvM'⟩
  refine ⟨σ, M, hMσ, hMπ, hne, oMo, KM, V, fun i hi => ?_, fun i h₁ h₂ => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp only [merid, ↓reduceIte]
      exact Space.on_plane_of_in_plane _ M σ ⟨KM, hMσ⟩
    obtain ⟨-, -, oA, R, -, -⟩ := col E T RP hP j i hi₀ hi
    obtain ⟨aM, -, -⟩ := foot_on E T RP hP j i hi₀ hi M' hoM' hvM'
    exact (V _ _ R).mpr (Space.over_on_line π _ M' _ M ⟨oA, oM, aM⟩)
  · rw [merid_mid (j + 1) i h₁ h₂]
    obtain ⟨hb, -, oA, R, -, -⟩ := T (j + 1) i h₁ h₂
    intro hσ
    have FM := (V _ _ R).mp hσ
    have fM := Space.over_on_line' π _ M' _ M ⟨oA, oM, FM⟩
    have hj' := E.G.2.2.1 (j + 1)
    have hvo' : v (j + 1) ≠ o' := by euclid_finish
    obtain ⟨N, hoN, hvN⟩ := line_from_points o' (v (j + 1)) hvo'.symm
    have x₁ := E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M' hoM'
      hvM'
    have hfN : (f (j + 1) i).onLine N := by euclid_finish
    have hfo : f (j + 1) i ≠ o' := by euclid_finish
    exact x₁ (by
      have : M' = N := two_points_determine_line o' (f (j + 1) i) M' N
        ⟨⟨hoM', fM, hfo.symm⟩, hoN, hfN⟩
      rw [this]; exact hvN)
  · have := on_section oM hMσ hne (Space.over_on_plane π _ _ (E.oK (j + 1))) h
    exact E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M' hoM' hvM'
      (Space.over_on_line' π _ M' _ M ⟨E.oK (j + 1), oM, this⟩)

end

/-- Straight lines parallel to the same are parallel to one another [Prop. 11.9; in one
plane, Prop. 1.30]. -/
theorem par_trans {X Y Z : Space.Line} {ρ₁ ρ₂ : Space.Plane} (hX : X.inPlane ρ₁)
    (hZ₁ : Z.inPlane ρ₁) (hXZ : ∀ p : Space.Point, p.onLine X → ¬ p.onLine Z)
    (hY : Y.inPlane ρ₂) (hZ₂ : Z.inPlane ρ₂)
    (hYZ : ∀ p : Space.Point, p.onLine Y → ¬ p.onLine Z)
    (hXY : X ≠ Y) :
    ∃ σ : Space.Plane, X.inPlane σ ∧ Y.inPlane σ ∧
      ∀ p : Space.Point, p.onLine X → ¬ p.onLine Y := by
  by_cases h : Y.inPlane ρ₁
  · refine ⟨ρ₁, hX, h, fun p pX pY => ?_⟩
    obtain ⟨X', oX⟩ := Space.pull_line X ρ₁ hX
    obtain ⟨Y', oY⟩ := Space.pull_line Y ρ₁ h
    obtain ⟨Z', oZ⟩ := Space.pull_line Z ρ₁ hZ₁
    have pρ := Space.on_plane_of_in_plane p X ρ₁ ⟨pX, hX⟩
    obtain ⟨p', op⟩ := Space.pull_point p ρ₁ pρ
    have e := parallel_line_unique p' Z' X' Y' ⟨fun h' => hXZ p pX
      (Space.over_on_line ρ₁ p' Z' p Z ⟨op, oZ, h'⟩),
      Space.over_on_line' ρ₁ p' X' p X ⟨op, oX, pX⟩,
      Space.over_on_line' ρ₁ p' Y' p Y ⟨op, oY, pY⟩,
      fun h' => (pull_parallel X Z X' Z' ρ₁ ⟨oX, oZ, hXZ⟩) (intersection_symm _ _ h'),
      fun h' => (pull_parallel Y Z Y' Z' ρ₁ ⟨oY, oZ, hYZ⟩) (intersection_symm _ _ h')⟩
    subst e
    exact hXY (Space.over_line_unique ρ₁ X' X Y ⟨oX, oY⟩)
  · exact Elements.Book11.proposition_9 X Y Z ρ₁ ρ₂ ⟨hX, hZ₁, hY, hZ₂, h, hXZ, hYZ⟩

/-- `s`, `s'` above `f`, `f'` on one side of `π`: the square on `ss'` is those on `ff'`
and the difference of the heights. -/
theorem above_sq {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f') :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f - Space.dist s' f') * (Space.dist s f - Space.dist s' f') := by
  rcases lt_trichotomy (Space.dist s' f') (Space.dist s f) with h | h | h
  · exact above_pair Rs Rs' hss hff h
  · rw [above_equal Rs Rs' hss hff h, h]; ring
  · have := above_pair Rs' Rs (Space.same_side_symm _ _ π hss) hff.symm h
    rw [Space.dist_symm s' s, Space.dist_symm f' f] at this
    rw [this]; ring

/-- Of points `y`, `d` on one ray from `o`, and `c` off it as far from `o` as `d`, `y` is
further from `c` than from `d` [Prop. 1.20]. -/
theorem off_ray_farther : ∀ (o y d c : Point) (M : Line),
    o.onLine M ∧ y.onLine M ∧ d.onLine M ∧ y ≠ o ∧ d ≠ o ∧ ¬ between y o d ∧
    ¬ c.onLine M ∧ |(o─c)| = |(o─d)| → |(y─d)| < |(y─c)| := by
  rintro o y d c M ⟨hoM, hyM, hdM, hyo, hdo, hb, hc, e⟩
  obtain ⟨OY, hOY⟩ := line_from_points o y hyo.symm
  have hMY : M = OY :=
    two_points_determine_line o y M OY ⟨⟨hoM, hyM, hyo.symm⟩, hOY.1, hOY.2⟩
  subst hMY
  obtain ⟨OC, hOC⟩ := line_from_points o c (fun h => hc (h ▸ hoM))
  obtain ⟨YC, hYC⟩ := line_from_points y c (fun h => hc (h ▸ hyM))
  have t₁ := Elements.Book1.proposition_20 o y c M YC OC (by euclid_finish)
  have t₂ := Elements.Book1.proposition_20 y c o YC OC M (by euclid_finish)
  have t₃ := Elements.Book1.proposition_20 c o y OC M YC (by euclid_finish)
  by_cases hyd : y = d
  · subst hyd
    have : |(y─y)| = 0 := zero_segment_onlyif y y rfl
    have : 0 < |(y─c)| := by euclid_finish
    linarith
  have : |(o─y)| = |(o─d)| + |(d─y)| ∨ |(o─d)| = |(o─y)| + |(y─d)| := by
    rcases between_points o y d M ⟨hyo.symm, hyd, hdo, hoM, hyM, hdM⟩ with h | h | h
    · right; euclid_finish
    · exact absurd h hb
    · left; euclid_finish
  have s₁ : |(y─d)| = |(d─y)| := by euclid_finish
  have s₂ : |(o─y)| = |(y─o)| := by euclid_finish
  have s₃ : |(o─c)| = |(c─o)| := by euclid_finish
  have s₄ : |(y─c)| = |(c─y)| := by euclid_finish
  rcases this with h | h <;> linarith

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The sides of the polygon are equal. -/
theorem Equator.side_eq (E : Equator π o o' α k v L K) (a : ℕ) :
    |(v a─v (a + 1))| = |(v 0─v 1)| := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have := E.G.chord E.ho a
    have s₁ : |(v (a + 1)─v a)| = |(v a─v (a + 1))| := by euclid_finish
    rw [← ih, ← s₁, this]

/-- The feet on one radius are distinct. -/
theorem feet_ne (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i i' : ℕ) (h₁ : 1 ≤ i) (h₂ : i < i') (h₃ : i' < 2 ^ k) : f j i ≠ f j i' := by
  have := E.ho
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨hb, r, -⟩ := T j i h₁ (by omega)
  obtain ⟨hb', r', -⟩ := T j i' (by omega) h₃
  have hx := vert_off E j i h₁ (by omega) M hoM hvM
  have hx' := vert_off E j i' (by omega) h₃.le M hoM hvM
  have hxs := E.side j i i' h₁ h₂ (by omega) M hoM hvM
  have hi := E.G.2.2.1 (j + i)
  have hi' := E.G.2.2.1 (j + i')
  have hfM : (f j i).onLine M := by euclid_finish
  have hfv : f j i ≠ v j := by euclid_finish
  have ain := circle_points_between o' (v j) (f j i) α
    ⟨by euclid_finish, by euclid_finish, hb⟩
  intro e
  have hxx : v (j + i) ≠ v (j + i') := by
    have := (E.angle (j + i) (i' - i) (by omega) (by omega)).2
    rwa [show j + i + (i' - i) = j + i' by omega] at this
  have hax : f j i ≠ v (j + i) := fun e => hx (e ▸ hfM)
  have hax' : f j i ≠ v (j + i') := fun e => hx' (e ▸ hfM)
  obtain ⟨AX, hAX⟩ := line_from_points (f j i) (v (j + i)) hax
  obtain ⟨AX', hAX'⟩ := line_from_points (f j i) (v (j + i')) hax'
  have e' : AX = AX' := perp_unique (f j i) (v j) (v (j + i)) (v (j + i')) M AX AX'
    ⟨hfM, hvM, hfv, hx, hx', by euclid_finish, by rw [e]; euclid_finish,
      ⟨hAX.2, hAX.1, hax.symm⟩, ⟨hAX'.2, hAX'.1, hax'.symm⟩⟩
  rw [← e'] at hAX'
  have := circle_line_intersections (f j i) (v (j + i)) (v (j + i')) AX α
    ⟨hAX.1, hAX.2, hAX'.2, ain, hi, hi', hxx⟩
  euclid_finish

/-- The chord of the latitude `l` between the meridians through `v j`, `v (j + 1)` is
parallel to the side `K j`, `K (j + 1)` [Props. 6.2, 11.6, 1.33, 11.9]. -/
theorem lat_par (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j l : ℕ) (h₁ : 1 ≤ l) (h₂ : l < 2 ^ k) (VV : Line)
    (hV : (v j).onLine VV ∧ (v (j + 1)).onLine VV) (KK : Space.Line)
    (oKK : π.overLine VV KK) (X : Space.Line)
    (hX : (S j l).onLine X ∧ (S (j + 1) l).onLine X) :
    ∃ ρ : Space.Plane, X.inPlane ρ ∧ KK.inPlane ρ ∧
      ∀ p : Space.Point, p.onLine X → ¬ p.onLine KK := by
  have := E.ho
  obtain ⟨hff, -⟩ := feet_chord E T j l h₁ h₂
  obtain ⟨hb, -, oA, RA, -, -⟩ := T j l h₁ h₂
  obtain ⟨-, -, oB, -, -, -⟩ := T (j + 1) l h₁ h₂
  obtain ⟨FF', hFF'⟩ := line_from_points (f j l) (f (j + 1) l) hff
  obtain ⟨FF, oFF⟩ := Space.push_line FF' π
  have FA := Space.over_on_line π _ FF' _ FF ⟨oA, oFF, hFF'.1⟩
  have FB := Space.over_on_line π _ FF' _ FF ⟨oB, oFF, hFF'.2⟩
  obtain ⟨ρ, hXρ, hFρ, d₁⟩ := (lat_chord E T j l h₁ h₂).2.2.2 X FF hX.1 hX.2 FA FB
  have par' := feet_parallel E T j l h₁ h₂ FF' VV hFF' hV
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  have hfM : (f j l).onLine M := by euclid_finish
  have hfv : f j l ≠ v j := by euclid_finish
  have x₁ := E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M hoM hvM
  have hMV : M ≠ VV := fun e => x₁ (e ▸ hV.2)
  have hfV : ¬ (f j l).onLine VV := fun h => hfv (by
    by_contra h'
    exact hMV (two_points_determine_line (f j l) (v j) M VV ⟨⟨hfM, hvM, h'⟩, h, hV.1⟩))
  have hFK : FF ≠ KK := fun e => hfV (by
    have := Space.over_line_inj π FF' VV FF ⟨oFF, e ▸ oKK⟩
    rw [← this]; exact hFF'.1)
  have d₂ := push_parallel FF KK FF' VV π ⟨oFF, oKK, hFK, par'⟩
  have hXK : X ≠ KK := fun e => RA.2.1 (Space.on_plane_of_in_plane _ KK π
    ⟨e ▸ hX.1, Space.over_line_in_plane π VV KK oKK⟩)
  exact par_trans hXρ hFρ d₁ (Space.over_line_in_plane π VV KK oKK)
    (Space.over_line_in_plane π FF' FF oFF) (fun p hp hp' => d₂ p hp' hp) hXK

end

/-! The faces -/
section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
/-- The quarter has at least two sides. -/
theorem two_le (E : Equator π o o' α k v L K) : 2 ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; have := E.hθ; simp at this
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

omit RP hP in
/-- The diagonal of a face is greater than its side on the meridian. -/
theorem diag_gt (j i : ℕ) (hi : i + 1 < 2 ^ k) :
    Space.dist (merid (2 ^ k) K P S j i) (merid (2 ^ k) K P S j (i + 1)) <
      Space.dist (merid (2 ^ k) K P S j i) (merid (2 ^ k) K P S (j + 1) (i + 1)) := by
  have := E.ho
  rw [merid_mid j (i + 1) (by omega) hi, merid_mid (j + 1) (i + 1) (by omega) hi]
  obtain ⟨hbD, -, oD, RD, sD, dD⟩ := T j (i + 1) (by omega) hi
  obtain ⟨hbC, -, oC, RC, sC, dC⟩ := T (j + 1) (i + 1) (by omega) hi
  obtain ⟨e₁, e₂⟩ := feet_congr E T j (j + 1) (i + 1) (by omega) hi
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 (j + 1)
  have hvo : v j ≠ o' := by euclid_finish
  have hvo' : v (j + 1) ≠ o' := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v (j + 1)) hvo'.symm
  have x₁ := E.off j 1 le_rfl (by have := Nat.one_le_two_pow (n := k); omega) M hoM hvM
  have hdM : (f j (i + 1)).onLine M := by euclid_finish
  have hcM' : (f (j + 1) (i + 1)).onLine M' := by euclid_finish
  have hco : f (j + 1) (i + 1) ≠ o' := by euclid_finish
  have hdo : f j (i + 1) ≠ o' := by euclid_finish
  have hcM : ¬ (f (j + 1) (i + 1)).onLine M := fun h => x₁ (by
    have : M = M' := two_points_determine_line o' (f (j + 1) (i + 1)) M M'
      ⟨⟨hoM, h, hco.symm⟩, hoM', hcM'⟩
    rw [this]; exact hvM')
  have hh : Space.dist (S (j + 1) (i + 1)) (F (j + 1) (i + 1)) =
      Space.dist (S j (i + 1)) (F j (i + 1)) := by
    rw [dC, dD, ← e₂]
  have n := fun (p q : Space.Point) => Space.dist_nonneg p q
  have hss := Space.same_side_trans _ P _ π ⟨sD, Space.same_side_symm _ P π sC⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · -- from the equator
    have hm : merid (2 ^ k) K P S j 0 = K j := by simp [merid]
    rw [hm]
    have Kπ := Space.over_on_plane π _ _ (E.oK j)
    have hKD : K j ≠ F j (0 + 1) := fun e => by
      have := Space.over_inj π _ _ _ ⟨E.oK j, e ▸ oD⟩
      rw [this] at hbD; euclid_finish
    have hKC : K j ≠ F (j + 1) (0 + 1) := fun e => by
      have := Space.over_inj π _ _ _ ⟨E.oK j, e ▸ oC⟩
      exact hcM (this ▸ hvM)
    have q₁ := above_dist RD Kπ hKD
    have q₂ := above_dist RC Kπ hKC
    have fr := off_ray_farther o' (v j) (f j (0 + 1)) (f (j + 1) (0 + 1)) M
      ⟨hoM, hvM, hdM, hvo, hdo, by euclid_finish, hcM, e₁.symm⟩
    rw [← Space.over_dist π _ _ _ _ ⟨E.oK j, oD⟩,
      ← Space.over_dist π _ _ _ _ ⟨E.oK j, oC⟩] at fr
    rw [Space.dist_symm (F (j + 1) (0 + 1)), hh] at q₂
    rw [Space.dist_symm (F j (0 + 1))] at q₁
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith [n (K j) (F j (0 + 1)), n (K j) (F (j + 1) (0 + 1)),
      n (K j) (S j (0 + 1)), n (K j) (S (j + 1) (0 + 1))]
  · rw [merid_mid j i hi₀ (by omega)]
    obtain ⟨hbA, -, oA, RA, sA, dA⟩ := T j i hi₀ (by omega)
    have hAM : (f j i).onLine M := by euclid_finish
    have hAo : f j i ≠ o' := by euclid_finish
    have hne := feet_ne E T j i (i + 1) hi₀ (by omega) hi
    have hFAD : F j i ≠ F j (i + 1) := fun e => hne (Space.over_inj π _ _ _ ⟨oA, e ▸ oD⟩)
    have hFAC : F j i ≠ F (j + 1) (i + 1) := fun e => by
      have := Space.over_inj π _ _ _ ⟨oA, e ▸ oC⟩
      rw [this] at hAM; exact hcM hAM
    have sAD := Space.same_side_trans _ P _ π ⟨sA, Space.same_side_symm _ P π sD⟩
    have sAC := Space.same_side_trans _ P _ π ⟨sA, Space.same_side_symm _ P π sC⟩
    have q₁ := above_sq RA RD sAD hFAD
    have q₂ := above_sq RA RC sAC hFAC
    have fr := off_ray_farther o' (f j i) (f j (i + 1)) (f (j + 1) (i + 1)) M
      ⟨hoM, hAM, hdM, hAo, hdo, by euclid_finish, hcM, e₁.symm⟩
    rw [← Space.over_dist π _ _ _ _ ⟨oA, oD⟩, ← Space.over_dist π _ _ _ _ ⟨oA, oC⟩] at fr
    rw [hh] at q₂
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith [n (F j i) (F j (i + 1)), n (F j i) (F (j + 1) (i + 1)),
      n (S j i) (S j (i + 1)), n (S j i) (S (j + 1) (i + 1))]

/-- A face of four sides between the meridians through `v j`, `v (j + 1)` and the
latitudes `i`, `i + 1`: it is in a plane all of whose points are further from the centre
than `r² - c²/2`, `c` the side of the polygon (`face_clear`). Euclid: `KBPS` is in one
plane [Props. 6.2, 11.6, 1.33, 11.9, 11.7], and it is in a circle. -/
theorem quad_face (j i : ℕ) (hi : i + 1 < 2 ^ k) :
    ∃ σ : Space.Plane, (merid (2 ^ k) K P S j i).onPlane σ ∧
      (merid (2 ^ k) K P S (j + 1) i).onPlane σ ∧
      (merid (2 ^ k) K P S (j + 1) (i + 1)).onPlane σ ∧
      (merid (2 ^ k) K P S j (i + 1)).onPlane σ ∧
      ∀ p : Space.Point, p.onPlane σ → |(o'─v 0)| * |(o'─v 0)| -
        |(v 0─v 1)| * |(v 0─v 1)| / 2 < Space.dist o p * Space.dist o p := by
  have := E.ho
  set A := merid (2 ^ k) K P S j i
  set B := merid (2 ^ k) K P S (j + 1) i
  set C := merid (2 ^ k) K P S (j + 1) (i + 1)
  set D := merid (2 ^ k) K P S j (i + 1)
  have rad : ∀ j' i', i' ≤ 2 ^ k →
      Space.dist o (merid (2 ^ k) K P S j' i') = |(o'─v 0)| := by
    intro j' i' h
    rw [merid_radius E T RP hP j' i' h]
    have := E.G.2.2.1 (j' + i'); have := E.G.2.2.1 0; euclid_finish
  have hAD : Space.dist A D = |(v 0─v 1)| := by
    rw [merid_dist E T RP hP j i (i + 1) (by omega) hi.le,
      show j + (i + 1) = j + i + 1 by omega,
      E.side_eq]
  have hc : 0 < |(v 0─v 1)| := by
    have := size_segment_pos.mpr (E.G.2.2.2.1 0).2.2
    rwa [size_segment] at this
  have hDm : D = S j (i + 1) := merid_mid j (i + 1) (by omega) hi
  have hCm : C = S (j + 1) (i + 1) := merid_mid (j + 1) (i + 1) (by omega) hi
  obtain ⟨hDC, -, dDC, -⟩ := lat_chord E T j (i + 1) (by omega) hi
  have hdc : |(f j (i + 1)─f (j + 1) (i + 1))| < |(v 0─v 1)| := by
    rw [← E.side_eq j]; exact (feet_chord E T j (i + 1) (by omega) hi).2
  -- the equator's side and its parallels
  obtain ⟨VV, hVV⟩ := line_from_points (v j) (v (j + 1)) (E.G.2.2.2.1 j).2.2
  obtain ⟨KK, oKK⟩ := Space.push_line VV π
  have KjK := Space.over_on_line π _ VV _ KK ⟨E.oK j, oKK, hVV.1⟩
  have Kj'K := Space.over_on_line π _ VV _ KK ⟨E.oK (j + 1), oKK, hVV.2⟩
  have hDC' : D ≠ C := by intro e; apply hDC; rw [← hDm, ← hCm]; exact e
  obtain ⟨DCl, dD, cD⟩ := Space.line_from_points D C hDC'
  obtain ⟨ρ₂, hDCρ, hKρ, par₂⟩ := lat_par E T j (i + 1) (by omega) hi VV hVV KK oKK DCl
    ⟨hDm ▸ dD, hCm ▸ cD⟩
  -- `d` is not on `ab`: `a`, `d` in the plane of the meridian, `b` not
  obtain ⟨σj, Mj, -, -, -, -, -, -, inσ, outσ, Kout⟩ := merid_plane E T RP hP j
  have Aσ := inσ i (by omega)
  have Dσ := inσ (i + 1) hi.le
  have Bσ : ¬ B.onPlane σj := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      have hB : B = K (j + 1) := by simp [B, merid]
      rw [hB]; exact Kout
    · exact outσ i h (by omega)
  have hADne : A ≠ D := fun e => by
    have := hAD; rw [e, Space.dist_self] at this; linarith
  have sideD : ∀ X : Space.Line, A.onLine X → B.onLine X → ¬ D.onLine X := by
    intro X aX bX dX
    exact Bσ (Space.on_plane_of_in_plane B X σj ⟨bX,
      Space.line_in_plane A D X σj ⟨hADne, aX, dX, Aσ, Dσ⟩⟩)
  have rA := rad j i (by omega)
  have rB := rad (j + 1) i (by omega)
  have rC := rad (j + 1) (i + 1) hi.le
  have rD := rad j (i + 1) hi.le
  have l₃ := diag_gt E T j i hi
  have l₂ : Space.dist D C < Space.dist A D := by
    rw [hAD, hDm, hCm, dDC]; exact hdc
  have fin : ∀ (σ : Space.Plane) (ABl : Space.Line), A.onLine ABl → B.onLine ABl →
      ABl.inPlane σ → DCl.inPlane σ → A ≠ B →
      (∀ p : Space.Point, p.onLine ABl → ¬ p.onLine DCl) →
      Space.dist A B ≤ Space.dist A D →
      ∃ σ : Space.Plane, A.onPlane σ ∧ B.onPlane σ ∧ C.onPlane σ ∧ D.onPlane σ ∧
        ∀ p : Space.Point, p.onPlane σ → |(o'─v 0)| * |(o'─v 0)| -
          |(v 0─v 1)| * |(v 0─v 1)| / 2 < Space.dist o p * Space.dist o p := by
    intro σ ABl aA bA hAσ hDσ hAB par l₁
    have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane σ) => Space.on_plane_of_in_plane x X σ ⟨hx, hX⟩
    refine ⟨σ, on A ABl aA hAσ, on B ABl bA hAσ, on C DCl cD hDσ, on D DCl dD hDσ, ?_⟩
    have := face_clear rA rB rC rD (on A ABl aA hAσ) (on B ABl bA hAσ) (on C DCl cD hDσ)
      (on D DCl dD hDσ) ABl DCl aA bA dD cD hAσ hDσ hAB hDC' par
      (sideD ABl aA bA) l₁ l₂ l₃
    rwa [hAD] at this
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have hA : A = K j := by simp [A, merid]
    have hB : B = K (j + 1) := by simp [B, merid]
    have hKK : K j ≠ K (j + 1) := fun e =>
      (E.G.2.2.2.1 j).2.2 (Space.over_inj π _ _ _ ⟨E.oK j, e ▸ E.oK (j + 1)⟩)
    refine fin ρ₂ KK (hA ▸ KjK) (hB ▸ Kj'K) hKρ hDCρ
      (by intro e; apply hKK; rw [← hA, ← hB]; exact e)
      (fun p hp hp' => par₂ p hp' hp) ?_
    rw [hAD, hA, hB, Space.over_dist π _ _ _ _ ⟨E.oK j, E.oK (j + 1)⟩, ← E.side_eq j]
  · have hAm : A = S j i := merid_mid j i h (by omega)
    have hBm : B = S (j + 1) i := merid_mid (j + 1) i h (by omega)
    obtain ⟨hAB, -, dAB, -⟩ := lat_chord E T j i h (by omega)
    have hAB' : A ≠ B := by intro e; apply hAB; rw [← hAm, ← hBm]; exact e
    obtain ⟨ABl, aA, bA⟩ := Space.line_from_points A B hAB'
    obtain ⟨ρ₁, hABρ, hKρ₁, par₁⟩ := lat_par E T j i h (by omega) VV hVV KK oKK ABl
      ⟨hAm ▸ aA, hBm ▸ bA⟩
    have hne : ABl ≠ DCl := fun e => sideD ABl aA bA (e ▸ dD)
    obtain ⟨σ, hσA, hσD, par⟩ := par_trans hABρ hKρ₁ par₁ hDCρ hKρ par₂ hne
    refine fin σ ABl aA bA hσA hσD hAB' par ?_
    rw [hAD, hAm, hBm, dAB, ← E.side_eq j]
    exact (feet_chord E T j i h (by omega)).2.le
/-- A face of three sides at the pole, on the latitude `n - 1` between the meridians
through `v j`, `v (j + 1)` (`face_clear_tri`). -/
theorem top_face (j : ℕ) :
    ∃ σ : Space.Plane, (merid (2 ^ k) K P S j (2 ^ k - 1)).onPlane σ ∧
      (merid (2 ^ k) K P S (j + 1) (2 ^ k - 1)).onPlane σ ∧ P.onPlane σ ∧
      ∀ p : Space.Point, p.onPlane σ → |(o'─v 0)| * |(o'─v 0)| -
        |(v 0─v 1)| * |(v 0─v 1)| / 2 < Space.dist o p * Space.dist o p := by
  have := E.ho
  have h2 := two_le E
  have hi₁ : 1 ≤ 2 ^ k - 1 := Nat.le_sub_of_add_le h2
  have hi₂ : 2 ^ k - 1 < 2 ^ k := by omega
  have hin : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  set i := 2 ^ k - 1 with hi_def
  set A := merid (2 ^ k) K P S j i
  set B := merid (2 ^ k) K P S (j + 1) i
  have hP' : ∀ j', merid (2 ^ k) K P S j' (2 ^ k) = P := by
    intro j'; simp [merid]
  have rad : ∀ j' i', i' ≤ 2 ^ k →
      Space.dist o (merid (2 ^ k) K P S j' i') = |(o'─v 0)| := by
    intro j' i' h
    rw [merid_radius E T RP hP j' i' h]
    have := E.G.2.2.1 (j' + i'); have := E.G.2.2.1 0; euclid_finish
  have hc : 0 < |(v 0─v 1)| := by
    have := size_segment_pos.mpr (E.G.2.2.2.1 0).2.2
    rwa [size_segment] at this
  have dPA : Space.dist P A = |(v 0─v 1)| := by
    rw [Space.dist_symm, ← hP' j, merid_dist E T RP hP j i (2 ^ k) hi₂ le_rfl, ← hin,
      show j + (i + 1) = j + i + 1 by omega, E.side_eq]
  have dPB : Space.dist P B = |(v 0─v 1)| := by
    rw [Space.dist_symm, ← hP' (j + 1), merid_dist E T RP hP (j + 1) i (2 ^ k) hi₂ le_rfl,
      ← hin, show j + 1 + (i + 1) = j + 1 + i + 1 by omega, E.side_eq]
  have hAm : A = S j i := merid_mid j i hi₁ hi₂
  have hBm : B = S (j + 1) i := merid_mid (j + 1) i hi₁ hi₂
  obtain ⟨hAB, -, dAB, -⟩ := lat_chord E T j i hi₁ hi₂
  have hAB' : A ≠ B := by intro e; apply hAB; rw [← hAm, ← hBm]; exact e
  obtain ⟨ABl, aA, bA⟩ := Space.line_from_points A B hAB'
  obtain ⟨σj, -, -, -, -, -, -, -, inσ, outσ, -⟩ := merid_plane E T RP hP j
  have Aσ := inσ i hi₂.le
  have Pσ : P.onPlane σj := by rw [← hP' j]; exact inσ (2 ^ k) le_rfl
  have Bσ := outσ i hi₁ hi₂
  have hAP : A ≠ P := fun e => by
    have := dPA; rw [e, Space.dist_self] at this; linarith
  have hPAB : ¬ P.onLine ABl := fun h => Bσ (Space.on_plane_of_in_plane B ABl σj
    ⟨bA, Space.line_in_plane A P ABl σj ⟨hAP, aA, h, Aσ, Pσ⟩⟩)
  obtain ⟨σ, aσ, bσ, pσ⟩ := Space.plane_from_points A B P
  have hABσ := Space.line_in_plane A B ABl σ ⟨hAB', aA, bA, aσ, bσ⟩
  refine ⟨σ, aσ, bσ, pσ, ?_⟩
  have := face_clear_tri (rad j i hi₂.le) (rad (j + 1) i hi₂.le)
    (by rw [← hP' j]; exact rad j (2 ^ k) le_rfl) aσ bσ pσ ABl aA bA hABσ hAB' hPAB
    (by rw [dPA, dPB]) (by
      rw [dPA, merid_mid j i hi₁ hi₂, merid_mid (j + 1) i hi₁ hi₂, dAB, ← E.side_eq j]
      exact (feet_chord E T j i hi₁ hi₂).2)
  rwa [dPA] at this

end

/-- The square on the side of the polygon is double the square on the radius less double
the rectangle of the radius and the distance of the foot `ρ₁` [Props. 1.47, 2.7]: so
`r² - c²/2` is `r ρ₁`, more than the square on any `s` less than `ρ₁`. -/
theorem side_square {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
    {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
    {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
    (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs : s < |(o'─f 0 1)|) :
    s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2 := by
  have h2 := two_le E
  obtain ⟨M, hoM, hfM, hxM, -, r⟩ := foot_angle E T 0 1 le_rfl (by omega)
  obtain ⟨hb, r', -⟩ := T 0 1 le_rfl (by omega)
  simp only [zero_add] at *
  have := E.ho
  have h0 := E.G.2.2.1 0
  have h1 := E.G.2.2.1 1
  have hfv : f 0 1 ≠ v 1 := fun e => hxM (e ▸ hfM)
  obtain ⟨FV, hFV⟩ := line_from_points (f 0 1) (v 1) hfv
  obtain ⟨OV, hOV⟩ := line_from_points o' (v 1) (by euclid_finish)
  obtain ⟨V01, hV01⟩ := line_from_points (v 0) (v 1) (E.G.2.2.2.1 0).2.2
  have q₁ := Elements.Book1.proposition_47 (f 0 1) o' (v 1) M OV FV
    ⟨by euclid_finish, r⟩
  have q₂ := Elements.Book1.proposition_47 (f 0 1) (v 0) (v 1) M V01 FV
    ⟨by euclid_finish, r'⟩
  have e₁ : |(o'─v 0)| = |(o'─f 0 1)| + |(f 0 1─v 0)| := by euclid_finish
  have e₂ : |(o'─v 1)| = |(o'─v 0)| := by euclid_finish
  have e₃ : |(o'─f 0 1)| = |(f 0 1─o')| := by euclid_finish
  have e₄ : |(v 0─f 0 1)| = |(f 0 1─v 0)| := by euclid_finish
  have n₁ : 0 ≤ |(f 0 1─v 0)| := segment_gte_zero _
  nlinarith

/-- Two points of a line on one ray from `o`. -/
theorem same_ray : ∀ (o x y : Point) (M : Line),
    o.onLine M ∧ x.onLine M ∧ y.onLine M ∧ x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ ¬ between x o y →
    between o x y ∨ between o y x := by
  rintro o x y M ⟨ho, hx, hy, hxo, hyo, hxy, hb⟩
  rcases between_points o x y M ⟨hxo.symm, hxy, hyo, ho, hx, hy⟩ with h | h | h
  · exact Or.inl h
  · exact absurd h hb
  · exact Or.inr h

/-- A point `p` within the angle `aob` (or on its sides) is on a ray from `o` meeting the
base `ab` at `q` [the crossbar]. -/
theorem angle_ray : ∀ (o a b p : Point) (OA OB AB : Line),
    formTriangle o a b OA AB OB ∧ p ≠ o ∧ (p.onLine OA ∨ p.sameSide b OA) ∧
    (p.onLine OB ∨ p.sameSide a OB) →
    ∃ q : Point, (q = a ∨ q = b ∨ between a q b) ∧
      (q = p ∨ between o p q ∨ between o q p) := by
  rintro o a b p OA OB AB ⟨T, hpo, h₁ | h₁, h₂ | h₂⟩
  · exfalso; exact hpo (by euclid_finish)
  · exact ⟨a, Or.inl rfl, by
      by_cases e : a = p
      · exact Or.inl e
      · right
        exact same_ray o p a OA ⟨by euclid_finish, h₁, by euclid_finish, hpo,
          by euclid_finish,
          fun h => e h.symm, by euclid_finish⟩⟩
  · exact ⟨b, Or.inr (Or.inl rfl), by
      by_cases e : b = p
      · exact Or.inl e
      · right
        exact same_ray o p b OB ⟨by euclid_finish, h₂, by euclid_finish, hpo,
          by euclid_finish,
          fun h => e h.symm, by euclid_finish⟩⟩
  · obtain ⟨OP, hOP⟩ := line_from_points o p hpo.symm
    have hs := sum_angles_onlyif o a b p OA OB (by euclid_finish)
    have hpos : 0 < ∠ p:o:b := by euclid_finish
    obtain ⟨g, hg, hb⟩ := crossbar a o b p OA OB AB OP ⟨by euclid_finish, ⟨hOP.1, hOP.2,
      hpo.symm⟩, h₁, by linarith⟩
    refine ⟨g, Or.inr (Or.inr hb), ?_⟩
    by_cases e : g = p
    · exact Or.inl e
    · right
      exact same_ray o p g OP ⟨hOP.1, hOP.2, hg, hpo, by euclid_finish, fun h => e h.symm,
        by euclid_finish⟩

/-! The pyramids on the faces -/
/-- A point `p` of the plane `δ` of `o`, `a`, `b`, within the angle `aob` (closed: on the
sides of the planes `δ₁` through `oa` towards `b`, `δ₂` through `ob` towards `a`), and on
the side of `o` of the plane `σ` of `ab`, is on a straight line from `o` to a point `q`
of `ab`, not beyond it. -/
theorem face_ray {δ δ₁ δ₂ σ : Space.Plane} {o a b p : Space.Point} (ho : ¬ o.onPlane σ)
    (aσ : a.onPlane σ) (bσ : b.onPlane σ) (hab : a ≠ b) (oδ : o.onPlane δ)
    (aδ : a.onPlane δ) (bδ : b.onPlane δ) (oδ₁ : o.onPlane δ₁) (aδ₁ : a.onPlane δ₁)
    (oδ₂ : o.onPlane δ₂) (bδ₂ : b.onPlane δ₂) (hb₁ : ¬ b.onPlane δ₁) (ha₂ : ¬ a.onPlane
      δ₂)
    (pδ : p.onPlane δ) (h₁ : p ∈ halfSpace δ₁ b) (h₂ : p ∈ halfSpace δ₂ a)
    (hσ : p ∈ halfSpace σ o) (hpo : p ≠ o) :
    ∃ q : Space.Point, q.onPlane σ ∧ (q = a ∨ q = b ∨ Space.between a q b) ∧
      (p = q ∨ Space.between o p q) := by
  have hoa : o ≠ a := fun e => ho (e ▸ aσ)
  have hob : o ≠ b := fun e => ho (e ▸ bσ)
  obtain ⟨OA, oOA, aOA⟩ := Space.line_from_points o a hoa
  obtain ⟨OB, oOB, bOB⟩ := Space.line_from_points o b hob
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  have hOAδ := Space.line_in_plane o a OA δ ⟨hoa, oOA, aOA, oδ, aδ⟩
  have hOBδ := Space.line_in_plane o b OB δ ⟨hob, oOB, bOB, oδ, bδ⟩
  have hABδ := Space.line_in_plane a b AB δ ⟨hab, aAB, bAB, aδ, bδ⟩
  have hABσ := Space.line_in_plane a b AB σ ⟨hab, aAB, bAB, aσ, bσ⟩
  have hOA₁ := Space.line_in_plane o a OA δ₁ ⟨hoa, oOA, aOA, oδ₁, aδ₁⟩
  have hOB₂ := Space.line_in_plane o b OB δ₂ ⟨hob, oOB, bOB, oδ₂, bδ₂⟩
  have hne₁ : δ ≠ δ₁ := fun e => hb₁ (e ▸ bδ)
  have hne₂ : δ ≠ δ₂ := fun e => ha₂ (e ▸ aδ)
  obtain ⟨o', oo⟩ := Space.pull_point o δ oδ
  obtain ⟨a', oa⟩ := Space.pull_point a δ aδ
  obtain ⟨b', ob⟩ := Space.pull_point b δ bδ
  obtain ⟨p', op⟩ := Space.pull_point p δ pδ
  obtain ⟨OA', oOA'⟩ := Space.pull_line OA δ hOAδ
  obtain ⟨OB', oOB'⟩ := Space.pull_line OB δ hOBδ
  obtain ⟨AB', oAB'⟩ := Space.pull_line AB δ hABδ
  have hoAB : ¬ o.onLine AB := fun h => ho (Space.on_plane_of_in_plane o AB σ ⟨h, hABσ⟩)
  have T : formTriangle o' a' b' OA' AB' OB' := by
    have := Space.over_on_line' δ o' OA' o OA ⟨oo, oOA', oOA⟩
    have := Space.over_on_line' δ a' OA' a OA ⟨oa, oOA', aOA⟩
    have := Space.over_on_line' δ o' OB' o OB ⟨oo, oOB', oOB⟩
    have := Space.over_on_line' δ b' OB' b OB ⟨ob, oOB', bOB⟩
    have := Space.over_on_line' δ a' AB' a AB ⟨oa, oAB', aAB⟩
    have := Space.over_on_line' δ b' AB' b AB ⟨ob, oAB', bAB⟩
    have : ¬ o'.onLine AB' := fun h => hoAB (Space.over_on_line δ o' AB' o AB ⟨oo, oAB',
        h⟩)
    have : o' ≠ a' := fun e => hoa (Space.over_unique δ o' o a ⟨oo, e ▸ oa⟩)
    have : o' ≠ b' := fun e => hob (Space.over_unique δ o' o b ⟨oo, e ▸ ob⟩)
    have : a' ≠ b' := fun e => hab (Space.over_unique δ a' a b ⟨oa, e ▸ ob⟩)
    euclid_finish
  have s₁ : p'.onLine OA' ∨ p'.sameSide b' OA' := by
    rcases h₁ with h | h
    · exact Or.inl (Space.over_on_line' δ p' OA' p OA ⟨op, oOA',
        on_section oOA' hOA₁ hne₁ pδ h⟩)
    · exact Or.inr (pull_same_side p b OA p' b' OA' δ δ₁ ⟨op, ob, oOA', hOA₁, h⟩)
  have s₂ : p'.onLine OB' ∨ p'.sameSide a' OB' := by
    rcases h₂ with h | h
    · exact Or.inl (Space.over_on_line' δ p' OB' p OB ⟨op, oOB',
        on_section oOB' hOB₂ hne₂ pδ h⟩)
    · exact Or.inr (pull_same_side p a OB p' a' OB' δ δ₂ ⟨op, oa, oOB', hOB₂, h⟩)
  have hpo' : p' ≠ o' := fun e => hpo (Space.over_unique δ p' p o ⟨op, e ▸ oo⟩)
  obtain ⟨q', hq₁, hq₂⟩ := angle_ray o' a' b' p' OA' OB' AB' ⟨T, hpo', s₁, s₂⟩
  obtain ⟨q, oq⟩ := Space.push_point q' δ
  have qAB' : q'.onLine AB' := by
    have := Space.over_on_line' δ a' AB' a AB ⟨oa, oAB', aAB⟩
    have := Space.over_on_line' δ b' AB' b AB ⟨ob, oAB', bAB⟩
    rcases hq₁ with rfl | rfl | h
    · assumption
    · assumption
    · euclid_finish
  have qσ := Space.on_plane_of_in_plane q AB σ ⟨Space.over_on_line δ q' AB' q AB ⟨oq,
      oAB', qAB'⟩, hABσ⟩
  refine ⟨q, qσ, ?_, ?_⟩
  · rcases hq₁ with rfl | rfl | h
    · exact Or.inl (Space.over_unique δ _ q a ⟨oq, oa⟩)
    · exact Or.inr (Or.inl (Space.over_unique δ _ q b ⟨oq, ob⟩))
    · exact Or.inr (Or.inr (Space.over_between δ a' q' b' a q b ⟨oa, oq, ob, h⟩))
  · rcases hq₂ with e | h | h
    · exact Or.inl (Space.over_unique δ _ p q ⟨op, e ▸ oq⟩)
    · exact Or.inr (Space.over_between δ o' p' q' o p q ⟨oo, op, oq, h⟩)
    · exfalso
      have hb := Space.over_between δ o' q' p' o q p ⟨oo, oq, op, h⟩
      have := Space.between_opposite o q p σ ⟨hb, qσ, ho⟩
      rcases hσ with h' | h'
      · have hqp : q ≠ p := (Space.between_symm o q p hb).2.2.2.1
        obtain ⟨QP, qQP, pQP⟩ := Space.line_from_points q p hqp
        have oQP := Space.between_on_line_2 p q o QP ⟨(Space.between_symm o q p hb).1,
            pQP, qQP⟩
        exact ho (Space.on_plane_of_in_plane o QP σ
          ⟨oQP, Space.line_in_plane q p QP σ ⟨hqp, qQP, pQP, qσ, h'⟩⟩)
      · exact this (Space.same_side_symm _ _ σ h')

/-- A point `p` within the three planes through `o` and the sides of the triangle `abc`
of `σ`, strictly, on the side of `o` of `σ`: the straight line from `o` through `p` meets
`σ` beyond `p`. In the plane through `o`, `b`, `p`: its section with `σ` passes within the
angle `abc` and meets `ac` at `d`, and `p` is within the angle `bod` [the crossbar]. -/
theorem ray_inside {σ δab δbc δca : Space.Plane} {o a b c p : Space.Point}
    (ho : ¬ o.onPlane σ) (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab) (cab : ¬ c.onPlane
      δab)
    (obc : o.onPlane δbc) (bbc : b.onPlane δbc) (cbc : c.onPlane δbc) (abc : ¬ a.onPlane
      δbc)
    (oca : o.onPlane δca) (cca : c.onPlane δca) (aca : a.onPlane δca) (bca : ¬ b.onPlane
      δca)
    (h₁ : p.sameSide c δab) (h₂ : p.sameSide a δbc) (h₃ : p.sameSide b δca)
    (hσ : p.sameSide o σ) :
    ∃ q : Space.Point, q.onPlane σ ∧ Space.between o p q := by
  have hob : o ≠ b := fun e => ho (e ▸ bσ)
  have hpσ := (Space.same_side_not_on p o σ hσ).1
  have hpab := (Space.same_side_not_on p c δab h₁).1
  obtain ⟨OB, oOB, bOB⟩ := Space.line_from_points o b hob
  have hOBab := Space.line_in_plane o b OB δab ⟨hob, oOB, bOB, oab, bab⟩
  have hOBbc := Space.line_in_plane o b OB δbc ⟨hob, oOB, bOB, obc, bbc⟩
  have hpOB : ¬ p.onLine OB := fun h => hpab (Space.on_plane_of_in_plane p OB δab ⟨h,
      hOBab⟩)
  obtain ⟨τ, oτ, bτ, pτ⟩ := Space.plane_from_points o b p
  have hOBτ := Space.line_in_plane o b OB τ ⟨hob, oOB, bOB, oτ, bτ⟩
  have hστ : σ ≠ τ := fun e => ho (e ▸ oτ)
  obtain ⟨ℓ, hℓσ, hℓτ, hℓ⟩ := Elements.Book11.proposition_3 b σ τ ⟨hστ, bσ, bτ⟩
  have bℓ := hℓ b bσ bτ
  have on := fun (x : Space.Point) (X : Space.Line) (ρ : Space.Plane) (hx : x.onLine X)
      (hX : X.inPlane ρ) => Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  -- in the plane `τ`: a point `d₀` of `ℓ` on the side of `p` of `ob`
  obtain ⟨o₁, oo⟩ := Space.pull_point o τ oτ
  obtain ⟨b₁, ob⟩ := Space.pull_point b τ bτ
  obtain ⟨p₁, op⟩ := Space.pull_point p τ pτ
  obtain ⟨OB₁, oOB₁⟩ := Space.pull_line OB τ hOBτ
  obtain ⟨ℓ₁, oℓ⟩ := Space.pull_line ℓ τ hℓτ
  have b₁OB := Space.over_on_line' τ b₁ OB₁ b OB ⟨ob, oOB₁, bOB⟩
  have b₁ℓ := Space.over_on_line' τ b₁ ℓ₁ b ℓ ⟨ob, oℓ, bℓ⟩
  have o₁OB := Space.over_on_line' τ o₁ OB₁ o OB ⟨oo, oOB₁, oOB⟩
  have o₁ℓ : ¬ o₁.onLine ℓ₁ := fun h =>
    ho (on o ℓ σ (Space.over_on_line τ o₁ ℓ₁ o ℓ ⟨oo, oℓ, h⟩) hℓσ)
  have hOBℓ : OB₁ ≠ ℓ₁ := fun e => o₁ℓ (e ▸ o₁OB)
  have p₁OB : ¬ p₁.onLine OB₁ := fun h => hpOB (Space.over_on_line τ p₁ OB₁ p OB ⟨op,
      oOB₁, h⟩)
  obtain ⟨d₀₁, hd₀ℓ, hd₀s⟩ := point_on_line_same_side OB₁ ℓ₁ p₁
    ⟨p₁OB, intersection_lines_common_point b₁ OB₁ ℓ₁ ⟨b₁OB, b₁ℓ, hOBℓ⟩⟩
  obtain ⟨d₀, od₀⟩ := Space.push_point d₀₁ τ
  have d₀ℓ := Space.over_on_line τ d₀₁ ℓ₁ d₀ ℓ ⟨od₀, oℓ, hd₀ℓ⟩
  have d₀σ := on d₀ ℓ σ d₀ℓ hℓσ
  -- `d₀` is within the angle `abc`
  have hτab : τ ≠ δab := fun e => hpab (e ▸ pτ)
  have hτbc : τ ≠ δbc := fun e => (Space.same_side_not_on p a δbc h₂).1 (e ▸ pτ)
  have s₁ := push_same_side oOB₁ hOBab hτab od₀ op hd₀s
  have s₂ := push_same_side oOB₁ hOBbc hτbc od₀ op hd₀s
  have t₁ := Space.same_side_trans d₀ p c δab ⟨s₁, h₁⟩
  have t₂ := Space.same_side_trans d₀ p a δbc ⟨s₂, h₂⟩
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c hbc
  obtain ⟨CA, cCA, aCA⟩ := Space.line_from_points c a hca
  have hABσ := Space.line_in_plane a b AB σ ⟨hab, aAB, bAB, aσ, bσ⟩
  have hBCσ := Space.line_in_plane b c BC σ ⟨hbc, bBC, cBC, bσ, cσ⟩
  have hCAσ := Space.line_in_plane c a CA σ ⟨hca, cCA, aCA, cσ, aσ⟩
  have hABab := Space.line_in_plane a b AB δab ⟨hab, aAB, bAB, aab, bab⟩
  have hBCbc := Space.line_in_plane b c BC δbc ⟨hbc, bBC, cBC, bbc, cbc⟩
  have hCAca := Space.line_in_plane c a CA δca ⟨hca, cCA, aCA, cca, aca⟩
  obtain ⟨a₂, oa₂⟩ := Space.pull_point a σ aσ
  obtain ⟨b₂, ob₂⟩ := Space.pull_point b σ bσ
  obtain ⟨c₂, oc₂⟩ := Space.pull_point c σ cσ
  obtain ⟨d₀₂, od₀₂⟩ := Space.pull_point d₀ σ d₀σ
  obtain ⟨AB₂, oAB⟩ := Space.pull_line AB σ hABσ
  obtain ⟨BC₂, oBC⟩ := Space.pull_line BC σ hBCσ
  obtain ⟨CA₂, oCA⟩ := Space.pull_line CA σ hCAσ
  obtain ⟨ℓ₂, oℓ₂⟩ := Space.pull_line ℓ σ hℓσ
  have u₁ := pull_same_side d₀ c AB d₀₂ c₂ AB₂ σ δab ⟨od₀₂, oc₂, oAB, hABab, t₁⟩
  have u₂ := pull_same_side d₀ a BC d₀₂ a₂ BC₂ σ δbc ⟨od₀₂, oa₂, oBC, hBCbc, t₂⟩
  have hcAB : ¬ c.onLine AB := fun h => cab (on c AB δab h hABab)
  have a₂AB := Space.over_on_line' σ a₂ AB₂ a AB ⟨oa₂, oAB, aAB⟩
  have b₂AB := Space.over_on_line' σ b₂ AB₂ b AB ⟨ob₂, oAB, bAB⟩
  have b₂BC := Space.over_on_line' σ b₂ BC₂ b BC ⟨ob₂, oBC, bBC⟩
  have c₂BC := Space.over_on_line' σ c₂ BC₂ c BC ⟨oc₂, oBC, cBC⟩
  have c₂CA := Space.over_on_line' σ c₂ CA₂ c CA ⟨oc₂, oCA, cCA⟩
  have a₂CA := Space.over_on_line' σ a₂ CA₂ a CA ⟨oa₂, oCA, aCA⟩
  have c₂AB : ¬ c₂.onLine AB₂ := fun h => hcAB (Space.over_on_line σ c₂ AB₂ c AB ⟨oc₂,
      oAB, h⟩)
  have T₂ : formTriangle b₂ a₂ c₂ AB₂ CA₂ BC₂ := by
    have : a₂ ≠ b₂ := fun e => hab (Space.over_unique σ a₂ a b ⟨oa₂, e ▸ ob₂⟩)
    have : b₂ ≠ c₂ := fun e => hbc (Space.over_unique σ b₂ b c ⟨ob₂, e ▸ oc₂⟩)
    have : c₂ ≠ a₂ := fun e => hca (Space.over_unique σ c₂ c a ⟨oc₂, e ▸ oa₂⟩)
    euclid_finish
  have hd₀b : d₀₂ ≠ b₂ := by
    intro e
    have : d₀ = b := Space.over_unique σ d₀₂ d₀ b ⟨od₀₂, e ▸ ob₂⟩
    rw [this] at od₀
    have := Space.over_inj τ d₀₁ b₁ b ⟨od₀, ob⟩
    subst this
    exact (by euclid_finish : ¬ d₀₁.sameSide p₁ OB₁) hd₀s
  obtain ⟨d₂, hd₁, hd₂⟩ := angle_ray b₂ a₂ c₂ d₀₂ AB₂ BC₂ CA₂
    ⟨T₂, hd₀b, Or.inr u₁, Or.inr u₂⟩
  obtain ⟨d, od⟩ := Space.push_point d₂ σ
  have d₂CA : d₂.onLine CA₂ := by rcases hd₁ with rfl | rfl | h <;> euclid_finish
  have dCA := Space.over_on_line σ d₂ CA₂ d CA ⟨od, oCA, d₂CA⟩
  have dσ := Space.over_on_plane σ d₂ d od
  have dca := on d CA δca dCA hCAca
  have b₂ℓ := Space.over_on_line' σ b₂ ℓ₂ b ℓ ⟨ob₂, oℓ₂, bℓ⟩
  have d₀₂ℓ := Space.over_on_line' σ d₀₂ ℓ₂ d₀ ℓ ⟨od₀₂, oℓ₂, d₀ℓ⟩
  have d₂ℓ : d₂.onLine ℓ₂ := by rcases hd₂ with rfl | h | h <;> euclid_finish
  have dℓ := Space.over_on_line σ d₂ ℓ₂ d ℓ ⟨od, oℓ₂, d₂ℓ⟩
  have dτ := on d ℓ τ dℓ hℓτ
  have hdb : d ≠ b := fun e => by
    rw [e] at od
    have := Space.over_inj σ d₂ b₂ b ⟨od, ob₂⟩
    subst this
    exact (by euclid_finish : ¬ d₂.onLine CA₂) d₂CA
  have hod : o ≠ d := fun e => ho (e ▸ dσ)
  -- in `τ`: `p` within the angle `bod`
  obtain ⟨d₁, od₁⟩ := Space.pull_point d τ dτ
  have ray : d = d₀ ∨ Space.between b d₀ d ∨ Space.between b d d₀ := by
    rcases hd₂ with e | h | h
    · exact Or.inl (Space.over_unique σ d₂ d d₀ ⟨od, e ▸ od₀₂⟩)
    · exact Or.inr (Or.inl (Space.over_between σ b₂ d₀₂ d₂ b d₀ d ⟨ob₂, od₀₂, od, h⟩))
    · exact Or.inr (Or.inr (Space.over_between σ b₂ d₂ d₀₂ b d d₀ ⟨ob₂, od, od₀₂, h⟩))
  have ray₁ : d₁ = d₀₁ ∨ between b₁ d₀₁ d₁ ∨ between b₁ d₁ d₀₁ := by
    rcases ray with e | h | h
    · exact Or.inl (Space.over_inj τ d₁ d₀₁ d ⟨od₁, e ▸ od₀⟩)
    · exact Or.inr (Or.inl (Space.over_between' τ b₁ d₀₁ d₁ b d₀ d ⟨ob, od₀, od₁, h⟩))
    · exact Or.inr (Or.inr (Space.over_between' τ b₁ d₁ d₀₁ b d d₀ ⟨ob, od₁, od₀, h⟩))
  have d₀OB : ¬ d₀₁.onLine OB₁ := by euclid_finish
  have hd₁b : d₁ ≠ b₁ := fun e => hdb (Space.over_unique τ d₁ d b ⟨od₁, e ▸ ob⟩)
  have v₁ : p₁.sameSide d₁ OB₁ := by
    have : d₁.sameSide d₀₁ OB₁ := by rcases ray₁ with e | h | h <;> euclid_finish
    euclid_finish
  obtain ⟨OD, oOD, dOD⟩ := Space.line_from_points o d hod
  have hODca := Space.line_in_plane o d OD δca ⟨hod, oOD, dOD, oca, dca⟩
  have hODτ := Space.line_in_plane o d OD τ ⟨hod, oOD, dOD, oτ, dτ⟩
  obtain ⟨OD₁, oOD₁⟩ := Space.pull_line OD τ hODτ
  have v₂ := pull_same_side p b OD p₁ b₁ OD₁ τ δca ⟨op, ob, oOD₁, hODca, h₃⟩
  obtain ⟨BD, bBD, dBD⟩ := Space.line_from_points b d hdb.symm
  have hBDσ := Space.line_in_plane b d BD σ ⟨hdb.symm, bBD, dBD, bσ, dσ⟩
  have hBDτ := Space.line_in_plane b d BD τ ⟨hdb.symm, bBD, dBD, bτ, dτ⟩
  obtain ⟨BD₁, oBD₁⟩ := Space.pull_line BD τ hBDτ
  have hoBD : ¬ o.onLine BD := fun h => ho (on o BD σ h hBDσ)
  have T₁ : formTriangle o₁ b₁ d₁ OB₁ BD₁ OD₁ := by
    have := Space.over_on_line' τ o₁ OD₁ o OD ⟨oo, oOD₁, oOD⟩
    have := Space.over_on_line' τ d₁ OD₁ d OD ⟨od₁, oOD₁, dOD⟩
    have := Space.over_on_line' τ b₁ BD₁ b BD ⟨ob, oBD₁, bBD⟩
    have := Space.over_on_line' τ d₁ BD₁ d BD ⟨od₁, oBD₁, dBD⟩
    have : ¬ o₁.onLine BD₁ := fun h => hoBD (Space.over_on_line τ o₁ BD₁ o BD ⟨oo, oBD₁,
        h⟩)
    have : o₁ ≠ b₁ := fun e => hob (Space.over_unique τ o₁ o b ⟨oo, e ▸ ob⟩)
    have : o₁ ≠ d₁ := fun e => hod (Space.over_unique τ o₁ o d ⟨oo, e ▸ od₁⟩)
    euclid_finish
  have hpo : p ≠ o := fun e => hpab (e ▸ oab)
  have hpo₁ : p₁ ≠ o₁ := fun e => hpo (Space.over_unique τ p₁ p o ⟨op, e ▸ oo⟩)
  obtain ⟨q₁, hq₁, hq₂⟩ := angle_ray o₁ b₁ d₁ p₁ OB₁ OD₁ BD₁
    ⟨T₁, hpo₁, Or.inr v₁, Or.inr v₂⟩
  obtain ⟨q, oq⟩ := Space.push_point q₁ τ
  have q₁BD : q₁.onLine BD₁ := by
    have := Space.over_on_line' τ b₁ BD₁ b BD ⟨ob, oBD₁, bBD⟩
    have := Space.over_on_line' τ d₁ BD₁ d BD ⟨od₁, oBD₁, dBD⟩
    rcases hq₁ with rfl | rfl | h
    · assumption
    · assumption
    · euclid_finish
  have qσ := on q BD σ (Space.over_on_line τ q₁ BD₁ q BD ⟨oq, oBD₁, q₁BD⟩) hBDσ
  refine ⟨q, qσ, ?_⟩
  rcases hq₂ with e | h | h
  · exact absurd (by rw [Space.over_unique τ p₁ p q ⟨op, e ▸ oq⟩]; exact qσ) hpσ
  · exact Space.over_between τ o₁ p₁ q₁ o p q ⟨oo, op, oq, h⟩
  · have hb := Space.over_between τ o₁ q₁ p₁ o q p ⟨oo, oq, op, h⟩
    exact absurd (Space.same_side_symm _ _ σ hσ) (Space.between_opposite o q p σ ⟨hb,
        qσ, ho⟩)

/-- A point within the three planes through `o` and the sides of the triangle `abc` of
`σ` (on them or towards the opposite angles), and on the side of `o` of `σ`, is in the
pyramid on `abc` with the apex `o` (`ray_inside`, `face_ray`). -/
theorem in_pyramid {σ δab δbc δca : Space.Plane} {o a b c p : Space.Point}
    {a' b' c' : Point} {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b)
    (oc : σ.over c' c) (T : formTriangle a' b' c' AB BC CA) (ho : ¬ o.onPlane σ)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab) (cab : ¬ c.onPlane
      δab)
    (obc : o.onPlane δbc) (bbc : b.onPlane δbc) (cbc : c.onPlane δbc) (abc : ¬ a.onPlane
      δbc)
    (oca : o.onPlane δca) (cca : c.onPlane δca) (aca : a.onPlane δca) (bca : ¬ b.onPlane
      δca)
    (h₁ : p ∈ halfSpace δab c) (h₂ : p ∈ halfSpace δbc a) (h₃ : p ∈ halfSpace δca b)
    (hσ : p ∈ halfSpace σ o) : p ∈ coneOver o σ (triangle a' b' c' AB BC CA) := by
  by_cases hpo : p = o
  · exact Or.inl hpo
  have aσ := Space.over_on_plane σ a' a oa
  have bσ := Space.over_on_plane σ b' b ob
  have cσ := Space.over_on_plane σ c' c oc
  have hab : a ≠ b := fun e => (by euclid_finish : a' ≠ b') (Space.over_inj σ a' b' a
      ⟨oa, e ▸ ob⟩)
  have hbc : b ≠ c := fun e => (by euclid_finish : b' ≠ c') (Space.over_inj σ b' c' b
      ⟨ob, e ▸ oc⟩)
  have hca : c ≠ a := fun e => (by euclid_finish : c' ≠ a') (Space.over_inj σ c' a' c
      ⟨oc, e ▸ oa⟩)
  -- the straight line from `o` through `p` meets `σ` at `q`, not before `p`
  obtain ⟨q, qσ, hq⟩ : ∃ q : Space.Point, q.onPlane σ ∧ (p = q ∨ Space.between o p q) :=
      by
    rcases hσ with hpσ | hs
    · exact ⟨p, hpσ, Or.inl rfl⟩
    by_cases e₁ : p.onPlane δab
    · obtain ⟨q, qσ, -, hq⟩ := face_ray ho aσ bσ hab oab aab bab oca aca obc bbc bca abc
        e₁
        h₃ h₂ (Or.inr hs) hpo
      exact ⟨q, qσ, hq⟩
    by_cases e₂ : p.onPlane δbc
    · obtain ⟨q, qσ, -, hq⟩ := face_ray ho bσ cσ hbc obc bbc cbc oab bab oca cca cab bca
        e₂
        h₁ h₃ (Or.inr hs) hpo
      exact ⟨q, qσ, hq⟩
    by_cases e₃ : p.onPlane δca
    · obtain ⟨q, qσ, -, hq⟩ := face_ray ho cσ aσ hca oca cca aca obc cbc oab aab abc cab
        e₃
        h₂ h₁ (Or.inr hs) hpo
      exact ⟨q, qσ, hq⟩
    have s₁ : p.sameSide c δab := h₁.resolve_left e₁
    have s₂ : p.sameSide a δbc := h₂.resolve_left e₂
    have s₃ : p.sameSide b δca := h₃.resolve_left e₃
    obtain ⟨q, qσ, hq⟩ := ray_inside ho aσ bσ cσ hab hbc hca oab aab bab cab obc bbc cbc
        abc
      oca cca aca bca s₁ s₂ s₃ hs
    exact ⟨q, qσ, Or.inr hq⟩
  have tr : ∀ (δ : Space.Plane) (x : Space.Point), o.onPlane δ →
      p ∈ halfSpace δ x → q ∈ halfSpace δ x := by
    intro δ x hoδ hp
    rcases hq with rfl | h
    · exact hp
    · exact (ray_halfSpace hoδ h).mp hp
  obtain ⟨q', oq⟩ := Space.pull_point q σ qσ
  have side : ∀ (δ : Space.Plane) (L : Line) (x y z : Space.Point) (x' y' z' : Point),
      σ.over x' x → σ.over y' y → σ.over z' z → x' ≠ y' → x'.onLine L → y'.onLine L →
      x.onPlane δ → y.onPlane δ → ¬ z.onPlane δ → q ∈ halfSpace δ z →
      q' ∈ halfPlane L z' := by
    intro δ L x y z x' y' z' ox oy oz hxy hx hy xδ yδ zδ hq'
    obtain ⟨M, oM⟩ := Space.push_line L σ
    have xM := Space.over_on_line σ x' L x M ⟨ox, oM, hx⟩
    have yM := Space.over_on_line σ y' L y M ⟨oy, oM, hy⟩
    have hxy' : x ≠ y := fun e => hxy (Space.over_inj σ x' y' x ⟨ox, e ▸ oy⟩)
    have hMδ := Space.line_in_plane x y M δ ⟨hxy', xM, yM, xδ, yδ⟩
    have hne : σ ≠ δ := fun e => zδ (e ▸ Space.over_on_plane σ z' z oz)
    exact (halfSpace_iff oM hMδ hne oq oz).mp hq'
  have t₁ := side δab AB a b c a' b' c' oa ob oc (by euclid_finish) (by euclid_finish)
    (by euclid_finish) aab bab cab (tr δab c oab h₁)
  have t₂ := side δbc BC b c a b' c' a' ob oc oa (by euclid_finish) (by euclid_finish)
    (by euclid_finish) bbc cbc abc (tr δbc a obc h₂)
  have t₃ := side δca CA c a b c' a' b' oc oa ob (by euclid_finish) (by euclid_finish)
    (by euclid_finish) cca aca bca (tr δca b oca h₃)
  exact Or.inr ⟨q, ⟨q', ⟨⟨t₁, t₂⟩, t₃⟩, oq⟩, hq⟩

/-- A closed half-space has the straight lines joining its points. -/
theorem halfSpace_between {δ : Space.Plane} {x u w y : Space.Point}
    (hu : u ∈ halfSpace δ x) (hw : w ∈ halfSpace δ x) (h : Space.between u y w) :
    y ∈ halfSpace δ x := by
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact Or.inl (Space.between_on_plane u y w δ ⟨h, hu, hw⟩)
  · exact Or.inr (Space.same_side_trans y w x δ
      ⟨Space.ray_same_side u y w δ ⟨h, hu, (Space.same_side_not_on w x δ hw).1⟩, hw⟩)
  · exact Or.inr (Space.same_side_trans y u x δ
      ⟨Space.ray_same_side w y u δ ⟨(Space.between_symm u y w h).1, hw,
        (Space.same_side_not_on u x δ hu).1⟩, hu⟩)
  · have := Space.between_same_side u y w δ ⟨h, Space.same_side_trans u x w δ
      ⟨hu, Space.same_side_symm w x δ hw⟩⟩
    exact Or.inr (Space.same_side_trans y u x δ ⟨Space.same_side_symm u y δ this, hu⟩)

/-- A sphere has the straight lines joining its points [Prop. 3.2]. -/
theorem sphere_between {o u w y : Space.Point} {r : ℝ} (hu : Space.dist o u ≤ r)
    (hw : Space.dist o w ≤ r) (h : Space.between u y w) : Space.dist o y ≤ r := by
  obtain ⟨ρ, oρ, uρ, wρ⟩ := Space.plane_from_points o u w
  have yρ : y.onPlane ρ := Space.between_on_plane u y w ρ ⟨h, uρ, wρ⟩
  obtain ⟨o', oo⟩ := Space.pull_point o ρ oρ
  obtain ⟨u', ou⟩ := Space.pull_point u ρ uρ
  obtain ⟨w', ow⟩ := Space.pull_point w ρ wρ
  obtain ⟨y', oy⟩ := Space.pull_point y ρ yρ
  have hb := Space.over_between' ρ u' y' w' u y w ⟨ou, oy, ow, h⟩
  rw [Space.over_dist ρ o' u' o u ⟨oo, ou⟩] at hu
  rw [Space.over_dist ρ o' w' o w ⟨oo, ow⟩] at hw
  rw [Space.over_dist ρ o' y' o y ⟨oo, oy⟩]
  -- the circle about `o'` through the further of `u'`, `w'`
  have hne : u' ≠ w' := by euclid_finish
  have key : ∀ (u w : Point), (u = u' ∧ w = w' ∨ u = w' ∧ w = u') →
      |(o'─u)| ≤ |(o'─w)| → |(o'─y')| ≤ |(o'─w)| := by
    intro u w e hle
    have hw0 : o' ≠ w := by
      intro hw0
      subst hw0
      have h0 : |(o'─o')| = 0 := zero_segment_onlyif o' o' rfl
      have : |(o'─u)| = 0 := by have := segment_gte_zero (o'─u); linarith
      have hu0 : o' = u := by euclid_finish
      subst hu0
      rcases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> exact hne (by rw [← e₁, ← e₂]) |>.elim
    obtain ⟨γ, hγ⟩ := circle_from_points o' w hw0
    have hu' : ¬ u.outsideCircle γ := by
      rcases lt_or_eq_of_le hle with h | h <;> euclid_finish
    have : y'.insideCircle γ := by
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact circle_points_between u w y' γ ⟨hu', by euclid_finish, hb⟩
      · exact circle_points_between w u y' γ ⟨by euclid_finish, hu', hb⟩
    euclid_finish
  rcases le_total |(o'─u')| |(o'─w')| with h' | h'
  · exact le_trans (key u' w' (Or.inl ⟨rfl, rfl⟩) h') hw
  · exact le_trans (key w' u' (Or.inr ⟨rfl, rfl⟩) h') hu

/-- A pyramid is in any solid which has its angles and the straight lines joining its
points. -/
theorem pyramid_sub {σ : Space.Plane} {o a b c : Space.Point} {a' b' c' : Point}
    {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b) (oc : σ.over c' c)
    (T : formTriangle a' b' c' AB BC CA) (X : Set Space.Point)
    (hX : ∀ u w y, u ∈ X → w ∈ X → Space.between u y w → y ∈ X) (ho : o ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (hc : c ∈ X) : coneOver o σ (triangle a' b' c' AB BC CA) ⊆ X := by
  rintro p (rfl | ⟨q, ⟨q', ⟨⟨t₁, t₂⟩, t₃⟩, oq⟩, hpq⟩)
  · exact ho
  have hq : q ∈ X := by
    by_cases e : q' = a'
    · rw [Space.over_unique σ q' q a ⟨oq, e ▸ oa⟩]; exact ha
    obtain ⟨y', hy, hqy⟩ := triangle_ray a' b' c' q' AB BC CA ⟨T, t₁, t₂, t₃, e⟩
    obtain ⟨y, oy⟩ := Space.push_point y' σ
    have hyX : y ∈ X := by
      rcases hy with rfl | rfl | h
      · rw [Space.over_unique σ _ y b ⟨oy, ob⟩]; exact hb
      · rw [Space.over_unique σ _ y c ⟨oy, oc⟩]; exact hc
      · exact hX b c y hb hc (Space.over_between σ b' y' c' b y c ⟨ob, oy, oc, h⟩)
    rcases hqy with rfl | h
    · rw [Space.over_unique σ _ q y ⟨oq, oy⟩]; exact hyX
    · exact hX a y q ha hyX (Space.over_between σ a' q' y' a q y ⟨oa, oq, oy, h⟩)
  rcases hpq with rfl | h
  · exact hq
  · exact hX o q p ho hq h

namespace Equator
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

/-- The vertex half the polygon on from `v l` is on its diameter [Prop. 1.14]. -/
theorem antipode (E : Equator π o o' α k v L K) (l : ℕ) (M : Line) (hoM : o'.onLine M)
    (hvM : (v l).onLine M) :
    (v (l + 2 * 2 ^ k)).onLine M ∧ between (v l) o' (v (l + 2 * 2 ^ k)) := by
  have h2 := two_le E
  have := E.ho
  set n := 2 ^ k with hn
  have hl := E.G.2.2.1 l
  have hm := E.G.2.2.1 (l + n)
  have hf := E.G.2.2.1 (l + 2 * n)
  have hmo : v (l + n) ≠ o' := by euclid_finish
  obtain ⟨Mm, hoMm, hvMm⟩ := line_from_points o' (v (l + n)) hmo.symm
  -- `v l` and `v (l + 2n)` are on opposite sides of the radius to `v (l + n)`
  have s₁ := (E.G.order E.ho E.θ_pos l n (by omega) (by
    have : (n : ℝ) * (∟ / 2 ^ k) = ∟ := by rw [hn]; push_cast; field_simp
    rw [this]; linarith [E.right_pos])).2.2 (by omega) Mm hoMm hvMm
  have s₂ := E.side (l + n) 1 n le_rfl (by omega) (by omega) Mm hoMm hvMm
  have θ₁ : ∠ (v (l + n)):o':(v (l + n - 1)) < ∟ + ∟ := by
    have g := E.G.2.2.2.2.2 (l + n - 1)
    rw [show l + n - 1 + 1 = l + n by omega] at g
    have hx : v (l + n - 1) ≠ o' := by have := E.G.2.2.1 (l + n - 1); euclid_finish
    rw [angle_symm (v (l + n)) o' (v (l + n - 1)) ⟨hmo, hx.symm⟩, g]
    have := E.hθ; linarith [E.right_pos]
  have θ₂ : ∠ (v (l + n)):o':(v (l + n + 1)) < ∟ + ∟ := by
    rw [E.G.2.2.2.2.2 (l + n)]; have := E.hθ; linarith [E.right_pos]
  have ch := E.G.chord E.ho (l + n - 1)
  rw [show l + n - 1 + 1 = l + n by omega, show l + n - 1 + 2 = l + n + 1 by omega] at ch
  have op := chord_sides o' (v (l + n)) (v (l + n - 1)) (v (l + n + 1)) α Mm
    ⟨E.ho, hm, E.G.2.2.1 _, E.G.2.2.1 _, ⟨hoMm, hvMm, hmo.symm⟩, ch, by
      have := E.G.ne_two (l + n - 1); rwa [show l + n - 1 + 2 = l + n + 1 by omega] at
          this,
      by have := (E.G.2.2.2.1 (l + n - 1)).2.2; rwa [show l + n - 1 + 1 = l + n by
          omega] at this,
      (E.G.2.2.2.1 (l + n)).2.2.symm, θ₁, θ₂⟩
  have hlf : (v l).opposingSides (v (l + 2 * n)) Mm := by
    rw [show l + 2 * n = l + n + n by omega]
    have := s₂
    rw [show l + n + n = l + n + n by rfl] at this
    refine ⟨by euclid_finish, by euclid_finish, ?_⟩
    have := op.2.2
    euclid_finish
  have hlo : v l ≠ o' := by euclid_finish
  have hfo : v (l + 2 * n) ≠ o' := by euclid_finish
  obtain ⟨Mf, hoMf, hvMf⟩ := line_from_points o' (v (l + 2 * n)) hfo.symm
  have q₁ := E.quarter l
  have q₂ := E.quarter (l + n)
  rw [show l + n + 2 ^ k = l + 2 * n by omega] at q₂
  have e := Elements.Book1.proposition_14 (v (l + n)) o' (v l) (v (l + 2 * n)) Mm M Mf
    ⟨⟨hvMm, hoMm, hmo⟩, ⟨hoM, hvM, hlo.symm⟩, ⟨hoMf, hvMf, hfo.symm⟩, hlf, by
      rw [angle_symm (v (l + n)) o' (v l) ⟨hmo, hlo.symm⟩, q₁, q₂]⟩
  subst e
  refine ⟨hvMf, ?_⟩
  have hne : v l ≠ v (l + 2 * n) := by euclid_finish
  exact circle_line_intersections o' (v l) (v (l + 2 * n)) M α
    ⟨hoM, hvM, hvMf, by euclid_finish, hl, hf, hne⟩

end Equator

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
  {σ : Space.Plane} {M : Space.Line} {M' : Line} (oM : π.overLine M' M) (hMσ : M.inPlane
      σ)
  (hne : π ≠ σ) (V : ∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine M))
include E T oM hMσ hne V

/-- The points of the meridians within half the polygon on from `v l` are on the side
of `K (l + 1)` of the plane at right angles to `π` on the diameter through `v l`. -/
theorem merid_side (l : ℕ) (hoM : o'.onLine M') (hvM : (v l).onLine M') (m i : ℕ)
    (h₁ : l < m) (h₂ : m < l + 2 * 2 ^ k) (hi : i < 2 ^ k) :
    (merid (2 ^ k) K P S m i).sameSide (K (l + 1)) σ := by
  have := E.ho
  have hvm : (v m).sameSide (v (l + 1)) M' := by
    by_cases e : m = l + 1
    · subst e; exact same_side_rfl _ _ (E.off l 1 le_rfl (by omega) M' hoM hvM)
    · have := E.side l 1 (m - l) le_rfl (by omega) (by omega) M' hoM hvM
      rw [show l + (m - l) = m by omega] at this
      exact same_side_symm _ _ _ this
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp only [merid, ↓reduceIte]
    exact push_same_side oM hMσ hne (E.oK m) (E.oK (l + 1)) hvm
  · rw [merid_mid m i hi₀ hi]
    obtain ⟨hb, -, oF, R, -, -⟩ := T m i hi₀ hi
    have hm := E.G.2.2.1 m
    have hmM : ¬ (v m).onLine M' := by
      have := E.off l (m - l) (by omega) (by omega) M' hoM hvM
      rwa [show l + (m - l) = m by omega] at this
    have hf : (f m i).sameSide (v (l + 1)) M' := by
      have : (f m i).sameSide (v m) M' := by euclid_finish
      euclid_finish
    have h₃ := push_same_side oM hMσ hne oF (E.oK (l + 1)) hf
    have hF : ¬ (F m i).onLine M := fun h =>
      (by euclid_finish : ¬ (f m i).onLine M') (Space.over_on_line' π _ M' _ M ⟨oF, oM,
        h⟩)
    have hS : ¬ (S m i).onPlane σ := fun h => hF ((V _ _ R).mp h)
    have := (upright_side oM hMσ hne V R).mpr (Or.inr h₃)
    exact this.resolve_left hS

omit hne in
include RP hP in
/-- The points of the meridian through a vertex on the diameter are in the plane. -/
theorem merid_on (j : ℕ) (hoM : o'.onLine M') (hvM : (v j).onLine M') (i : ℕ)
    (hi : i ≤ 2 ^ k) : (merid (2 ^ k) K P S j i).onPlane σ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp only [merid, ↓reduceIte]
    exact Space.on_plane_of_in_plane _ M σ
      ⟨Space.over_on_line π _ M' _ M ⟨E.oK j, oM, hvM⟩, hMσ⟩
  obtain ⟨-, -, oA, R, -, -⟩ := col E T RP hP j i hi₀ hi
  obtain ⟨aM, -, -⟩ := foot_on E T RP hP j i hi₀ hi M' hoM hvM
  exact (V _ _ R).mpr (Space.over_on_line π _ M' _ M ⟨oA, oM, aM⟩)

end

/-- Points `x 0`, …, `x n` equally distant from `o`, `x b` at the angle `(b - a) θ` from
`x a`, the whole less than two right angles: the points after `x l` are on the side of
`x n` of the radius to it, those before on the side of `x 0`. -/
theorem ray_order (o : Point) (x : ℕ → Point) (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hn : (n : ℝ) * θ < ∟ + ∟)
    (hd : ∀ a b, a < b → b ≤ n → x a ≠ x b ∧ ∠ (x a):o:(x b) = ((b : ℝ) - a) * θ)
    (hr : ∀ a, a ≤ n → |(o─x a)| = |(o─x 0)|) (ho : x 0 ≠ o) (l : ℕ) (hl₁ : 0 < l)
    (hl₂ : l < n) (Ml : Line) (h₁ : o.onLine Ml) (h₂ : (x l).onLine Ml) :
    (∀ i, i ≤ n → i ≠ l → ¬ (x i).onLine Ml) ∧
    (∀ i, l < i → i < n → (x i).sameSide (x n) Ml) ∧
    (∀ i, 0 < i → i < l → (x i).sameSide (x 0) Ml) ∧ (x 0).opposingSides (x n) Ml := by
  have hO : ∀ a, a ≤ n → x a ≠ o := by
    intro a ha e
    have := hr a ha
    rw [e] at this
    have : |(o─o)| = 0 := zero_segment_onlyif o o rfl
    have : 0 < |(o─x 0)| := by
      have := size_segment_pos.mpr ho.symm; rwa [size_segment] at this
    linarith
  have hang : ∀ a b, a ≤ n → b ≤ n → a ≠ b → x a ≠ x b ∧ 0 < ∠ (x a):o:(x b) ∧
      ∠ (x a):o:(x b) < ∟ + ∟ := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨d, e⟩ := hd a b h hb
      have : (1 : ℝ) ≤ (b : ℝ) - a := by
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        linarith
      have : ((b : ℝ) - a) ≤ n := by
        have : (b : ℝ) ≤ n := by exact_mod_cast hb
        have : (0 : ℝ) ≤ a := by positivity
        linarith
      refine ⟨d, by rw [e]; nlinarith, by rw [e]; nlinarith⟩
    · obtain ⟨d, e⟩ := hd b a h ha
      have : (1 : ℝ) ≤ (a : ℝ) - b := by
        have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        linarith
      have : ((a : ℝ) - b) ≤ n := by
        have : (a : ℝ) ≤ n := by exact_mod_cast ha
        have : (0 : ℝ) ≤ b := by positivity
        linarith
      have s := angle_symm (x a) o (x b) ⟨hO a ha, (hO b hb).symm⟩
      refine ⟨d.symm, by rw [s, e]; nlinarith, by rw [s, e]; nlinarith⟩
  obtain ⟨γ, hγ⟩ := circle_from_points o (x 0) ho.symm
  have onγ : ∀ a, a ≤ n → (x a).onCircle γ := by
    intro a ha; have := hr a ha; euclid_finish
  have off : ∀ a b, a ≤ n → b ≤ n → a ≠ b → ∀ M : Line, o.onLine M → (x a).onLine M →
      ¬ (x b).onLine M := by
    intro a b ha hb hab M hoM haM hbM
    obtain ⟨d, -, hlt⟩ := hang a b ha hb hab
    have := circle_line_intersections o (x a) (x b) M γ
      ⟨hoM, haM, hbM, by euclid_finish, onγ a ha, onγ b hb, d⟩
    have := flat_angle_onlyif _ _ _ this
    linarith
  have hn0 : 0 < n := by omega
  obtain ⟨M0, hoM0, h0M0⟩ := line_from_points o (x 0) ho.symm
  obtain ⟨Mn, hoMn, hnMn⟩ := line_from_points o (x n) (hO n le_rfl).symm
  have angle_add : ∀ a b c, a < b → b < c → c ≤ n →
      ∠ (x a):o:(x c) = ∠ (x a):o:(x b) + ∠ (x b):o:(x c) := by
    intro a b c h₁ h₂ h₃
    rw [(hd a c (by omega) h₃).2, (hd a b h₁ (by omega)).2, (hd b c h₂ h₃).2]; ring
  have inside : ∀ a b c (A C : Line), a < b → b < c → c ≤ n → o.onLine A → (x a).onLine
      A →
      o.onLine C → (x c).onLine C → (x a).sameSide (x b) C ∧ (x c).sameSide (x b) A := by
    intro a b c A C h₁ h₂ h₃ hoA haA hoC hcC
    exact sum_angles_if o (x a) (x c) (x b) A C ⟨hoA, hoC, haA, hcC, (hO a (by
        omega)).symm,
      (hO c h₃).symm, off a b (by omega) (by omega) (by omega) A hoA haA,
      off c b h₃ (by omega) (by omega) C hoC hcC,
      fun e => off a c (by omega) h₃ (by omega) A hoA haA (e ▸ hcC), angle_add a b c h₁
          h₂ h₃⟩
  refine ⟨fun i hi hil => off l i hl₂.le hi (Ne.symm hil) Ml h₁ h₂, fun i hli hin => ?_,
    fun i hi hil => ?_, ?_⟩
  · exact same_side_symm _ _ _ (inside l i n Ml Mn hli hin le_rfl h₁ h₂ hoMn hnMn).2
  · exact same_side_symm _ _ _ (inside 0 i l M0 Ml hi hil hl₂.le hoM0 h0M0 h₁ h₂).1
  · obtain ⟨-, s₂⟩ := inside 0 l n M0 Mn hl₁ hl₂ le_rfl hoM0 h0M0 hoMn hnMn
    obtain ⟨X, hX⟩ := line_from_points (x 0) (x n) (hang 0 n (Nat.zero_le _) le_rfl (by
        omega)).1
    have hnM0 := off 0 n (Nat.zero_le _) le_rfl (by omega) M0 hoM0 h0M0
    obtain ⟨g, hg, hb⟩ := crossbar (x 0) o (x n) (x l) M0 Mn X Ml
      ⟨by euclid_finish, ⟨h₁, h₂, (hO l hl₂.le).symm⟩, same_side_symm _ _ _ s₂, by
        rw [(hd 0 l hl₁ hl₂.le).2, (hd 0 n hn0 le_rfl).2]
        have : (l : ℝ) < n := by exact_mod_cast hl₂
        push_cast; nlinarith⟩
    refine ⟨off l 0 hl₂.le (Nat.zero_le _) (by omega) Ml h₁ h₂,
      off l n hl₂.le le_rfl (by omega) Ml h₁ h₂, ?_⟩
    have := off l 0 hl₂.le (Nat.zero_le _) (by omega) Ml h₁ h₂
    have := off l n hl₂.le le_rfl (by omega) Ml h₁ h₂
    euclid_finish

/-- Triangles with three sides equal, the second a triangle: the first is a triangle too
[Prop. 1.20], and the angles are equal [Prop. 1.8]. -/
theorem sss_angle : ∀ (o p q o' p' q' : Point) (OP' PQ' QO' : Line),
    formTriangle o' p' q' OP' PQ' QO' ∧ |(o─p)| = |(o'─p')| ∧ |(o─q)| = |(o'─q')| ∧
    |(p─q)| = |(p'─q')| → ∠ p:o:q = ∠ p':o':q' := by
  rintro o p q o' p' q' OP' PQ' QO' ⟨T, e₁, e₂, e₃⟩
  have t₁ := Elements.Book1.proposition_20 o' p' q' OP' PQ' QO' T
  have t₂ := Elements.Book1.proposition_20 p' q' o' PQ' QO' OP' (by euclid_finish)
  have t₃ := Elements.Book1.proposition_20 q' o' p' QO' OP' PQ' (by euclid_finish)
  have hop : o ≠ p := fun e => by
    subst e
    have : |(o─o)| = 0 := zero_segment_onlyif o o rfl
    have : 0 < |(o'─p')| := by
      have := size_segment_pos.mpr (show o' ≠ p' by euclid_finish); rwa [size_segment]
          at this
    linarith
  have hoq : o ≠ q := fun e => by
    subst e
    have : |(o─o)| = 0 := zero_segment_onlyif o o rfl
    have : 0 < |(o'─q')| := by
      have := size_segment_pos.mpr (show o' ≠ q' by euclid_finish); rwa [size_segment]
          at this
    linarith
  have hpq : p ≠ q := fun e => by
    subst e
    have : |(p─p)| = 0 := zero_segment_onlyif p p rfl
    have : 0 < |(p'─q')| := by
      have := size_segment_pos.mpr (show p' ≠ q' by euclid_finish); rwa [size_segment]
          at this
    linarith
  have y₁ : |(q'─p')| = |(p'─q')| := by euclid_finish
  have y₂ : |(q'─o')| = |(o'─q')| := by euclid_finish
  have y₃ : |(p'─o')| = |(o'─p')| := by euclid_finish
  obtain ⟨OP, hOP⟩ := line_from_points o p hop
  have hq : ¬ q.onLine OP := by
    intro h
    rcases between_points o p q OP ⟨hop, hpq, hoq.symm, hOP.1, hOP.2, h⟩ with b | b | b
    · have : |(o─q)| = |(o─p)| + |(p─q)| := by euclid_finish
      have : |(q'─o')| = |(o'─q')| := by euclid_finish
      have : |(o'─p')| = |(p'─o')| := by euclid_finish
      linarith
    · have : |(p─q)| = |(p─o)| + |(o─q)| := by euclid_finish
      have : |(p─o)| = |(o─p)| := by euclid_finish
      have : |(p'─o')| = |(o'─p')| := by euclid_finish
      have : |(q'─o')| = |(o'─q')| := by euclid_finish
      linarith
    · have : |(o─p)| = |(o─q)| + |(q─p)| := by euclid_finish
      have : |(q─p)| = |(p─q)| := by euclid_finish
      have : |(q'─o')| = |(o'─q')| := by euclid_finish
      linarith
  obtain ⟨PQ, hPQ⟩ := line_from_points p q hpq
  obtain ⟨QO, hQO⟩ := line_from_points q o hoq.symm
  have := Elements.Book1.proposition_8 o p q o' p' q' OP PQ QO OP' PQ' QO'
    ⟨by euclid_finish, T, e₁, e₂, e₃⟩
  euclid_finish

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

/-- A meridian in its plane: the points at the angles `i θ` from the equator, as the
vertices of the equator they are turned up from [Prop. 1.8]. -/
theorem merid_pull (j : ℕ) {σ : Space.Plane} (oσ : o.onPlane σ)
    (hall : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S j i).onPlane σ) :
    ∃ (o₂ : Point) (x : ℕ → Point), σ.over o₂ o ∧
      (∀ a, a ≤ 2 ^ k → σ.over (x a) (merid (2 ^ k) K P S j a)) ∧
      (∀ a b, a < b → b ≤ 2 ^ k → x a ≠ x b ∧
        ∠ (x a):o₂:(x b) = ((b : ℝ) - a) * (∟ / 2 ^ k)) ∧
      (∀ a, a ≤ 2 ^ k → |(o₂─x a)| = |(o₂─x 0)|) ∧ x 0 ≠ o₂ := by
  have := E.ho
  obtain ⟨o₂, oo⟩ := Space.pull_point o σ oσ
  have H : ∀ a, ∃ y : Point, a ≤ 2 ^ k → σ.over y (merid (2 ^ k) K P S j a) := by
    intro a
    by_cases h : a ≤ 2 ^ k
    · obtain ⟨y, hy⟩ := Space.pull_point _ σ (hall a h)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨o₂, fun h' => absurd h' h⟩
  choose x hx using H
  have rad : ∀ a, a ≤ 2 ^ k → |(o₂─x a)| = |(o'─v (j + a))| := by
    intro a ha
    rw [← Space.over_dist σ o₂ (x a) o _ ⟨oo, hx a ha⟩, merid_radius E T RP hP j a ha]
  have rad0 : ∀ a, |(o'─v (j + a))| = |(o'─v 0)| := by
    intro a; have := E.G.2.2.1 (j + a); have := E.G.2.2.1 0; euclid_finish
  have hpos : 0 < |(o'─v 0)| := by
    have h0 := E.G.2.2.1 0
    have := size_segment_pos.mpr (show o' ≠ v 0 by euclid_finish)
    rwa [size_segment] at this
  refine ⟨o₂, x, oo, hx, fun a b hab hb => ?_, fun a ha => by rw [rad a ha, rad 0
    (Nat.zero_le _), rad0, rad0], fun e => by
      have := rad 0 (Nat.zero_le _); rw [e, rad0] at this
      have : |(o₂─o₂)| = 0 := zero_segment_onlyif o₂ o₂ rfl
      linarith⟩
  have ch : |(x a─x b)| = |(v (j + a)─v (j + b))| := by
    rw [← Space.over_dist σ (x a) (x b) _ _ ⟨hx a (by omega), hx b hb⟩,
      merid_dist E T RP hP j a b hab hb]
  obtain ⟨ang, dv⟩ := E.angle (j + a) (b - a) (by omega) (by omega)
  rw [show j + a + (b - a) = j + b by omega] at ang dv
  refine ⟨fun e => dv (by
    have : |(x a─x b)| = 0 := by rw [e]; exact zero_segment_onlyif _ _ rfl
    rw [this] at ch
    exact (by euclid_finish : v (j + a) = v (j + b))), ?_⟩
  have hvo : v (j + a) ≠ o' := by have := E.G.2.2.1 (j + a); euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o' (v (j + a)) hvo.symm
  have off := E.off (j + a) (b - a) (by omega) (by omega) M hoM hvM
  rw [show j + a + (b - a) = j + b by omega] at off
  obtain ⟨PQ, hPQ⟩ := line_from_points (v (j + a)) (v (j + b)) dv
  obtain ⟨QO, hQO⟩ := line_from_points (v (j + b)) o' (by euclid_finish)
  rw [sss_angle o₂ (x a) (x b) o' (v (j + a)) (v (j + b)) M PQ QO
    ⟨by euclid_finish, rad a (by omega), rad b hb, ch⟩, ang]
  push_cast [Nat.cast_sub hab.le]; ring

end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

/-- A plane `Λ` through the centre and the point `l` of the meridian through `v j`, not
through the pole: the points of the meridian above `l` are on the side of the pole, those
below on the side of the equator ([`ray_order`], in the plane of the meridian). -/
theorem lat_side (j l : ℕ) (hl₁ : 1 ≤ l) (hl₂ : l < 2 ^ k) {σ Λ : Space.Plane}
    (oσ : o.onPlane σ) (hall : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S j i).onPlane σ)
    (oΛ : o.onPlane Λ) (lΛ : (merid (2 ^ k) K P S j l).onPlane Λ) (PΛ : ¬ P.onPlane Λ) :
    (∀ i, l < i → i < 2 ^ k → (merid (2 ^ k) K P S j i).sameSide P Λ) ∧
    (∀ i, i < l → (merid (2 ^ k) K P S j i).sameSide (K j) Λ) ∧
    ¬ P.sameSide (K j) Λ ∧ ¬ (K j).onPlane Λ := by
  have hm0 : merid (2 ^ k) K P S j 0 = K j := by simp [merid]
  have hmn : merid (2 ^ k) K P S j (2 ^ k) = P := by simp [merid]
  obtain ⟨o₂, x, oo, ox, hd, hr, hx0⟩ := merid_pull E T RP hP j oσ hall
  have Pσ : P.onPlane σ := hmn ▸ hall (2 ^ k) le_rfl
  have hσΛ : σ ≠ Λ := fun e => PΛ (e ▸ Pσ)
  have hol : o ≠ merid (2 ^ k) K P S j l := by
    intro e
    have := merid_radius E T RP hP j l hl₂.le
    rw [← e, Space.dist_self] at this
    have h := E.G.2.2.1 (j + l)
    have := E.ho
    exact (by euclid_finish : o' ≠ v (j + l)) (by euclid_finish)
  obtain ⟨Ol, oOl, lOl⟩ := Space.line_from_points o _ hol
  have hOlσ := Space.line_in_plane o _ Ol σ ⟨hol, oOl, lOl, oσ, hall l hl₂.le⟩
  have hOlΛ := Space.line_in_plane o _ Ol Λ ⟨hol, oOl, lOl, oΛ, lΛ⟩
  obtain ⟨Ml, oMl⟩ := Space.pull_line Ol σ hOlσ
  have h₁ := Space.over_on_line' σ o₂ Ml o Ol ⟨oo, oMl, oOl⟩
  have h₂ := Space.over_on_line' σ (x l) Ml _ Ol ⟨ox l hl₂.le, oMl, lOl⟩
  have hθ : (0 : ℝ) < ∟ / 2 ^ k := E.θ_pos
  have hn : ((2 ^ k : ℕ) : ℝ) * (∟ / 2 ^ k) < ∟ + ∟ := by
    push_cast; rw [mul_div_cancel₀ _ (by positivity)]; linarith [E.right_pos]
  obtain ⟨off, after, before, opp⟩ := ray_order o₂ x (2 ^ k) (∟ / 2 ^ k) hθ hn hd hr hx0 l
    (by omega) hl₂ Ml h₁ h₂
  have Kj : ¬ (K j).onPlane Λ := by
    intro h
    have := on_section oMl hOlΛ hσΛ (hm0 ▸ hall 0 (Nat.zero_le _)) h
    rw [← hm0] at this
    exact off 0 (Nat.zero_le _) (by omega)
      (Space.over_on_line' σ (x 0) Ml _ Ol ⟨ox 0 (Nat.zero_le _), oMl, this⟩)
  refine ⟨fun i hli hin => ?_, fun i hil => ?_, fun h => ?_, Kj⟩
  · have := push_same_side oMl hOlΛ hσΛ (ox i hin.le) (ox (2 ^ k) le_rfl)
      (after i hli hin)
    rwa [hmn] at this
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hm0]; exact Space.same_side_refl _ Λ Kj
    · have := push_same_side oMl hOlΛ hσΛ (ox i (by omega)) (ox 0 (Nat.zero_le _))
        (before i hi hil)
      rwa [hm0] at this
  · rw [← hmn, ← hm0] at h
    exact opp.2.2 (same_side_symm _ _ _ (pull_same_side _ _ Ol _ _ Ml σ Λ
      ⟨ox (2 ^ k) le_rfl, ox 0 (Nat.zero_le _), oMl, hOlΛ, h⟩))

end

/-- A point within the sphere less than the distance of every point of a plane is on the
side of the centre. -/
theorem near_side {σ : Space.Plane} {o p : Space.Point} {s : ℝ}
    (hσ : ∀ z : Space.Point, z.onPlane σ → s < Space.dist o z) (hp : Space.dist o p ≤ s) :
    p ∈ halfSpace σ o := by
  have hpσ : ¬ p.onPlane σ := fun h => by have := hσ p h; linarith
  have hoσ : ¬ o.onPlane σ := fun h => by
    have := hσ o h; rw [Space.dist_self] at this; linarith [Space.dist_nonneg o p]
  by_contra h
  have hs : ¬ p.sameSide o σ := fun h' => h (Or.inr h')
  obtain ⟨z, zσ, hz⟩ := Space.cross_plane p o σ ⟨hpσ, hoσ, hs⟩
  have e := dist_between p z o hz
  have := hσ z zσ
  have := Space.dist_nonneg p z
  rw [Space.dist_symm p o, Space.dist_symm z o] at *
  linarith

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

/-- The plane at right angles to `π` on the diameter through `v j`. -/
theorem exists_meridian (E : Equator π o o' α k v L K) (j : ℕ) :
    ∃ (σ : Space.Plane) (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane σ ∧
      π ≠ σ ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔ q.onLine M)) ∧
      o'.onLine M' ∧ (v j).onLine M' := by
  have := E.ho
  have hj := E.G.2.2.1 j
  have hvo : v j ≠ o' := by euclid_finish
  obtain ⟨M', hoM', hvM'⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨M, oM⟩ := Space.push_line M' π
  obtain ⟨σ, hMσ, hne, V⟩ := upright_plane oM
  exact ⟨σ, M, M', oM, hMσ, hne, V, hoM', hvM'⟩

end

/-- A point has one foot on a plane [Prop. 11.13]. -/
theorem foot_unique {π : Space.Plane} {a f g : Space.Point} (R₁ : RightToPlane a f π)
    (R₂ : RightToPlane a g π) : f = g := by
  by_contra hfg
  have d₁ := above_dist R₁ R₂.1 (Ne.symm hfg)
  have d₂ := above_dist R₂ R₁.1 hfg
  have : Space.dist g f = Space.dist f g := Space.dist_symm _ _
  have : Space.dist f g = 0 := by
    rw [Space.dist_symm g a, Space.dist_symm f a] at *
    nlinarith [Space.dist_nonneg f g]
  exact hfg (Space.dist_zero f g this)

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

/-- The points of a meridian below the pole are off the axis. -/
theorem merid_off_axis (j i : ℕ) (hi : i < 2 ^ k) (X : Space.Line) (oX : o.onLine X)
    (PX : P.onLine X) : ¬ (merid (2 ^ k) K P S j i).onLine X := by
  have hPo : P ≠ o := fun e => RP.2.1 (e ▸ RP.1)
  intro h
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp only [merid, ↓reduceIte] at h
    have Kπ := Space.over_on_plane π _ _ (E.oK j)
    have hKo : K j ≠ o := fun e => by
      have e' := Space.over_inj π _ _ _ ⟨E.oK j, e ▸ E.oo⟩
      have := E.G.2.2.1 j; have := E.ho; exact (by euclid_finish : v j ≠ o') e'
    have hXπ := Space.line_in_plane (K j) o X π ⟨hKo, h, oX, Kπ, RP.1⟩
    exact RP.2.1 (Space.on_plane_of_in_plane P X π ⟨PX, hXπ⟩)
  · rw [merid_mid j i hi₀ hi] at h
    obtain ⟨hb, -, oF, R, -, -⟩ := T j i hi₀ hi
    have hSo : S j i ≠ o := fun e => R.2.1 (e ▸ RP.1)
    have R' := RightToPlane.of_on_line P o (S j i) X π ⟨RP, PX, oX, h, hSo⟩
    have := foot_unique R R'
    have e' := Space.over_inj π _ _ _ ⟨oF, this ▸ E.oo⟩
    have := E.ho
    exact (by euclid_finish : f j i ≠ o') e'

/-- The plane through the centre and the diagonal `ac` of the face between the latitudes
`i`, `i + 1`: `d` is on the side of the pole, `b` on the other. -/
theorem diag_side (j i : ℕ) (hi : i + 1 < 2 ^ k) {δ : Space.Plane} (oδ : o.onPlane δ)
    (Aδ : (merid (2 ^ k) K P S j i).onPlane δ)
    (Cδ : (merid (2 ^ k) K P S (j + 1) (i + 1)).onPlane δ) :
    ¬ P.onPlane δ ∧ (merid (2 ^ k) K P S j (i + 1)).sameSide P δ ∧
      (merid (2 ^ k) K P S (j + 1) i).sameSide (K (j + 1)) δ ∧
      ¬ P.sameSide (K (j + 1)) δ := by
  obtain ⟨σj, Mj, Mj', oMj, hMσj, hnej, Vj, hoMj', hvMj'⟩ := exists_meridian E j
  obtain ⟨σk, Mk, Mk', oMk, hMσk, hnek, Vk, hoMk', hvMk'⟩ := exists_meridian E (j + 1)
  have allj := merid_on E T RP hP oMj hMσj Vj j hoMj' hvMj'
  have allk := merid_on E T RP hP oMk hMσk Vk (j + 1) hoMk' hvMk'
  have oσj := Space.on_plane_of_in_plane o Mj σj
    ⟨Space.over_on_line π o' Mj' o Mj ⟨E.oo, oMj, hoMj'⟩, hMσj⟩
  have oσk := Space.on_plane_of_in_plane o Mk σk
    ⟨Space.over_on_line π o' Mk' o Mk ⟨E.oo, oMk, hoMk'⟩, hMσk⟩
  have hmn : ∀ j', merid (2 ^ k) K P S j' (2 ^ k) = P := by intro j'; simp [merid]
  have Pσj : P.onPlane σj := hmn j ▸ allj (2 ^ k) le_rfl
  have Cσj : ¬ (merid (2 ^ k) K P S (j + 1) (i + 1)).onPlane σj :=
    (Space.same_side_not_on _ _ σj (merid_side E T oMj hMσj hnej Vj j hoMj' hvMj' (j + 1)
      (i + 1) (by omega) (by have := Nat.one_le_two_pow (n := k); omega) hi)).1
  have hσδ : σj ≠ δ := fun e => Cσj (e ▸ Cδ)
  have hPo : P ≠ o := fun e => RP.2.1 (e ▸ RP.1)
  have Pδ : ¬ P.onPlane δ := by
    intro h
    obtain ⟨X, oX, PX⟩ := Space.line_from_points o P hPo.symm
    have hA := merid_off_axis E T RP hP j i (by omega) X oX PX
    exact hσδ (Space.plane_unique o P _ X σj δ ⟨hPo.symm, oX, PX, hA, oσj, Pσj,
      allj i (by omega), oδ, h, Aδ⟩)
  refine ⟨Pδ, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · have hA : merid (2 ^ k) K P S j 0 = K j := by simp [merid]
      rw [hA] at Aδ
      have KMj := Space.over_on_line π _ Mj' _ Mj ⟨E.oK j, oMj, hvMj'⟩
      have oMjs := Space.over_on_line π o' Mj' o Mj ⟨E.oo, oMj, hoMj'⟩
      have hKo : K j ≠ o := fun e => by
        have e' := Space.over_inj π _ _ _ ⟨E.oK j, e ▸ E.oo⟩
        have := E.G.2.2.1 j; have := E.ho; exact (by euclid_finish : v j ≠ o') e'
      have hMδ := Space.line_in_plane (K j) o Mj δ ⟨hKo, KMj, oMjs, Aδ, oδ⟩
      have hMπ := Space.over_line_in_plane π Mj' Mj oMj
      obtain ⟨-, -, -, -, sD, -⟩ := col E T RP hP j 1 le_rfl (by
        have := two_le E; omega)
      obtain ⟨M₂, oM₂⟩ := Space.pull_line Mj σj hMσj
      obtain ⟨d₂, od⟩ := Space.pull_point _ σj (allj 1 (by have := two_le E; omega))
      obtain ⟨p₂, op⟩ := Space.pull_point P σj Pσj
      have hσπ : σj ≠ π := hnej.symm
      have := pull_same_side _ P Mj d₂ p₂ M₂ σj π ⟨od, op, oM₂, hMπ, sD⟩
      exact push_same_side oM₂ hMδ hσδ od op this
    · exact (lat_side E T RP hP j i hi₀ (by omega) oσj allj oδ Aδ Pδ).1 (i + 1) (by
        omega) hi
  · obtain ⟨-, h₂, h₃, -⟩ := lat_side E T RP hP (j + 1) (i + 1) (by omega) hi oσk allk oδ
      Cδ Pδ
    exact ⟨h₂ i (by omega), h₃⟩

end

/-- A convex cell `X` with the pyramid `oabc` (its apex and base on `σ`), within the three
planes through `o` and the sides of the base: the lesser sphere, clear of `σ`, has in the
cell no more than the pyramid (`in_pyramid`), and the greater sphere, through `a`, `b`,
`c`, no less (`pyramid_sub`). -/
theorem cell_compare {σ δab δbc δca : Space.Plane} {o a b c : Space.Point}
    {a' b' c' : Point} {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b)
    (oc : σ.over c' c) (T : formTriangle a' b' c' AB BC CA) (ho : ¬ o.onPlane σ)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab)
    (cab : ¬ c.onPlane δab) (obc : o.onPlane δbc) (bbc : b.onPlane δbc)
    (cbc : c.onPlane δbc) (abc : ¬ a.onPlane δbc) (oca : o.onPlane δca)
    (cca : c.onPlane δca) (aca : a.onPlane δca) (bca : ¬ b.onPlane δca)
    {r s : ℝ} (ha : Space.dist o a = r) (hb : Space.dist o b = r) (hc : Space.dist o c =
        r)
    (clear : ∀ z : Space.Point, z.onPlane σ → s < Space.dist o z) (X : Set Space.Point)
    (hX : ∀ u w y, u ∈ X → w ∈ X → Space.between u y w → y ∈ X) (Xo : o ∈ X)
    (Xa : a ∈ X) (Xb : b ∈ X) (Xc : c ∈ X)
    (Xin : X ⊆ halfSpace δab c ∩ halfSpace δbc a ∩ halfSpace δca b) :
    volumeOf (sphere o s ∩ X) ≤ Space.volume a b c o ∧
      Space.volume a b c o ≤ volumeOf (sphere o r ∩ X) := by
  have V := volume_pyramid a' b' c' AB BC CA a b c o σ T oa ob oc ho
  have hR : Bounded (triangle a' b' c' AB BC CA) := bounded_triangle a' b' c' AB BC CA T
  have hB := sbounded_coneOver hR o σ
  constructor
  · rw [← V]
    apply volume_mono _ _ hB
    rintro p ⟨hp, hpX⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := Xin hpX
    exact in_pyramid oa ob oc T ho oab aab bab cab obc bbc cbc abc oca cca aca bca h₁ h₂
        h₃
      (near_side clear hp)
  · rw [← V]
    apply volume_mono _ _ ((sbounded_sphere o r).mono Set.inter_subset_left)
    intro p hp
    refine ⟨pyramid_sub oa ob oc T (sphere o r) (fun u w y hu hw h => sphere_between hu
        hw h)
      (by show Space.dist o o ≤ r; rw [Space.dist_self]; rw [← ha]; exact
        Space.dist_nonneg _ _)
      (by show Space.dist o a ≤ r; rw [ha]) (by show Space.dist o b ≤ r; rw [hb])
      (by show Space.dist o c ≤ r; rw [hc]) hp,
      pyramid_sub oa ob oc T X hX Xo Xa Xb Xc hp⟩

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

/-- The half-spaces `b 0`, …, `b (l - 1)` of the planes `δ 0`, …, `δ (l - 1)`, together.
    -/
def cutPre (δ : ℕ → Space.Plane) (b : ℕ → Space.Point) : ℕ → Set Space.Point
  | 0 => Set.univ
  | l + 1 => cutPre δ b l ∩ halfSpace (δ l) (b l)

/-- C.N. 2, cutting continually: a solid cut by the planes `δ 0`, `δ 1`, …, each time the
part on the side of `b l` cut again, is the parts on the side of `a l` and the last part
together (`volume_cut`). -/
theorem peel (X : Set Space.Point) (hX : SBounded X) (δ : ℕ → Space.Plane)
    (a b : ℕ → Space.Point)
    (h : ∀ l, ¬ (a l).onPlane (δ l) ∧ ¬ (b l).onPlane (δ l) ∧ ¬ (a l).sameSide (b l) (δ
      l))
    (m : ℕ) : volumeOf X = sumTo (fun l =>
      volumeOf (X ∩ cutPre δ b l ∩ halfSpace (δ l) (a l))) m + volumeOf (X ∩ cutPre δ b
          m) := by
  induction m with
  | zero => simp [cutPre, sumTo]
  | succ m ih =>
    rw [ih]
    simp only [sumTo]
    have := volume_cut (X ∩ cutPre δ b m) (δ m) (a m) (b m)
      (hX.mono Set.inter_subset_left) (h m).1 (h m).2.1 (h m).2.2
    simp only [cutPre, ← Set.inter_assoc] at this ⊢
    linarith

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

theorem Equator.v_mod (E : Equator π o o' α k v L K) (i : ℕ) :
    v (i % (gonN k + 3)) = v i := periodic_mod E.G.1 i

theorem Equator.K_period (E : Equator π o o' α k v L K) (j : ℕ) :
    K (j + (gonN k + 3)) = K j := by
  have h := E.oK (j + (gonN k + 3))
  rw [E.G.1 j] at h
  exact Space.over_unique π _ _ _ ⟨h, E.oK j⟩

/-- The turned points, chosen once round the equator. -/
theorem Equator.exists_turned_periodic (E : Equator π o o' α k v L K) (P : Space.Point)
    (hP : ¬ P.onPlane π) : ∃ (f : ℕ → ℕ → Point) (F S : ℕ → ℕ → Space.Point),
      Turned π o' v P (2 ^ k) f F S ∧ ∀ j i, S (j + (gonN k + 3)) i = S j i := by
  obtain ⟨f, F, S, T⟩ := E.exists_turned P hP
  set N := gonN k + 3
  refine ⟨fun j i => f (j % N) i, fun j i => F (j % N) i, fun j i => S (j % N) i,
    fun j i h₁ h₂ => ?_, fun j i => by simp⟩
  have e₁ : v (j % N) = v j := E.v_mod j
  have e₂ : v (j % N + i) = v (j + i) := by
    rw [← E.v_mod (j % N + i), ← E.v_mod (j + i), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have := T (j % N) i h₁ h₂
  rw [e₁, e₂] at this
  exact this

end

/-- Three points of a plane, the third off every straight line through the other two: a
triangle of System E's plane. -/
theorem pull_tri {σ : Space.Plane} {a b c : Space.Point} (aσ : a.onPlane σ)
    (bσ : b.onPlane σ) (cσ : c.onPlane σ) (hab : a ≠ b)
    (hc : ∀ X : Space.Line, a.onLine X → b.onLine X → ¬ c.onLine X) :
    ∃ (a' b' c' : Point) (AB BC CA : Line), σ.over a' a ∧ σ.over b' b ∧ σ.over c' c ∧
      formTriangle a' b' c' AB BC CA := by
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨c', oc⟩ := Space.pull_point c σ cσ
  obtain ⟨X, aX, bX⟩ := Space.line_from_points a b hab
  have hca : c ≠ a := fun e => hc X aX bX (e ▸ aX)
  have hcb : c ≠ b := fun e => hc X aX bX (e ▸ bX)
  have h₁ : a' ≠ b' := fun e => hab (Space.over_unique σ a' a b ⟨oa, e ▸ ob⟩)
  have h₂ : b' ≠ c' := fun e => hcb (Space.over_unique σ b' b c ⟨ob, e ▸ oc⟩).symm
  have h₃ : c' ≠ a' := fun e => hca (Space.over_unique σ c' c a ⟨oc, e ▸ oa⟩)
  obtain ⟨AB, hAB⟩ := line_from_points a' b' h₁
  obtain ⟨BC, hBC⟩ := line_from_points b' c' h₂
  obtain ⟨CA, hCA⟩ := line_from_points c' a' h₃
  obtain ⟨Y, oY⟩ := Space.push_line AB σ
  have hcAB : ¬ c'.onLine AB := fun h => hc Y (Space.over_on_line σ a' AB a Y ⟨oa, oY,
      hAB.1⟩)
    (Space.over_on_line σ b' AB b Y ⟨ob, oY, hAB.2⟩) (Space.over_on_line σ c' AB c Y
      ⟨oc, oY, h⟩)
  exact ⟨a', b', c', AB, BC, CA, oa, ob, oc, by euclid_finish⟩

/-- Convex solids: those having the straight lines joining their points. -/
def SConvex (X : Set Space.Point) : Prop :=
  ∀ u w y, u ∈ X → w ∈ X → Space.between u y w → y ∈ X

theorem SConvex.inter {X Y : Set Space.Point} (hX : SConvex X) (hY : SConvex Y) :
    SConvex (X ∩ Y) := fun u w y hu hw h => ⟨hX u w y hu.1 hw.1 h, hY u w y hu.2 hw.2 h⟩

theorem sconvex_halfSpace (δ : Space.Plane) (x : Space.Point) : SConvex (halfSpace δ x) :=
  fun _ _ _ hu hw h => halfSpace_between hu hw h

theorem sconvex_cutPre (δ : ℕ → Space.Plane) (b : ℕ → Space.Point) (l : ℕ) :
    SConvex (cutPre δ b l) := by
  induction l with
  | zero => exact fun _ _ _ _ _ _ => trivial
  | succ l ih => exact ih.inter (sconvex_halfSpace _ _)

/-- A solid made of straight lines from `o`: with a point, it has the line from `o`
produced beyond it. -/
def SCone (o : Space.Point) (X : Set Space.Point) : Prop :=
  ∀ x w, x ∈ X → Space.between o x w → w ∈ X

theorem SCone.inter {o : Space.Point} {X Y : Set Space.Point} (hX : SCone o X)
    (hY : SCone o Y) : SCone o (X ∩ Y) :=
  fun x w hx h => ⟨hX x w hx.1 h, hY x w hx.2 h⟩

theorem scone_halfSpace {o : Space.Point} {δ : Space.Plane} (hoδ : o.onPlane δ)
    (x : Space.Point) : SCone o (halfSpace δ x) :=
  fun _ _ hy h => (ray_halfSpace hoδ h).mp hy

theorem scone_cutPre {o : Space.Point} {δ : ℕ → Space.Plane} (hoδ : ∀ l, o.onPlane (δ l))
    (b : ℕ → Space.Point) (l : ℕ) : SCone o (cutPre δ b l) := by
  induction l with
  | zero => exact fun _ _ _ _ => trivial
  | succ l ih => exact ih.inter (scone_halfSpace (hoδ l) _)

/-- In a cell made of straight lines from `o`, the greater sphere has more than the
pyramid: beyond the face, the pyramid on it with the apex `w` where the line from `o`
through a point of `ab` meets the sphere. -/
theorem cell_strict {σ δab : Space.Plane} {o a b c : Space.Point}
    {a' b' c' : Point} {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b)
    (oc : σ.over c' c) (T : formTriangle a' b' c' AB BC CA) (ho : ¬ o.onPlane σ)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab) {r : ℝ}
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (hc : Space.dist o c = r)
    (X : Set Space.Point) (hX : SConvex X) (hXc : SCone o X) (Xo : o ∈ X)
    (Xa : a ∈ X) (Xb : b ∈ X) (Xc : c ∈ X) :
    Space.volume a b c o < volumeOf (sphere o r ∩ X) := by
  have aσ := Space.over_on_plane σ a' a oa
  have bσ := Space.over_on_plane σ b' b ob
  have cσ := Space.over_on_plane σ c' c oc
  have hab : a ≠ b := fun e => (by euclid_finish : a' ≠ b') (Space.over_inj σ a' b' a
    ⟨oa, e ▸ ob⟩)
  -- `w`, where the line from `o` through a point `x` of `ab` meets the sphere
  obtain ⟨o₂, oo⟩ := Space.pull_point o δab oab
  obtain ⟨a₂, oa₂⟩ := Space.pull_point a δab aab
  obtain ⟨b₂, ob₂⟩ := Space.pull_point b δab bab
  have hoa : o ≠ a := fun e => ho (e ▸ aσ)
  have ho₂a₂ : o₂ ≠ a₂ := fun e => hoa (Space.over_unique δab o₂ o a ⟨oo, e ▸ oa₂⟩)
  have ha₂b₂ : a₂ ≠ b₂ := fun e => hab (Space.over_unique δab a₂ a b ⟨oa₂, e ▸ ob₂⟩)
  obtain ⟨γ, hγ⟩ := circle_from_points o₂ a₂ ho₂a₂
  have hb₂ : b₂.onCircle γ := by
    have : |(o₂─b₂)| = |(o₂─a₂)| := by
      rw [← Space.over_dist δab o₂ b₂ o b ⟨oo, ob₂⟩, ← Space.over_dist δab o₂ a₂ o a
          ⟨oo, oa₂⟩,
        ha, hb]
    euclid_finish
  obtain ⟨AB₂, hAB₂⟩ := line_from_points a₂ b₂ ha₂b₂
  obtain ⟨x₂, hx₂⟩ := exists_point_between_points_on_line AB₂ a₂ b₂ ⟨hAB₂.1, hAB₂.2,
      ha₂b₂⟩
  obtain ⟨x, ox⟩ := Space.push_point x₂ δab
  have hx : Space.between a x b := Space.over_between δab a₂ x₂ b₂ a x b ⟨oa₂, ox, ob₂,
      hx₂.2⟩
  have xσ := Space.between_on_plane a x b σ ⟨hx, aσ, bσ⟩
  have hxo : x₂ ≠ o₂ := by
    intro e
    have : o = x := Space.over_unique δab x₂ o x ⟨e ▸ oo, ox⟩
    exact ho (this ▸ xσ)
  have xin : x₂.insideCircle γ := circle_points_between a₂ b₂ x₂ γ
    ⟨by euclid_finish, by euclid_finish, hx₂.2⟩
  obtain ⟨OX, hOX⟩ := line_from_points x₂ o₂ hxo
  obtain ⟨w₂, hw₂, -, hbw⟩ := intersection_circle_line_extending_points γ OX x₂ o₂
    ⟨xin, hOX.1, hOX.2, hxo⟩
  obtain ⟨w, ow⟩ := Space.push_point w₂ δab
  have hbw' : Space.between o x w := Space.over_between δab o₂ x₂ w₂ o x w
    ⟨oo, ox, ow, (by euclid_finish : between o₂ x₂ w₂)⟩
  have hw : Space.dist o w = r := by
    rw [Space.over_dist δab o₂ w₂ o w ⟨oo, ow⟩, ← ha, Space.over_dist δab o₂ a₂ o a ⟨oo,
        oa₂⟩]
    euclid_finish
  have wσ : ¬ w.onPlane σ := by
    intro h
    have hxw : x ≠ w := (Space.between_symm o x w hbw').2.2.2.1
    obtain ⟨XW, xXW, wXW⟩ := Space.line_from_points x w hxw
    have := Space.between_on_line_2 w x o XW ⟨(Space.between_symm o x w hbw').1, wXW, xXW⟩
    exact ho (Space.on_plane_of_in_plane o XW σ ⟨this, Space.line_in_plane x w XW σ
      ⟨hxw, xXW, wXW, xσ, h⟩⟩)
  have opp : ¬ o.sameSide w σ := Space.between_opposite o x w σ ⟨hbw', xσ, ho⟩
  have V := volume_pyramid a' b' c' AB BC CA a b c o σ T oa ob oc ho
  have Vw := volume_pyramid a' b' c' AB BC CA a b c w σ T oa ob oc wσ
  have pos : 0 < Space.volume a b c w := by
    obtain ⟨L₁, aL, bL⟩ := Space.line_from_points a b hab
    have hLσ := Space.line_in_plane a b L₁ σ ⟨hab, aL, bL, aσ, bσ⟩
    have cL : ¬ c.onLine L₁ := by
      intro h
      obtain ⟨L₂, oL⟩ := Space.pull_line L₁ σ hLσ
      have := Space.over_on_line' σ a' L₂ a L₁ ⟨oa, oL, aL⟩
      have := Space.over_on_line' σ b' L₂ b L₁ ⟨ob, oL, bL⟩
      have := Space.over_on_line' σ c' L₂ c L₁ ⟨oc, oL, h⟩
      exact (by euclid_finish : ¬ c'.onLine L₂) this
    exact Space.volume_pos a b c w L₁ σ ⟨hab, aL, bL, cL, aσ, bσ, cσ, wσ⟩
  have hR : Bounded (triangle a' b' c' AB BC CA) := bounded_triangle a' b' c' AB BC CA T
  have conv_s : SConvex (sphere o r) := fun u w y hu hw h => sphere_between hu hw h
  have so : o ∈ sphere o r := by
    show Space.dist o o ≤ r; rw [Space.dist_self, ← ha]; exact Space.dist_nonneg _ _
  have sa : a ∈ sphere o r := by show Space.dist o a ≤ r; rw [ha]
  have sb : b ∈ sphere o r := by show Space.dist o b ≤ r; rw [hb]
  have sc : c ∈ sphere o r := by show Space.dist o c ≤ r; rw [hc]
  have sw : w ∈ sphere o r := by show Space.dist o w ≤ r; rw [hw]
  have Xw : w ∈ X := hXc x w (hX a b x Xa Xb hx) hbw'
  have cut := volume_cut (sphere o r ∩ X) σ o w ((sbounded_sphere o r).mono
    Set.inter_subset_left) ho wσ opp
  have p₁ : volumeOf (coneOver o σ (triangle a' b' c' AB BC CA)) ≤
      volumeOf (sphere o r ∩ X ∩ halfSpace σ o) := by
    apply volume_mono _ _ (((sbounded_sphere o r).mono Set.inter_subset_left).mono
      Set.inter_subset_left)
    intro p hp
    exact ⟨⟨pyramid_sub oa ob oc T _ conv_s so sa sb sc hp,
      pyramid_sub oa ob oc T X hX Xo Xa Xb Xc hp⟩,
      pyramid_sub oa ob oc T _ (fun u w y hu hw h => halfSpace_between hu hw h)
        (Or.inr (Space.same_side_refl o σ ho)) (Or.inl aσ) (Or.inl bσ) (Or.inl cσ) hp⟩
  have p₂ : volumeOf (coneOver w σ (triangle a' b' c' AB BC CA)) ≤
      volumeOf (sphere o r ∩ X ∩ halfSpace σ w) := by
    apply volume_mono _ _ (((sbounded_sphere o r).mono Set.inter_subset_left).mono
      Set.inter_subset_left)
    intro p hp
    exact ⟨⟨pyramid_sub oa ob oc T _ conv_s sw sa sb sc hp,
      pyramid_sub oa ob oc T X hX Xw Xa Xb Xc hp⟩,
      pyramid_sub oa ob oc T _ (fun u w y hu hw h => halfSpace_between hu hw h)
        (Or.inr (Space.same_side_refl w σ wσ)) (Or.inl aσ) (Or.inl bσ) (Or.inl cσ) hp⟩
  rw [V] at p₁
  rw [Vw] at p₂
  linarith

/-- The cell of a face `abcd` (in the plane `σ`, clear of the sphere of radius `s`), cut
by the plane `δ` through the centre and the diagonal `ac`: the lesser sphere has in it no
more than the pyramids on `abc`, `acd`, the greater sphere (through the angles) no less
(`cell_compare`, twice). The planes through `o` and the sides: `β` of `ab`, `τ₂` of `bc`,
`γ` of `cd`, `τ₁` of `da`. -/
theorem quad_cells {σ β τ₂ γ τ₁ δ : Space.Plane} {o a b c d : Space.Point} {r s : ℝ}
    (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ) (dσ : d.onPlane σ)
    (hs : 0 < s) (clear : ∀ z : Space.Point, z.onPlane σ → s < Space.dist o z)
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (hc : Space.dist o c = r)
    (hd : Space.dist o d = r) (hab : a ≠ b) (hac : a ≠ c)
    (oβ : o.onPlane β) (aβ : a.onPlane β) (bβ : b.onPlane β) (cβ : ¬ c.onPlane β)
    (oτ₂ : o.onPlane τ₂) (bτ₂ : b.onPlane τ₂) (cτ₂ : c.onPlane τ₂) (aτ₂ : ¬ a.onPlane τ₂)
    (oγ : o.onPlane γ) (cγ : c.onPlane γ) (dγ : d.onPlane γ) (aγ : ¬ a.onPlane γ)
    (oτ₁ : o.onPlane τ₁) (dτ₁ : d.onPlane τ₁) (aτ₁ : a.onPlane τ₁) (cτ₁ : ¬ c.onPlane τ₁)
    (oδ : o.onPlane δ) (aδ : a.onPlane δ) (cδ : c.onPlane δ) (bδ : ¬ b.onPlane δ)
    (dδ : ¬ d.onPlane δ) (hbd : ¬ b.sameSide d δ)
    (Y : Set Space.Point) (hY : SConvex Y) (hYc : SCone o Y) (Yo : o ∈ Y) (Ya : a ∈ Y)
      (Yb : b ∈ Y)
    (Yc : c ∈ Y) (Yd : d ∈ Y)
    (Yin : Y ⊆ halfSpace β c ∩ halfSpace τ₂ a ∩ halfSpace γ a ∩ halfSpace τ₁ c) :
    (∀ X : Set Space.Point, SBounded X →
      volumeOf (X ∩ Y) = volumeOf (X ∩ Y ∩ halfSpace δ b) + volumeOf (X ∩ Y ∩ halfSpace
          δ d))
    ∧ (volumeOf (sphere o s ∩ (Y ∩ halfSpace δ b)) ≤ Space.volume a b c o ∧
        Space.volume a b c o < volumeOf (sphere o r ∩ (Y ∩ halfSpace δ b))) ∧
      (volumeOf (sphere o s ∩ (Y ∩ halfSpace δ d)) ≤ Space.volume a c d o ∧
        Space.volume a c d o < volumeOf (sphere o r ∩ (Y ∩ halfSpace δ d))) := by
  have ho : ¬ o.onPlane σ := fun h => by
    have := clear o h; rw [Space.dist_self] at this; linarith
  have lineIn := fun (x y : Space.Point) (ρ : Space.Plane) (hxy : x ≠ y)
      (hx : x.onPlane ρ) (hy : y.onPlane ρ) (z : Space.Point) (hz : ¬ z.onPlane ρ) (X :
        Space.Line)
      (xX : x.onLine X) (yX : y.onLine X) (zX : z.onLine X) =>
    hz (Space.on_plane_of_in_plane z X ρ ⟨zX, Space.line_in_plane x y X ρ ⟨hxy, xX, yX,
        hx, hy⟩⟩)
  have Hb : b ∈ halfSpace δ b := Or.inr (Space.same_side_refl b δ bδ)
  have Hd : d ∈ halfSpace δ d := Or.inr (Space.same_side_refl d δ dδ)
  refine ⟨fun X hX => volume_cut (X ∩ Y) δ b d (hX.mono Set.inter_subset_left) bδ dδ hbd,
    ?_, ?_⟩
  · obtain ⟨a', b', c', AB, BC, CA, oa, ob, oc, T⟩ :=
      pull_tri aσ bσ cσ hab (fun X aX bX cX => lineIn a b β hab aβ bβ c cβ X aX bX cX)
    refine ⟨?_, cell_strict oa ob oc T ho oβ aβ bβ ha hb hc (Y ∩ halfSpace δ b)
      (hY.inter (sconvex_halfSpace δ b)) (hYc.inter (scone_halfSpace oδ b)) ⟨Yo, Or.inl
        oδ⟩
      ⟨Ya, Or.inl aδ⟩ ⟨Yb, Hb⟩ ⟨Yc, Or.inl cδ⟩⟩
    exact (cell_compare oa ob oc T ho oβ aβ bβ cβ oτ₂ bτ₂ cτ₂ aτ₂ oδ cδ aδ bδ ha hb hc
        clear
      (Y ∩ halfSpace δ b) (hY.inter (sconvex_halfSpace δ b)) ⟨Yo, Or.inl oδ⟩ ⟨Ya, Or.inl
        aδ⟩
      ⟨Yb, Hb⟩ ⟨Yc, Or.inl cδ⟩ (fun p hp => by
        obtain ⟨⟨⟨h₁, h₂⟩, -⟩, -⟩ := Yin hp.1
        exact ⟨⟨h₁, h₂⟩, hp.2⟩)).1
  · obtain ⟨a', c', d', AC, CD, DA, oa, oc, od, T⟩ :=
      pull_tri aσ cσ dσ hac (fun X aX cX dX => lineIn a c δ hac aδ cδ d dδ X aX cX dX)
    refine ⟨?_, cell_strict oa oc od T ho oδ aδ cδ ha hc hd (Y ∩ halfSpace δ d)
      (hY.inter (sconvex_halfSpace δ d)) (hYc.inter (scone_halfSpace oδ d)) ⟨Yo, Or.inl
        oδ⟩
      ⟨Ya, Or.inl aδ⟩ ⟨Yc, Or.inl cδ⟩ ⟨Yd, Hd⟩⟩
    exact (cell_compare oa oc od T ho oδ aδ cδ dδ oγ cγ dγ aγ oτ₁ dτ₁ aτ₁ cτ₁ ha hc hd
        clear
      (Y ∩ halfSpace δ d) (hY.inter (sconvex_halfSpace δ d)) ⟨Yo, Or.inl oδ⟩ ⟨Ya, Or.inl
        aδ⟩
      ⟨Yc, Or.inl cδ⟩ ⟨Yd, Hd⟩ (fun p hp => by
        obtain ⟨⟨⟨-, -⟩, h₃⟩, h₄⟩ := Yin hp.1
        exact ⟨⟨hp.2, h₃⟩, h₄⟩)).1

theorem sumTo_mono {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sumTo]
    linarith

/-- `peel`, the planes cutting only `m` times. -/
theorem peel' (X : Set Space.Point) (hX : SBounded X) (δ : ℕ → Space.Plane)
    (a b : ℕ → Space.Point) (m : ℕ)
    (h : ∀ l, l < m →
      ¬ (a l).onPlane (δ l) ∧ ¬ (b l).onPlane (δ l) ∧ ¬ (a l).sameSide (b l) (δ l)) :
    volumeOf X = sumTo (fun l =>
      volumeOf (X ∩ cutPre δ b l ∩ halfSpace (δ l) (a l))) m + volumeOf (X ∩ cutPre δ b
          m) := by
  induction m with
  | zero => simp [cutPre, sumTo]
  | succ m ih =>
    rw [ih (fun l hl => h l (by omega))]
    simp only [sumTo]
    have := volume_cut (X ∩ cutPre δ b m) (δ m) (a m) (b m)
      (hX.mono Set.inter_subset_left) (h m (by omega)).1 (h m (by omega)).2.1
      (h m (by omega)).2.2
    simp only [cutPre, ← Set.inter_assoc] at this ⊢
    linarith

theorem mem_cutPre {δ : ℕ → Space.Plane} {b : ℕ → Space.Point} {x : Space.Point} {q : ℕ}
    (h : ∀ l, l < q → x ∈ halfSpace (δ l) (b l)) : x ∈ cutPre δ b q := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨ih (fun l hl => h l (by omega)), h q (by omega)⟩

theorem cutPre_sub {δ : ℕ → Space.Plane} {b : ℕ → Space.Point} {q l : ℕ} (hl : l < q) :
    cutPre δ b q ⊆ halfSpace (δ l) (b l) := by
  induction q with
  | zero => omega
  | succ q ih =>
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | rfl
    · exact ih h hx.1
    · exact hx.2

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
include E T RP hP

/-- The planes of the latitudes between the meridians through `v c`, `v (c + 1)`, in the
planes `τ₁`, `τ₂` of the meridians: the points above the latitude `l` are on the side of
the pole, those below on the side of the equator. -/
theorem lat_planes (c : ℕ) {τ₁ τ₂ : Space.Plane} (oτ₁ : o.onPlane τ₁)
    (all₁ : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S c i).onPlane τ₁) (oτ₂ : o.onPlane τ₂)
    (all₂ : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S (c + 1) i).onPlane τ₂)
    (side₁ : ∀ i, i < 2 ^ k → (merid (2 ^ k) K P S (c + 1) i).sameSide (K (c + 1)) τ₁)
    (l : ℕ) (hl₁ : 1 ≤ l) (hl₂ : l < 2 ^ k) {Λ : Space.Plane} (oΛ : o.onPlane Λ)
    (aΛ : (merid (2 ^ k) K P S c l).onPlane Λ)
    (bΛ : (merid (2 ^ k) K P S (c + 1) l).onPlane Λ) :
    ¬ P.onPlane Λ ∧ ¬ (K c).onPlane Λ ∧ ¬ (K c).sameSide P Λ ∧
    (∀ j', j' = c ∨ j' = c + 1 → ∀ i, i ≤ 2 ^ k →
      (l ≤ i → merid (2 ^ k) K P S j' i ∈ halfSpace Λ P) ∧
      (i ≤ l → merid (2 ^ k) K P S j' i ∈ halfSpace Λ (K c)) ∧
      (i ≠ l → ¬ (merid (2 ^ k) K P S j' i).onPlane Λ)) := by
  have hmn : ∀ j', merid (2 ^ k) K P S j' (2 ^ k) = P := by intro j'; simp [merid]
  have hm0 : ∀ j', merid (2 ^ k) K P S j' 0 = K j' := by intro j'; simp [merid]
  have hPo : P ≠ o := fun e => RP.2.1 (e ▸ RP.1)
  have Pτ₁ : P.onPlane τ₁ := hmn c ▸ all₁ (2 ^ k) le_rfl
  have PΛ : ¬ P.onPlane Λ := by
    intro h
    obtain ⟨X, oX, PX⟩ := Space.line_from_points o P hPo.symm
    have hA := merid_off_axis E T RP hP c l hl₂ X oX PX
    have : τ₁ = Λ := Space.plane_unique o P _ X τ₁ Λ ⟨hPo.symm, oX, PX, hA, oτ₁, Pτ₁,
      all₁ l hl₂.le, oΛ, h, aΛ⟩
    exact (Space.same_side_not_on _ _ τ₁ (side₁ l hl₂)).1 (this ▸ bΛ)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := lat_side E T RP hP c l hl₁ hl₂ oτ₁ all₁ oΛ aΛ PΛ
  obtain ⟨b₁, b₂, b₃, b₄⟩ := lat_side E T RP hP (c + 1) l hl₁ hl₂ oτ₂ all₂ oΛ bΛ PΛ
  have KK : (K c).sameSide (K (c + 1)) Λ := Space.same_side_two (K c) P (K (c + 1)) Λ
    ⟨a₄, PΛ, b₄, fun h => a₃ (Space.same_side_symm _ _ Λ h), b₃⟩
  refine ⟨PΛ, a₄, fun h => a₃ (Space.same_side_symm _ _ Λ h), ?_⟩
  rintro j' (rfl | rfl) i hi
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases eq_or_lt_of_le h with rfl | h'
      · exact Or.inl aΛ
      rcases eq_or_lt_of_le hi with rfl | h''
      · rw [hmn]; exact Or.inr (Space.same_side_refl P Λ PΛ)
      · exact Or.inr (a₁ i h' h'')
    · rcases eq_or_lt_of_le h with rfl | h'
      · exact Or.inl aΛ
      · exact Or.inr (a₂ i h')
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact (Space.same_side_not_on _ _ Λ (a₂ i h')).1
      · rcases eq_or_lt_of_le hi with rfl | h''
        · rw [hmn]; exact PΛ
        · exact (Space.same_side_not_on _ _ Λ (a₁ i h' h'')).1
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases eq_or_lt_of_le h with rfl | h'
      · exact Or.inl bΛ
      rcases eq_or_lt_of_le hi with rfl | h''
      · rw [hmn]; exact Or.inr (Space.same_side_refl P Λ PΛ)
      · exact Or.inr (b₁ i h' h'')
    · rcases eq_or_lt_of_le h with rfl | h'
      · exact Or.inl bΛ
      · exact Or.inr (Space.same_side_trans _ (K (c + 1)) (K c) Λ
          ⟨b₂ i h', Space.same_side_symm _ _ Λ KK⟩)
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact (Space.same_side_not_on _ _ Λ (b₂ i h')).1
      · rcases eq_or_lt_of_le hi with rfl | h''
        · rw [hmn]; exact PΛ
        · exact (Space.same_side_not_on _ _ Λ (b₁ i h' h'')).1

/-- The pyramids of the column between the meridians through `v c`, `v (c + 1)`: on the
faces of four sides `abc`, `acd`, and at the top on `ab` and the pole. -/
noncomputable def colVol (n : ℕ) (K : ℕ → Space.Point) (P : Space.Point)
    (S : ℕ → ℕ → Space.Point) (o : Space.Point) (c : ℕ) : ℝ :=
  sumTo (fun q => Space.volume (merid n K P S c q) (merid n K P S (c + 1) q)
      (merid n K P S (c + 1) (q + 1)) o +
    Space.volume (merid n K P S c q) (merid n K P S (c + 1) (q + 1))
      (merid n K P S c (q + 1)) o) (n - 1) +
  Space.volume (merid n K P S c (n - 1)) (merid n K P S (c + 1) (n - 1)) P o

/-- A column cut by the planes of the latitudes and of the diagonals: the lesser sphere
has in it no more than the pyramids on its faces, the greater no less. -/
theorem column_cells (c : ℕ) {τ₁ τ₂ : Space.Plane} (oτ₁ : o.onPlane τ₁)
    (all₁ : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S c i).onPlane τ₁) (oτ₂ : o.onPlane τ₂)
    (all₂ : ∀ i, i ≤ 2 ^ k → (merid (2 ^ k) K P S (c + 1) i).onPlane τ₂)
    (side₁ : ∀ i, i < 2 ^ k → (merid (2 ^ k) K P S (c + 1) i).sameSide (K (c + 1)) τ₁)
    (side₂ : ∀ i, i < 2 ^ k → (merid (2 ^ k) K P S c i).sameSide (K c) τ₂)
    (W : Set Space.Point) (hW : SConvex W) (hWc : SCone o W) (Wo : o ∈ W)
    (Wv : ∀ j', j' = c ∨ j' = c + 1 → ∀ i, i ≤ 2 ^ k → merid (2 ^ k) K P S j' i ∈ W)
    (Wπ : W ⊆ halfSpace π P) (W₁ : W ⊆ halfSpace τ₁ (K (c + 1)))
    (W₂ : W ⊆ halfSpace τ₂ (K c)) {s : ℝ} (hs₀ : 0 < s)
    (hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) :
    volumeOf (sphere o s ∩ W) ≤ colVol (2 ^ k) K P S o c ∧
      colVol (2 ^ k) K P S o c < volumeOf (sphere o |(o'─v 0)| ∩ W) := by
  have h2 := two_le E
  set n := 2 ^ k with hn
  set M := merid n K P S with hM
  set R := |(o'─v 0)| with hR
  have hmn : ∀ j', M j' n = P := by
    intro j'; simp only [M, merid, show n ≠ 0 by omega, ↓reduceIte]
  have hm0 : ∀ j', M j' 0 = K j' := by intro j'; simp [M, merid]
  have rad : ∀ j' i, i ≤ n → Space.dist o (M j' i) = R := by
    intro j' i h
    rw [merid_radius E T RP hP j' i h]
    have := E.G.2.2.1 (j' + i); have := E.G.2.2.1 0; have := E.ho; euclid_finish
  -- the planes of the latitudes and of the diagonals
  have hL : ∀ l, ∃ Λ : Space.Plane, o.onPlane Λ ∧ (M c l).onPlane Λ ∧
      (M (c + 1) l).onPlane Λ := fun l => Space.plane_from_points o _ _
  choose Lf hLo hLa hLb using hL
  have LP := fun l (h₁ : 1 ≤ l) (h₂ : l < n) =>
    lat_planes E T RP hP c oτ₁ all₁ oτ₂ all₂ side₁ l h₁ h₂ (hLo l) (hLa l) (hLb l)
  have hD : ∀ q, ∃ δ : Space.Plane, o.onPlane δ ∧ (M c q).onPlane δ ∧
      (M (c + 1) (q + 1)).onPlane δ := fun q => Space.plane_from_points o _ _
  choose Df hDo hDa hDc using hD
  have clear : ∀ (σ : Space.Plane), (∀ p : Space.Point, p.onPlane σ → R * R -
      |(v 0─v 1)| * |(v 0─v 1)| / 2 < Space.dist o p * Space.dist o p) →
      ∀ z : Space.Point, z.onPlane σ → s < Space.dist o z := by
    intro σ h z hz
    have := h z hz
    nlinarith [Space.dist_nonneg o z]
  -- the cells of the rows
  set Y := fun q => W ∩ cutPre (fun l => Lf (l + 1)) (fun _ => P) q ∩ halfSpace (Lf (q +
      1)) (K c)
    with hY
  set Yt := W ∩ cutPre (fun l => Lf (l + 1)) (fun _ => P) (n - 1) with hYt
  have row : ∀ q, q + 1 < n →
      (∀ X : Set Space.Point, SBounded X →
        volumeOf (X ∩ Y q) = volumeOf (X ∩ Y q ∩ halfSpace (Df q) (M (c + 1) q)) +
          volumeOf (X ∩ Y q ∩ halfSpace (Df q) (M c (q + 1)))) ∧
      (volumeOf (sphere o s ∩ (Y q ∩ halfSpace (Df q) (M (c + 1) q))) ≤
          Space.volume (M c q) (M (c + 1) q) (M (c + 1) (q + 1)) o ∧
        Space.volume (M c q) (M (c + 1) q) (M (c + 1) (q + 1)) o <
          volumeOf (sphere o R ∩ (Y q ∩ halfSpace (Df q) (M (c + 1) q)))) ∧
      (volumeOf (sphere o s ∩ (Y q ∩ halfSpace (Df q) (M c (q + 1)))) ≤
          Space.volume (M c q) (M (c + 1) (q + 1)) (M c (q + 1)) o ∧
        Space.volume (M c q) (M (c + 1) (q + 1)) (M c (q + 1)) o <
          volumeOf (sphere o R ∩ (Y q ∩ halfSpace (Df q) (M c (q + 1))))) := by
    intro q hq
    obtain ⟨σf, aσ, bσ, cσ, dσ, bound⟩ := quad_face E T RP hP c q hq
    have memY : ∀ j', j' = c ∨ j' = c + 1 → ∀ i, q ≤ i → i ≤ q + 1 → M j' i ∈ Y q := by
      intro j' hj' i hi₁ hi₂
      refine ⟨⟨Wv j' hj' i (by omega), mem_cutPre (fun l hl => ?_)⟩,
        ((LP (q + 1) (by omega) hq).2.2.2 j' hj' i (by omega)).2.1 hi₂⟩
      exact ((LP (l + 1) (by omega) (by omega)).2.2.2 j' hj' i (by omega)).1 (by omega)
    have Yo : o ∈ Y q := ⟨⟨Wo, mem_cutPre (fun l _ => Or.inl (hLo (l + 1)))⟩,
      Or.inl (hLo (q + 1))⟩
    have notOn := fun (j' : ℕ) (hj' : j' = c ∨ j' = c + 1) (l i : ℕ) (hl₁ : 1 ≤ l)
        (hl₂ : l < n) (hi : i ≤ n) (h : i ≠ l) =>
      ((LP l hl₁ hl₂).2.2.2 j' hj' i hi).2.2 h
    have strictS := fun {x y : Space.Point} {δ : Space.Plane} (hx : x ∈ halfSpace δ y)
        (hn : ¬ x.onPlane δ) => (hx.resolve_left hn : x.sameSide y δ)
    obtain ⟨Pδ, sD, sB, PK⟩ := diag_side E T RP hP c q hq (hDo q) (hDa q) (hDc q)
    have hab : M c q ≠ M (c + 1) q := fun e =>
      (Space.same_side_not_on _ _ τ₁ (side₁ q (by omega))).1 (e ▸ all₁ q (by omega))
    have hac : M c q ≠ M (c + 1) (q + 1) := fun e =>
      (Space.same_side_not_on _ _ τ₁ (side₁ (q + 1) hq)).1 (e ▸ all₁ q (by omega))
    -- the plane through the centre and `ab`: the equator, or a latitude
    obtain ⟨β, oβ, aβ, bβ, cβ, Yβ⟩ : ∃ β : Space.Plane, o.onPlane β ∧ (M c q).onPlane β ∧
        (M (c + 1) q).onPlane β ∧ ¬ (M (c + 1) (q + 1)).onPlane β ∧
        Y q ⊆ halfSpace β (M (c + 1) (q + 1)) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq₀
      · obtain ⟨-, -, -, -, sC, -⟩ := col E T RP hP (c + 1) 1 le_rfl (by omega)
        refine ⟨π, RP.1, by rw [hm0]; exact Space.over_on_plane π _ _ (E.oK c),
          by rw [hm0]; exact Space.over_on_plane π _ _ (E.oK (c + 1)),
          (Space.same_side_not_on _ _ π sC).1, fun p hp => ?_⟩
        have := Wπ hp.1.1
        rwa [halfSpace_congr (Space.same_side_symm _ _ π sC)] at this
      · have hC := (LP q hq₀ (by omega)).2.2.2 (c + 1) (Or.inr rfl) (q + 1) hq.le
        have Cn := hC.2.2 (by omega)
        refine ⟨Lf q, hLo q, hLa q, hLb q, Cn, fun p hp => ?_⟩
        have h₁ : p ∈ halfSpace (Lf q) P := by
          have := cutPre_sub (δ := fun l => Lf (l + 1)) (b := fun _ => P) (l := q - 1)
            (by omega) hp.1.2
          rwa [show q - 1 + 1 = q by omega] at this
        rwa [halfSpace_congr (Space.same_side_symm _ _ _ (strictS (hC.1 (by omega))
            Cn))] at h₁
    have aτ₂ := (Space.same_side_not_on _ _ τ₂ (side₂ q (by omega))).1
    have cτ₁ := (Space.same_side_not_on _ _ τ₁ (side₁ (q + 1) hq)).1
    have hA := (LP (q + 1) (by omega) hq).2.2.2 c (Or.inl rfl) q (by omega)
    have aγ := hA.2.2 (by omega)
    have sA : (M c q).sameSide (K c) (Lf (q + 1)) := strictS (hA.2.1 (by omega)) aγ
    have hbd : ¬ (M (c + 1) q).sameSide (M c (q + 1)) (Df q) := fun h =>
      PK (Space.same_side_trans P (M (c + 1) q) (K (c + 1)) (Df q)
        ⟨Space.same_side_trans P (M c (q + 1)) (M (c + 1) q) (Df q)
          ⟨Space.same_side_symm _ _ _ sD, Space.same_side_symm _ _ _ h⟩, sB⟩)
    exact quad_cells aσ bσ cσ dσ hs₀ (clear σf bound) (rad c q (by omega))
      (rad (c + 1) q (by omega)) (rad (c + 1) (q + 1) hq.le) (rad c (q + 1) hq.le) hab hac
      oβ aβ bβ cβ oτ₂ (all₂ q (by omega)) (all₂ (q + 1) hq.le) aτ₂
      (hLo (q + 1)) (hLb (q + 1)) (hLa (q + 1)) aγ
      oτ₁ (all₁ (q + 1) hq.le) (all₁ q (by omega)) cτ₁
      (hDo q) (hDa q) (hDc q) (Space.same_side_not_on _ _ _ sB).1
      (Space.same_side_not_on _ _ _ sD).1 hbd
      (Y q) ((hW.inter (sconvex_cutPre _ _ q)).inter (sconvex_halfSpace _ _))
      ((hWc.inter (scone_cutPre (fun l => hLo (l + 1)) _ q)).inter
        (scone_halfSpace (hLo (q + 1)) _)) Yo
      (memY c (Or.inl rfl) q le_rfl (by omega)) (memY (c + 1) (Or.inr rfl) q le_rfl (by
        omega))
      (memY (c + 1) (Or.inr rfl) (q + 1) (by omega) le_rfl)
      (memY c (Or.inl rfl) (q + 1) (by omega) le_rfl)
      (fun p hp => ⟨⟨⟨Yβ hp, by
          have := W₂ hp.1.1
          rwa [halfSpace_congr (Space.same_side_symm _ _ _ (side₂ q (by omega)))] at
              this⟩,
        by have := hp.2; rwa [← halfSpace_congr sA] at this⟩, by
          have := W₁ hp.1.1
          rwa [halfSpace_congr (Space.same_side_symm _ _ _ (side₁ (q + 1) hq))] at this⟩)
  have top : volumeOf (sphere o s ∩ Yt) ≤ Space.volume (M c (n - 1)) (M (c + 1) (n - 1))
      P o ∧
      Space.volume (M c (n - 1)) (M (c + 1) (n - 1)) P o < volumeOf (sphere o R ∩ Yt) :=
          by
    obtain ⟨σf, aσ, bσ, pσ, bound⟩ := top_face E T RP hP c
    have LPt := LP (n - 1) (by omega) (by omega)
    have PL := LPt.1
    have hab : M c (n - 1) ≠ M (c + 1) (n - 1) := fun e =>
      (Space.same_side_not_on _ _ τ₁ (side₁ (n - 1) (by omega))).1
        (e ▸ all₁ (n - 1) (by omega))
    obtain ⟨a', b', p', AB, BP, PA, oa, ob, op, Tr⟩ := pull_tri aσ bσ pσ hab
      (fun X aX bX pX => PL (Space.on_plane_of_in_plane P X _ ⟨pX, Space.line_in_plane _
        _ X _
        ⟨hab, aX, bX, hLa (n - 1), hLb (n - 1)⟩⟩))
    have ho : ¬ o.onPlane σf := fun h => by
      have := clear σf bound o h; rw [Space.dist_self] at this; linarith
    have Pτ₂ : P.onPlane τ₂ := hmn (c + 1) ▸ all₂ n le_rfl
    have Pτ₁ : P.onPlane τ₁ := hmn c ▸ all₁ n le_rfl
    have memYt : ∀ j', j' = c ∨ j' = c + 1 → ∀ i, n - 1 ≤ i → i ≤ n → M j' i ∈ Yt := by
      intro j' hj' i hi₁ hi₂
      refine ⟨Wv j' hj' i hi₂, mem_cutPre (fun l hl => ?_)⟩
      exact ((LP (l + 1) (by omega) (by omega)).2.2.2 j' hj' i hi₂).1 (by omega)
    refine ⟨?_, cell_strict oa ob op Tr ho (hLo (n - 1)) (hLa (n - 1)) (hLb (n - 1))
      (rad c (n - 1) (by omega)) (rad (c + 1) (n - 1) (by omega))
      (by rw [← hmn c]; exact rad c n le_rfl) Yt (hW.inter (sconvex_cutPre _ _ _))
      (hWc.inter (scone_cutPre (fun l => hLo (l + 1)) _ _))
      ⟨Wo, mem_cutPre (fun l _ => Or.inl (hLo (l + 1)))⟩
      (memYt c (Or.inl rfl) (n - 1) le_rfl (by omega))
      (memYt (c + 1) (Or.inr rfl) (n - 1) le_rfl (by omega))
      (hmn c ▸ memYt c (Or.inl rfl) n (by omega) le_rfl)⟩
    exact (cell_compare oa ob op Tr ho (hLo (n - 1)) (hLa (n - 1)) (hLb (n - 1)) PL
      oτ₂ (all₂ (n - 1) (by omega)) Pτ₂ (Space.same_side_not_on _ _ τ₂ (side₂ (n - 1)
        (by omega))).1 oτ₁ Pτ₁ (all₁ (n - 1) (by omega))
      (Space.same_side_not_on _ _ τ₁ (side₁ (n - 1) (by omega))).1
      (rad c (n - 1) (by omega)) (rad (c + 1) (n - 1) (by omega))
      (by rw [← hmn c]; exact rad c n le_rfl) (clear σf bound) Yt
      (hW.inter (sconvex_cutPre _ _ _)) ⟨Wo, mem_cutPre (fun l _ => Or.inl (hLo (l + 1)))⟩
      (memYt c (Or.inl rfl) (n - 1) le_rfl (by omega))
      (memYt (c + 1) (Or.inr rfl) (n - 1) le_rfl (by omega))
      (hmn c ▸ memYt c (Or.inl rfl) n (by omega) le_rfl)
      (fun p hp => ⟨⟨by
          have := cutPre_sub (δ := fun l => Lf (l + 1)) (b := fun _ => P) (l := n - 2)
            (by omega) hp.2
          rwa [show n - 2 + 1 = n - 1 by omega] at this, by
          have := W₂ hp.1
          rwa [halfSpace_congr (Space.same_side_symm _ _ _ (side₂ (n - 1) (by omega)))]
            at this⟩, by
          have := W₁ hp.1
          rwa [halfSpace_congr (Space.same_side_symm _ _ _ (side₁ (n - 1) (by omega)))]
            at this⟩)).1
  have dec : ∀ X : Set Space.Point, SBounded X → volumeOf (X ∩ W) =
      sumTo (fun l => volumeOf (X ∩ (Y l ∩ halfSpace (Df l) (M (c + 1) l))) +
        volumeOf (X ∩ (Y l ∩ halfSpace (Df l) (M c (l + 1))))) (n - 1) +
      volumeOf (X ∩ Yt) := by
    intro X hX
    rw [peel' (X ∩ W) (hX.mono Set.inter_subset_left) (fun l => Lf (l + 1)) (fun _ => K c)
      (fun _ => P) (n - 1) (fun l hl => by
        obtain ⟨h₁, h₂, h₃, -⟩ := LP (l + 1) (by omega) (by omega)
        exact ⟨h₂, h₁, h₃⟩)]
    congr 1
    · apply sumTo_congr
      intro l hl
      have e : X ∩ W ∩ cutPre (fun l => Lf (l + 1)) (fun _ => P) l ∩
          halfSpace (Lf (l + 1)) (K c) = X ∩ Y l := by
        simp only [Y, Set.inter_assoc]
      rw [e, (row l (by omega)).1 X hX]
      simp only [Set.inter_assoc]
    · simp only [Yt, Set.inter_assoc]
  constructor
  · rw [dec _ (sbounded_sphere o s)]
    unfold colVol
    exact add_le_add (sumTo_mono (fun q hq => add_le_add (row q (by omega)).2.1.1
      (row q (by omega)).2.2.1)) top.1
  · rw [dec _ (sbounded_sphere o R)]
    unfold colVol
    exact add_lt_add_of_le_of_lt (sumTo_mono (fun q hq => add_le_add
      (row q (by omega)).2.1.2.le (row q (by omega)).2.2.2.le)) top.2


end

theorem sumTo_split (f : ℕ → ℝ) (a b : ℕ) :
    sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumTo]
  | succ b ih => rw [← Nat.add_assoc]; simp only [sumTo, ih]; ring

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

/-- The planes of the meridians: one for each diameter of the equator, at right angles
to `π` on it. -/
theorem meridian_planes (E : Equator π o o' α k v L K) :
    ∃ Mp : ℕ → Space.Plane, (∀ c, Mp (c + 2 * 2 ^ k) = Mp c) ∧
      ∀ c, ∃ (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane (Mp c) ∧
        π ≠ Mp c ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane (Mp c) ↔
          q.onLine M)) ∧ o'.onLine M' ∧ (v c).onLine M' ∧ (v (c + 2 * 2 ^ k)).onLine M'
              := by
  have H : ∀ j, ∃ (σ : Space.Plane) (M : Space.Line) (M' : Line), π.overLine M' M ∧
      M.inPlane σ ∧ π ≠ σ ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane σ ↔
        q.onLine M)) ∧ o'.onLine M' ∧ (v j).onLine M' := exists_meridian E
  choose σ M M' oM hMσ hne V hoM hvM using H
  set N := 2 * 2 ^ k
  have hN : 0 < N := by positivity
  have on : ∀ j q, (v (j + N * q)).onLine (M' j) := by
    intro j q
    induction q with
    | zero => simpa using hvM j
    | succ q ih =>
      have := (E.antipode (j + N * q) (M' j) (hoM j) ih).1
      rwa [show j + N * q + N = j + N * (q + 1) by ring] at this
  refine ⟨fun c => σ (c % N), fun c => by simp, fun c => ⟨M (c % N), M' (c % N), oM _,
    hMσ _, hne _, V _, hoM _, ?_, ?_⟩⟩
  · have := on (c % N) (c / N); rwa [Nat.mod_add_div] at this
  · have := on (c % N) (c / N + 1)
    rwa [show c % N + N * (c / N + 1) = c + N by
      rw [Nat.mul_add, mul_one, ← Nat.add_assoc, Nat.mod_add_div]] at this

end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
  (hS : ∀ j i, S (j + (gonN k + 3)) i = S j i)
  {Mp : ℕ → Space.Plane} (hMp : ∀ c, Mp (c + 2 * 2 ^ k) = Mp c)
  (DM : ∀ c, ∃ (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane (Mp c) ∧
    π ≠ Mp c ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane (Mp c) ↔
      q.onLine M)) ∧ o'.onLine M' ∧ (v c).onLine M' ∧ (v (c + 2 * 2 ^ k)).onLine M')

include E hS in
theorem merid_period (c i : ℕ) :
    merid (2 ^ k) K P S (c + 4 * 2 ^ k) i = merid (2 ^ k) K P S c i := by
  rw [← gonN_add]
  unfold merid
  rw [E.K_period, hS]

include E T RP hP DM in
/-- The meridian through `v c` is in its plane, and so is the opposite one. -/
theorem merid_in_plane (c i : ℕ) (hi : i ≤ 2 ^ k) :
    (merid (2 ^ k) K P S c i).onPlane (Mp c) ∧
      (merid (2 ^ k) K P S (c + 2 * 2 ^ k) i).onPlane (Mp c) := by
  obtain ⟨M, M', oM, hMσ, hne, V, hoM, hv, hv'⟩ := DM c
  exact ⟨merid_on E T RP hP oM hMσ V c hoM hv i hi,
    merid_on E T RP hP oM hMσ V (c + 2 * 2 ^ k) hoM hv' i hi⟩

include E T DM in
/-- The meridians within half the polygon after `v l` are on the side of `K (l + 1)` of
the plane through `v l`. -/
theorem merid_after (l m i : ℕ) (h₁ : l < m) (h₂ : m < l + 2 * 2 ^ k) (hi : i < 2 ^ k) :
    (merid (2 ^ k) K P S m i).sameSide (K (l + 1)) (Mp l) := by
  obtain ⟨M, M', oM, hMσ, hne, V, hoM, hv, -⟩ := DM l
  exact merid_side E T oM hMσ hne V l hoM hv m i h₁ h₂ hi

include E T hS hMp DM in
/-- The meridian through `v c` is on the side of `K c` of the plane through `v (c + 1)`.
-/
theorem merid_before (c i : ℕ) (hi : i < 2 ^ k) :
    (merid (2 ^ k) K P S c i).sameSide (K c) (Mp (c + 1)) := by
  have e := hMp (c + 1)
  have h₁ := merid_after E T DM (c + 1 + 2 * 2 ^ k) (c + 4 * 2 ^ k) i (by omega)
    (by omega) hi
  have h₂ := merid_after E T DM (c + 1 + 2 * 2 ^ k) (c + 4 * 2 ^ k) 0 (by omega)
    (by omega) (by positivity)
  rw [merid_period E hS, e] at h₁
  rw [merid_period E hS, e] at h₂
  have hK : merid (2 ^ k) K P S c 0 = K c := by simp [merid]
  rw [hK] at h₂
  exact Space.same_side_trans _ _ _ _ ⟨h₁, Space.same_side_symm _ _ _ h₂⟩

end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
  (hS : ∀ j i, S (j + (gonN k + 3)) i = S j i)
  {Mp : ℕ → Space.Plane} (hMp : ∀ c, Mp (c + 2 * 2 ^ k) = Mp c)
  (DM : ∀ c, ∃ (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane (Mp c) ∧
    π ≠ Mp c ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane (Mp c) ↔
      q.onLine M)) ∧ o'.onLine M' ∧ (v c).onLine M' ∧ (v (c + 2 * 2 ^ k)).onLine M')

include E DM in
theorem centre_in (c : ℕ) : o.onPlane (Mp c) := by
  obtain ⟨M, M', oM, hMσ, -, -, hoM, -, -⟩ := DM c
  exact Space.on_plane_of_in_plane o M _ ⟨Space.over_on_line π o' M' o M ⟨E.oo, oM,
      hoM⟩, hMσ⟩

include E T RP hP in
theorem merid_upper (j i : ℕ) (hi : i ≤ 2 ^ k) :
    merid (2 ^ k) K P S j i ∈ halfSpace π P := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp only [merid, ↓reduceIte]
    exact Or.inl (Space.over_on_plane π _ _ (E.oK j))
  · exact Or.inr (col E T RP hP j i hi₀ hi).2.2.2.2.1

include E T RP hP DM in
theorem vert_after (l j i : ℕ) (h₁ : l ≤ j) (h₂ : j ≤ l + 2 * 2 ^ k) (hi : i ≤ 2 ^ k) :
    merid (2 ^ k) K P S j i ∈ halfSpace (Mp l) (K (l + 1)) := by
  rcases eq_or_lt_of_le hi with rfl | hi'
  · have : merid (2 ^ k) K P S j (2 ^ k) = merid (2 ^ k) K P S l (2 ^ k) := by
      simp only [merid, show 2 ^ k ≠ 0 by positivity, ↓reduceIte]
    rw [this]; exact Or.inl (merid_in_plane E T RP hP DM l (2 ^ k) le_rfl).1
  rcases eq_or_lt_of_le h₁ with rfl | h₁'
  · exact Or.inl (merid_in_plane E T RP hP DM _ i hi).1
  rcases eq_or_lt_of_le h₂ with rfl | h₂'
  · exact Or.inl (merid_in_plane E T RP hP DM l i hi).2
  · exact Or.inr (merid_after E T DM l j i h₁' h₂' hi')

include E T RP hP hS hMp DM in
theorem vert_before (c i : ℕ) (hi : i ≤ 2 ^ k) :
    merid (2 ^ k) K P S c i ∈ halfSpace (Mp (c + 1)) (K c) := by
  rcases eq_or_lt_of_le hi with rfl | hi'
  · have : merid (2 ^ k) K P S c (2 ^ k) = merid (2 ^ k) K P S (c + 1) (2 ^ k) := by
      simp only [merid, show 2 ^ k ≠ 0 by positivity, ↓reduceIte]
    rw [this]; exact Or.inl (merid_in_plane E T RP hP DM (c + 1) (2 ^ k) le_rfl).1
  · exact Or.inr (merid_before E T hS hMp DM c i hi')

include E DM in
/-- The vertices on either side of `v (a + 1)` are on opposite sides of its plane. -/
theorem K_opposite (a : ℕ) : ¬ (K a).sameSide (K (a + 2)) (Mp (a + 1)) := by
  obtain ⟨M, M', oM, hMσ, hne, V, hoM, hv, -⟩ := DM (a + 1)
  intro h
  have h' := pull_same_side (K a) (K (a + 2)) M (v a) (v (a + 2)) M' π (Mp (a + 1))
    ⟨E.oK a, E.oK (a + 2), oM, hMσ, h⟩
  have := E.ho
  have hy := E.G.2.2.1 (a + 1)
  have hyo : v (a + 1) ≠ o' := by euclid_finish
  have ch := E.G.chord E.ho a
  have θ : ∠ (v (a + 1)):o':(v a) < ∟ + ∟ ∧ ∠ (v (a + 1)):o':(v (a + 2)) < ∟ + ∟ := by
    have g₁ := E.G.2.2.2.2.2 a
    have g₂ := E.G.2.2.2.2.2 (a + 1)
    have hx : v a ≠ o' := by have := E.G.2.2.1 a; euclid_finish
    rw [angle_symm (v (a + 1)) o' (v a) ⟨hyo, hx.symm⟩, g₁, g₂]
    have := E.hθ; constructor <;> linarith [E.right_pos]
  have op := chord_sides o' (v (a + 1)) (v a) (v (a + 2)) α M'
    ⟨E.ho, hy, E.G.2.2.1 _, E.G.2.2.1 _, ⟨hoM, hv, hyo.symm⟩, ch, E.G.ne_two a,
      (E.G.2.2.2.1 a).2.2, (E.G.2.2.2.1 (a + 1)).2.2.symm, θ.1, θ.2⟩
  exact op.2.2 h'

include E T RP hP hS hMp DM in
/-- Half the hemisphere, from the plane through `v b0` round to it again, cut by the
planes of the meridians between: the lesser sphere has in it no more than the pyramids of
the columns, the greater no less (`column_cells`). -/
theorem half_cells (b0 : ℕ) {s : ℝ} (hs₀ : 0 < s)
    (hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) :
    volumeOf (sphere o s ∩ (halfSpace π P ∩ halfSpace (Mp b0) (K (b0 + 1)))) ≤
        sumTo (fun l => colVol (2 ^ k) K P S o (b0 + l)) (2 * 2 ^ k) ∧
      sumTo (fun l => colVol (2 ^ k) K P S o (b0 + l)) (2 * 2 ^ k) <
        volumeOf (sphere o |(o'─v 0)| ∩
          (halfSpace π P ∩ halfSpace (Mp b0) (K (b0 + 1)))) := by
  have h2 := two_le E
  set n := 2 ^ k with hn
  set M := merid n K P S with hM
  set Z := halfSpace π P ∩ halfSpace (Mp b0) (K (b0 + 1)) with hZ
  set δ' : ℕ → Space.Plane := fun l => Mp (b0 + l + 1)
  set b' : ℕ → Space.Point := fun l => K (b0 + l + 2)
  have hZc : SConvex Z := (sconvex_halfSpace _ _).inter (sconvex_halfSpace _ _)
  -- the vertices of the column `b0 + l`
  have vZ : ∀ l j' i, l < 2 * n → (j' = b0 + l ∨ j' = b0 + l + 1) → i ≤ n → M j' i ∈ Z :=
    fun l j' i hl hj' hi => ⟨merid_upper E T RP hP j' i hi,
      vert_after E T RP hP DM b0 j' i (by omega) (by omega) hi⟩
  have vPre : ∀ l j' i, l < 2 * n → (j' = b0 + l ∨ j' = b0 + l + 1) → i ≤ n →
      M j' i ∈ cutPre δ' b' l := by
    intro l j' i hl hj' hi
    refine mem_cutPre (fun l' hl' => ?_)
    have := vert_after E T RP hP DM (b0 + l' + 1) j' i (by omega) (by omega) hi
    simpa [δ', b', show b0 + l' + 1 + 1 = b0 + l' + 2 by omega] using this
  have oZ : o ∈ Z := ⟨Or.inl RP.1, Or.inl (centre_in E DM b0)⟩
  have oPre : ∀ l, o ∈ cutPre δ' b' l := fun l =>
    mem_cutPre (fun l' _ => Or.inl (centre_in E DM _))
  have sub₁ : ∀ l, l < 2 * n → Z ∩ cutPre δ' b' l ⊆ halfSpace (Mp (b0 + l)) (K (b0 + l +
      1)) := by
    intro l hl p hp
    rcases Nat.eq_zero_or_pos l with rfl | hl₀
    · simpa using hp.1.2
    · have := cutPre_sub (δ := δ') (b := b') (l := l - 1) (by omega) hp.2
      simpa [δ', b', show b0 + (l - 1) + 1 = b0 + l by omega,
        show b0 + (l - 1) + 2 = b0 + l + 1 by omega] using this
  have hZcone : SCone o Z :=
    (scone_halfSpace RP.1 _).inter (scone_halfSpace (centre_in E DM b0) _)
  have preCone : ∀ l, SCone o (cutPre δ' b' l) :=
    scone_cutPre (fun l => centre_in E DM _) _
  have apply := fun (l : ℕ) (hl : l < 2 * n) (W : Set Space.Point) (hW : SConvex W)
      (hWc : SCone o W) (Wo : o ∈ W)
      (Wv : ∀ j', j' = b0 + l ∨ j' = b0 + l + 1 → ∀ i, i ≤ n → M j' i ∈ W)
      (WZ : W ⊆ Z ∩ cutPre δ' b' l) (W₂ : W ⊆ halfSpace (Mp (b0 + l + 1)) (K (b0 + l))) =>
    column_cells E T RP hP (b0 + l) (centre_in E DM _)
      (fun i hi => (merid_in_plane E T RP hP DM _ i hi).1) (centre_in E DM _)
      (fun i hi => (merid_in_plane E T RP hP DM _ i hi).1)
      (fun i hi => merid_after E T DM _ _ i (by omega) (by omega) hi)
      (fun i hi => merid_before E T hS hMp DM _ i hi) W hW hWc Wo Wv
      (fun p hp => (WZ hp).1.1) (fun p hp => sub₁ l hl (WZ hp)) W₂ hs₀ hs
  set Wm := fun l => Z ∩ cutPre δ' b' l ∩ halfSpace (Mp (b0 + l + 1)) (K (b0 + l))
  set Wl := Z ∩ cutPre δ' b' (2 * n - 1)
  have mid : ∀ l, l < 2 * n - 1 →
      volumeOf (sphere o s ∩ Wm l) ≤ colVol n K P S o (b0 + l) ∧
        colVol n K P S o (b0 + l) < volumeOf (sphere o |(o'─v 0)| ∩ Wm l) := by
    intro l hl
    refine apply l (by omega) (Wm l) ((hZc.inter (sconvex_cutPre _ _ _)).inter
      (sconvex_halfSpace _ _)) ((hZcone.inter (preCone l)).inter
        (scone_halfSpace (centre_in E DM _) _)) ⟨⟨oZ, oPre l⟩, Or.inl (centre_in E DM _)⟩
      (fun j' hj' i hi => ⟨⟨vZ l j' i (by omega) hj' hi, vPre l j' i (by omega) hj' hi⟩,
        ?_⟩)
      (fun p hp => hp.1) (fun p hp => hp.2)
    rcases hj' with rfl | rfl
    · exact vert_before E T RP hP hS hMp DM _ i hi
    · exact Or.inl (merid_in_plane E T RP hP DM _ i hi).1
  have last : volumeOf (sphere o s ∩ Wl) ≤ colVol n K P S o (b0 + (2 * n - 1)) ∧
      colVol n K P S o (b0 + (2 * n - 1)) < volumeOf (sphere o |(o'─v 0)| ∩ Wl) := by
    refine apply (2 * n - 1) (by omega) Wl (hZc.inter (sconvex_cutPre _ _ _))
      (hZcone.inter (preCone _)) ⟨oZ, oPre _⟩
      (fun j' hj' i hi => ⟨vZ _ j' i (by omega) hj' hi, vPre _ j' i (by omega) hj' hi⟩)
      (fun p hp => hp) (fun p hp => ?_)
    have e : b0 + (2 * n - 1) + 1 = b0 + 2 * n := by omega
    rw [e, hMp]
    have sK := merid_after E T DM b0 (b0 + (2 * n - 1)) 0 (by omega) (by omega) (by omega)
    have hK : merid (2 ^ k) K P S (b0 + (2 * n - 1)) 0 = K (b0 + (2 * n - 1)) := by
      simp [merid]
    rw [hK] at sK
    rw [halfSpace_congr sK]
    exact hp.1.2
  have dec : ∀ X : Set Space.Point, SBounded X → volumeOf (X ∩ Z) =
      sumTo (fun l => volumeOf (X ∩ Wm l)) (2 * n - 1) + volumeOf (X ∩ Wl) := by
    intro X hX
    rw [peel' (X ∩ Z) (hX.mono Set.inter_subset_left) δ' (fun l => K (b0 + l)) b'
      (2 * n - 1) (fun l hl => ?_)]
    · congr 1
      · apply sumTo_congr
        intro l hl
        simp only [Wm, δ', Set.inter_assoc]
      · simp only [Wl, Set.inter_assoc]
    · have h₁ := merid_before E T hS hMp DM (b0 + l) 0 (by positivity)
      have h₂ := merid_after E T DM (b0 + l + 1) (b0 + l + 2) 0 (by omega) (by omega)
        (by positivity)
      have hK : ∀ j, merid (2 ^ k) K P S j 0 = K j := by intro j; simp [merid]
      rw [hK] at h₁ h₂
      refine ⟨(Space.same_side_not_on _ _ _ h₁).1, ?_, ?_⟩
      · exact (Space.same_side_not_on _ _ _ h₂).1
      · simpa [δ', b', show b0 + l + 1 + 1 = b0 + l + 2 by omega] using
          K_opposite E DM (b0 + l)
  have split : sumTo (fun l => colVol n K P S o (b0 + l)) (2 * n) =
      sumTo (fun l => colVol n K P S o (b0 + l)) (2 * n - 1) +
        colVol n K P S o (b0 + (2 * n - 1)) := by
    rw [show 2 * n = 2 * n - 1 + 1 by omega]; simp only [sumTo]; rw [show 2 * n - 1 + 1
        - 1 = 2 * n - 1 by omega]
  rw [split, dec _ (sbounded_sphere o s), dec _ (sbounded_sphere o _)]
  exact ⟨add_le_add (sumTo_mono (fun l hl => (mid l hl).1)) last.1,
    add_lt_add_of_le_of_lt (sumTo_mono (fun l hl => (mid l hl).2.le)) last.2⟩


end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
  (hS : ∀ j i, S (j + (gonN k + 3)) i = S j i)
  {Mp : ℕ → Space.Plane} (hMp : ∀ c, Mp (c + 2 * 2 ^ k) = Mp c)
  (DM : ∀ c, ∃ (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane (Mp c) ∧
    π ≠ Mp c ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane (Mp c) ↔
      q.onLine M)) ∧ o'.onLine M' ∧ (v c).onLine M' ∧ (v (c + 2 * 2 ^ k)).onLine M')

include E T RP hP hS hMp DM in
/-- The hemisphere on the side of the pole `P`: the lesser sphere has in it no more than
the pyramids on the faces, the greater no less. -/
theorem hemisphere_cells {s : ℝ} (hs₀ : 0 < s)
    (hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) :
    volumeOf (sphere o s ∩ halfSpace π P) ≤
        sumTo (fun c => colVol (2 ^ k) K P S o c) (4 * 2 ^ k) ∧
      sumTo (fun c => colVol (2 ^ k) K P S o c) (4 * 2 ^ k) <
        volumeOf (sphere o |(o'─v 0)| ∩ halfSpace π P) := by
  have h2 := two_le E
  set n := 2 ^ k with hn
  have h₁ := half_cells E T RP hP hS hMp DM 0 hs₀ hs
  have h₂ := half_cells E T RP hP hS hMp DM (2 * n) hs₀ hs
  have e : Mp (2 * n) = Mp 0 := by have := hMp 0; rwa [zero_add] at this
  rw [e] at h₂
  have hK : ∀ j, merid (2 ^ k) K P S j 0 = K j := by intro j; simp [merid]
  have K₁ := merid_after E T DM 0 1 0 (by omega) (by omega) (by omega)
  have K₂ := merid_after E T DM (2 * n) (2 * n + 1) 0 (by omega) (by omega) (by omega)
  rw [hK] at K₁ K₂
  rw [e] at K₂
  have opp : ¬ (K (0 + 1)).sameSide (K (2 * n + 1)) (Mp 0) := by
    obtain ⟨M, M', oM, hMσ, hne, V, hoM, hv, -⟩ := DM 0
    intro h
    have h' := pull_same_side _ _ M (v (0 + 1)) (v (2 * n + 1)) M' π (Mp 0)
      ⟨E.oK _, E.oK _, oM, hMσ, h⟩
    obtain ⟨-, hb⟩ := E.antipode 1 (Classical.choose (line_from_points o' (v 1) (by
      have := E.G.2.2.1 1; have := E.ho; euclid_finish)))
      (Classical.choose_spec (line_from_points o' (v 1) (by
      have := E.G.2.2.1 1; have := E.ho; euclid_finish))).1
      (Classical.choose_spec (line_from_points o' (v 1) (by
      have := E.G.2.2.1 1; have := E.ho; euclid_finish))).2
    have hb' : between (v (0 + 1)) o' (v (2 * n + 1)) := by
      rw [show 2 * n + 1 = 1 + 2 * 2 ^ k by omega]; simpa using hb
    have x₁ := (Space.same_side_not_on _ _ _ K₁).1
    have x₁' : ¬ (v (0 + 1)).onLine M' := fun h₀ => x₁ (Space.on_plane_of_in_plane _ M _
      ⟨Space.over_on_line π _ M' _ M ⟨E.oK _, oM, h₀⟩, hMσ⟩)
    exact (by euclid_finish : ¬ (v (0 + 1)).sameSide (v (2 * n + 1)) M') h'
  have dec : ∀ X : Set Space.Point, SBounded X → volumeOf (X ∩ halfSpace π P) =
      volumeOf (X ∩ (halfSpace π P ∩ halfSpace (Mp 0) (K (0 + 1)))) +
      volumeOf (X ∩ (halfSpace π P ∩ halfSpace (Mp 0) (K (2 * n + 1)))) := by
    intro X hX
    have := volume_cut (X ∩ halfSpace π P) (Mp 0) (K (0 + 1)) (K (2 * n + 1))
      (hX.mono Set.inter_subset_left) (Space.same_side_not_on _ _ _ K₁).1
      (Space.same_side_not_on _ _ _ K₂).1 opp
    simpa [Set.inter_assoc] using this
  have split := sumTo_split (fun c => colVol n K P S o c) (2 * n) (2 * n)
  rw [show 2 * n + 2 * n = 4 * n by ring] at split
  rw [split, dec _ (sbounded_sphere o s), dec _ (sbounded_sphere o _)]
  simp only [zero_add] at h₁ ⊢
  exact ⟨add_le_add h₁.1 h₂.1, add_lt_add h₁.2 h₂.2⟩

end

theorem sumTo_mul (f : ℕ → ℝ) (A B : ℕ) :
    sumTo f (A * B) = sumTo (fun i => sumTo (fun j => f (i * B + j)) B) A := by
  induction A with
  | zero => simp [sumTo]
  | succ A ih => rw [Nat.succ_mul, sumTo_split, ih]; simp only [sumTo]

theorem Polyhedron.sum_eq (P : Polyhedron) (k : ℕ) :
    P.sum k = sumTo (fun t => Space.volume (P.a t) (P.b t) (P.c t) P.o) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Polyhedron.sum, sumTo, ih]

/-- The faces of the column through `v c`, `v (c + 1)`, one after another: on each
latitude the triangles `abc`, `acd`, and at the top the triangle at the pole. -/
def faceA (n : ℕ) (K : ℕ → Space.Point) (P : Space.Point) (S : ℕ → ℕ → Space.Point)
    (c u : ℕ) : Space.Point := merid n K P S c (u / 2)

def faceB (n : ℕ) (K : ℕ → Space.Point) (P : Space.Point) (S : ℕ → ℕ → Space.Point)
    (c u : ℕ) : Space.Point :=
  if u % 2 = 0 then merid n K P S (c + 1) (u / 2) else merid n K P S (c + 1) (u / 2 + 1)

def faceC (n : ℕ) (K : ℕ → Space.Point) (P : Space.Point) (S : ℕ → ℕ → Space.Point)
    (c u : ℕ) : Space.Point :=
  if u % 2 = 0 then merid n K P S (c + 1) (u / 2 + 1) else merid n K P S c (u / 2 + 1)

theorem colVol_eq (n : ℕ) (hn : 1 ≤ n) (K : ℕ → Space.Point) (P : Space.Point)
    (S : ℕ → ℕ → Space.Point) (o : Space.Point) (c : ℕ) :
    colVol n K P S o c = sumTo (fun u => Space.volume (faceA n K P S c u)
      (faceB n K P S c u) (faceC n K P S c u) o) (2 * n - 1) := by
  have hP : merid n K P S (c + 1) (n - 1 + 1) = P := by
    simp only [merid, show n - 1 + 1 = n by omega, show n ≠ 0 by omega, ↓reduceIte]
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
  simp only [sumTo]
  rw [sumTo_double]
  unfold colVol
  congr 1
  · apply sumTo_congr
    intro q _
    simp only [faceA, faceB, faceC, show (2 * q) % 2 = 0 by omega,
      show (2 * q + 1) % 2 = 1 by omega, show 2 * q / 2 = q by omega,
      show (2 * q + 1) / 2 = q by omega, ↓reduceIte, one_ne_zero]
  · simp only [faceA, faceB, faceC, show (2 * (n - 1)) % 2 = 0 by omega,
      show 2 * (n - 1) / 2 = n - 1 by omega, ↓reduceIte]
    rw [hP]

/-- Three points of a sphere are not on a straight line [Prop. 3.2]. -/
theorem sphere_noncollinear {o x y z : Space.Point} {r : ℝ} (hx : Space.dist o x = r)
    (hy : Space.dist o y = r) (hz : Space.dist o z = r) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (X : Space.Line) (xX : x.onLine X) (yX : y.onLine X) :
    ¬ z.onLine X := by
  intro zX
  obtain ⟨ρ, hXρ, oρ⟩ := Space.plane_from_line X o
  have on := fun (p : Space.Point) (h : p.onLine X) =>
    Space.on_plane_of_in_plane p X ρ ⟨h, hXρ⟩
  obtain ⟨o', oo⟩ := Space.pull_point o ρ oρ
  obtain ⟨x', ox⟩ := Space.pull_point x ρ (on x xX)
  obtain ⟨y', oy⟩ := Space.pull_point y ρ (on y yX)
  obtain ⟨z', oz⟩ := Space.pull_point z ρ (on z zX)
  obtain ⟨X', oX⟩ := Space.pull_line X ρ hXρ
  have d := fun (p : Space.Point) (p' : Point) (op : ρ.over p' p) =>
    Space.over_dist ρ o' p' o p ⟨oo, op⟩
  have hx' := d x x' ox
  have hy' := d y y' oy
  have hz' := d z z' oz
  have ne := fun (p q : Space.Point) (p' q' : Point) (op : ρ.over p' p) (oq : ρ.over q' q)
      (h : p ≠ q) => (fun e => h (Space.over_unique ρ p' p q ⟨op, e ▸ oq⟩) : p' ≠ q')
  have hxo : o' ≠ x' := by
    intro e
    have h0 : |(o'─x')| = 0 := by rw [e]; exact zero_segment_onlyif _ _ rfl
    rw [← hx'] at h0
    have e₁ := Space.dist_zero o x h0
    have e₂ := Space.dist_zero o z (by rw [hz, ← hx, h0])
    exact hxz (e₁.symm.trans e₂)
  obtain ⟨γ, hγ⟩ := circle_from_points o' x' hxo
  have cx : x'.onCircle γ := hγ.2
  have cy : y'.onCircle γ := by euclid_finish
  have cz : z'.onCircle γ := by euclid_finish
  have lx := Space.over_on_line' ρ x' X' x X ⟨ox, oX, xX⟩
  have ly := Space.over_on_line' ρ y' X' y X ⟨oy, oX, yX⟩
  have lz := Space.over_on_line' ρ z' X' z X ⟨oz, oX, zX⟩
  have h₁ := ne x y x' y' ox oy hxy
  have h₂ := ne y z y' z' oy oz hyz
  have h₃ := ne x z x' z' ox oz hxz
  rcases between_points x' y' z' X' ⟨h₁, h₂, fun e => h₃ e.symm, lx, ly, lz⟩ with b | b
      | b
  · have := circle_points_between x' z' y' γ ⟨by euclid_finish, by euclid_finish, b⟩
    euclid_finish
  · have := circle_points_between y' z' x' γ ⟨by euclid_finish, by euclid_finish, b⟩
    euclid_finish
  · have := circle_points_between x' y' z' γ ⟨by euclid_finish, by euclid_finish, b⟩
    euclid_finish

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}
variable (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
  (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
  {Mp : ℕ → Space.Plane}
  (DM : ∀ c, ∃ (M : Space.Line) (M' : Line), π.overLine M' M ∧ M.inPlane (Mp c) ∧
    π ≠ Mp c ∧ (∀ p q : Space.Point, RightToPlane p q π → (p.onPlane (Mp c) ↔
      q.onLine M)) ∧ o'.onLine M' ∧ (v c).onLine M' ∧ (v (c + 2 * 2 ^ k)).onLine M')
include E T RP hP DM

/-- Every plane through a face of the column through `v c`, `v (c + 1)` is clear of the
lesser sphere (`quad_face`, `top_face`). -/
theorem face_clear_col (c u : ℕ) (hu : u < 2 * 2 ^ k - 1) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2)
    (σ' : Space.Plane) (aσ : (faceA (2 ^ k) K P S c u).onPlane σ')
    (bσ : (faceB (2 ^ k) K P S c u).onPlane σ') (cσ : (faceC (2 ^ k) K P S c u).onPlane
      σ')
    (p : Space.Point) (hp : p.onPlane σ') : s < Space.dist o p := by
  have h2 := two_le E
  have hmn : ∀ j', merid (2 ^ k) K P S j' (2 ^ k) = P := by
    intro j'; simp only [merid, show (2 ^ k) ≠ 0 by omega, ↓reduceIte]
  have rad : ∀ j' i, i ≤ (2 ^ k) → Space.dist o (merid (2 ^ k) K P S j' i) = |(o'─v 0)|
      := by
    intro j' i h
    rw [merid_radius E T RP hP j' i h]
    have := E.G.2.2.1 (j' + i); have := E.G.2.2.1 0; have := E.ho; euclid_finish
  have same : ∀ j i i', i < i' → i' ≤ (2 ^ k) → merid (2 ^ k) K P S j i ≠ merid (2 ^ k)
      K P S j i' := by
    intro j i i' h₁ h₂ e
    have := merid_dist E T RP hP j i i' h₁ h₂
    rw [e, Space.dist_self] at this
    have hv := (E.angle (j + i) (i' - i) (by omega) (by omega)).2
    rw [show j + i + (i' - i) = j + i' by omega] at hv
    exact hv (by euclid_finish)
  have cross : ∀ i i', i ≤ (2 ^ k) → i' < (2 ^ k) → merid (2 ^ k) K P S c i ≠ merid (2 ^
      k) K P S (c + 1) i' := by
    intro i i' h₁ h₂ e
    have h := (merid_in_plane E T RP hP DM c i h₁).1
    rw [e] at h
    exact (Space.same_side_not_on _ _ _ (merid_after E T DM c (c + 1) i' (by omega)
      (by omega) h₂)).1 h
  -- the plane of the face, and `σ'` the same
  obtain ⟨σ, a₁, b₁, c₁, bound⟩ : ∃ σ : Space.Plane,
      (faceA (2 ^ k) K P S c u).onPlane σ ∧ (faceB (2 ^ k) K P S c u).onPlane σ ∧
      (faceC (2 ^ k) K P S c u).onPlane σ ∧ ∀ p : Space.Point, p.onPlane σ →
        |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2 < Space.dist o p *
            Space.dist o p := by
    rcases Nat.even_or_odd u with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq2 : (q + q) % 2 = 0 := by omega
      have hqq : (q + q) / 2 = q := by omega
      simp only [faceA, faceB, faceC, hq2, hqq, ↓reduceIte]
      rcases Nat.lt_or_ge (q + 1) (2 ^ k) with hq | hq
      · obtain ⟨σ, a, b, c', -, bd⟩ := quad_face E T RP hP c q hq
        exact ⟨σ, a, b, c', bd⟩
      · have : q = (2 ^ k) - 1 := by omega
        subst this
        obtain ⟨σ, a, b, c', bd⟩ := top_face E T RP hP c
        refine ⟨σ, a, b, ?_, bd⟩
        rw [show (2 ^ k) - 1 + 1 = (2 ^ k) by omega, hmn]; exact c'
    · have hq2 : (2 * q + 1) % 2 = 1 := by omega
      have hqq : (2 * q + 1) / 2 = q := by omega
      simp only [faceA, faceB, faceC, hq2, hqq, one_ne_zero, ↓reduceIte]
      obtain ⟨σ, a, -, c', d, bd⟩ := quad_face E T RP hP c q (by omega)
      exact ⟨σ, a, c', d, bd⟩
  have hABC : faceA (2 ^ k) K P S c u ≠ faceB (2 ^ k) K P S c u ∧ faceB (2 ^ k) K P S c
      u ≠ faceC (2 ^ k) K P S c u ∧
      faceA (2 ^ k) K P S c u ≠ faceC (2 ^ k) K P S c u ∧ Space.dist o (faceA (2 ^ k) K
          P S c u) = |(o'─v 0)| ∧
      Space.dist o (faceB (2 ^ k) K P S c u) = |(o'─v 0)| ∧ Space.dist o (faceC (2 ^ k)
          K P S c u) = |(o'─v 0)| := by
    rcases Nat.even_or_odd u with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq2 : (q + q) % 2 = 0 := by omega
      have hqq : (q + q) / 2 = q := by omega
      simp only [faceA, faceB, faceC, hq2, hqq, ↓reduceIte]
      have h3 : merid (2 ^ k) K P S c q ≠ merid (2 ^ k) K P S (c + 1) (q + 1) := by
        rcases Nat.lt_or_ge (q + 1) (2 ^ k) with hq | hq
        · exact cross q (q + 1) (by omega) hq
        · have h' : q + 1 = 2 ^ k := by omega
          rw [h']
          exact fun e => same c q (2 ^ k) (by omega) le_rfl
            (e.trans ((hmn (c + 1)).trans (hmn c).symm))
      exact ⟨cross q q (by omega) (by omega), same (c + 1) q (q + 1) (by omega) (by
          omega), h3,
        rad c q (by omega), rad (c + 1) q (by omega), rad (c + 1) (q + 1) (by omega)⟩
    · have hq2 : (2 * q + 1) % 2 = 1 := by omega
      have hqq : (2 * q + 1) / 2 = q := by omega
      simp only [faceA, faceB, faceC, hq2, hqq, one_ne_zero, ↓reduceIte]
      exact ⟨cross q (q + 1) (by omega) (by omega),
        fun e => cross (q + 1) (q + 1) (by omega) (by omega) e.symm,
        same c q (q + 1) (by omega) (by omega), rad c q (by omega),
        rad (c + 1) (q + 1) (by omega), rad c (q + 1) (by omega)⟩
  obtain ⟨hab, hbc, hac, ra, rb, rc⟩ := hABC
  obtain ⟨X, aX, bX⟩ := Space.line_from_points _ _ hab
  have hcX := sphere_noncollinear ra rb rc hab hbc hac X aX bX
  have e : σ' = σ := Space.plane_unique _ _ _ X σ' σ ⟨hab, aX, bX, hcX, aσ, bσ, cσ, a₁,
      b₁, c₁⟩
  rw [e] at hp
  have := bound p hp
  nlinarith [Space.dist_nonneg o p]

end

end Elements.Book12
