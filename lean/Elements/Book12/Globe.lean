import Elements.Book12.Prop16

/-
12.17's polyhedron: the order of the vertices of a polygon about the centre, straight
lines at right angles to a straight line or a plane, and the equator.
-/

set_option systemE.smt false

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

end Equator

end Elements.Book12
