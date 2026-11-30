import Elements.Book13.Prop14
import Elements.Book13.Prop17

namespace Elements.Book13

open Elements.Book3 Elements.Book5 Elements.Book10 Elements.Book12

/-- The icosahedron of 13.16 with its side `s` set out against the diameter: `t` the
radius of the circle of its pentagons, `q` the decagon's side in it, the square on `s`
those on `t`, `q` [Prop. 13.10]. -/
theorem icosa_side : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r t q : ℝ), Icosahedron v s ∧
      Enclosed 12 v o r ∧ r + r = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 5 * (t * t) ∧ Space.dist a b = t + q + q ∧
      s * s = t * t + q * q ∧ 0 < t := by
  intro a b hab
  obtain ⟨v, s, o, r, V, t, d, g, p₁, p₂, p₃, p₄, p₅, m, L₁, L₂, L₃, L₄, L₅, M, α, hI, hE,
    hr, h5, hd, -, hg, hP, hIn, hEq, ht, hs, hD, hpm⟩ := icosa_figure a b hab
  have h10 := proposition_10 p₁ p₂ p₃ p₄ p₅ g p₁ m L₁ L₂ L₃ L₄ L₅ M α
    ⟨hg, hP, hIn, hEq, hD⟩
  rw [hs, ht, hpm] at h10
  have ht₀ : 0 < t := by
    rw [← ht]
    exact length_pos_of_ne g p₁ (by
      obtain ⟨h₁, -⟩ := hD
      intro e; subst e
      euclid_finish)
  exact ⟨v, s, o, r, t, d, hI, hE, hr, h5, hd, h10, ht₀⟩

/-- To set out the sides of the five figures, and to compare them with one another. In a
sphere with the diameter `ab`, the sides `s₁` of the pyramid, `s₂` of the octahedron, `s₃`
of the cube, `s₄` of the icosahedron, `s₅` of the dodecahedron: the square on the diameter
one and a half times that on `s₁`, twice that on `s₂`, three times that on `s₃` (so six,
four, three and two parts), and `s₁`, `s₂`, `s₃`, `s₄`, `s₅` in order of size. Euclid
sets the sides out on the semicircle on `ab` and reads the order from the figure; here it
follows from the squares (`t` the radius of the icosahedron's circle, `q` the decagon's
side in it, `c` the cube's side cut in extreme and mean ratio for `s₅`), the comparison
of `s₄` with `s₅` with them [Props. 13.13–13.17]. -/
theorem proposition_18 : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v₁ v₂ v₃ v₄ v₅ : ℕ → Space.Point) (s₁ s₂ s₃ s₄ s₅ : ℝ)
      (o₁ o₂ o₃ o₄ o₅ : Space.Point) (r₁ r₂ r₃ r₄ r₅ : ℝ),
      RegularPyramid v₁ s₁ ∧ Enclosed 4 v₁ o₁ r₁ ∧ r₁ + r₁ = Space.dist a b ∧
      Octahedron v₂ s₂ ∧ Enclosed 6 v₂ o₂ r₂ ∧ r₂ + r₂ = Space.dist a b ∧
      Cube v₃ s₃ ∧ Enclosed 8 v₃ o₃ r₃ ∧ r₃ + r₃ = Space.dist a b ∧
      Icosahedron v₄ s₄ ∧ Enclosed 12 v₄ o₄ r₄ ∧ r₄ + r₄ = Space.dist a b ∧
      Dodecahedron v₅ s₅ ∧ Enclosed 20 v₅ o₅ r₅ ∧ r₅ + r₅ = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 3 / 2 * (s₁ * s₁) ∧
      Space.dist a b * Space.dist a b = 2 * (s₂ * s₂) ∧
      Space.dist a b * Space.dist a b = 3 * (s₃ * s₃) ∧
      s₅ < s₄ ∧ s₄ < s₃ ∧ s₃ < s₂ ∧ s₂ < s₁ := by
  intro a b hab
  obtain ⟨v₁, s₁, o₁, r₁, P₁, E₁, R₁, e₁⟩ := proposition_13 a b hab
  obtain ⟨v₂, s₂, o₂, r₂, P₂, E₂, R₂, e₂⟩ := proposition_14 a b hab
  obtain ⟨v₃, s₃, o₃, r₃, P₃, E₃, R₃, e₃⟩ := proposition_15 a b hab
  obtain ⟨v₄, s₄, o₄, r₄, t, q, P₄, E₄, R₄, e₄, e₄', e₄'', t0⟩ := icosa_side a b hab
  obtain ⟨v₅, s₅, c, o₅, r₅, d', b', e, P₅, E₅, R₅, -, h3, hM, hc, hs⟩ :=
    dodeca_figure a b hab
  have hdb : d' ≠ b' := by obtain ⟨hb', -⟩ := hM; euclid_finish
  have hde : d' ≠ e := by obtain ⟨hb', -⟩ := hM; euclid_finish
  obtain ⟨y, hy, hsq⟩ := cut_of_extremeMeanRatio d' b' e hdb hde hM
  have hy₁ : |(d'─e)| + y.val = |(d'─b')| := congrArg Subtype.val hy
  have hy₂ : |(d'─b')| * y.val = |(d'─e)| * |(d'─e)| := congrArg Subtype.val hsq
  rw [hc, hs] at hy₁ hy₂
  have y0 := y.2
  have d0 := Elements.Book11.dist_pos hab
  have p₁ := P₁.1
  have p₂ := P₂.1
  have p₃ := P₃.1
  have p₄ := P₄.1
  have p₅ := P₅.1
  refine ⟨v₁, v₂, v₃, v₄, v₅, s₁, s₂, s₃, s₄, s₅, o₁, o₂, o₃, o₄, o₅, r₁, r₂, r₃, r₄, r₅,
    P₁, E₁, R₁, P₂, E₂, R₂, P₃, E₃, R₃, P₄, E₄, R₄, P₅, E₅, R₅, e₁, e₂, e₃,
    ?_, ?_, ?_, ?_⟩
  · -- the square on `s₅` less than a fifth of the diameter's, that on `s₄` more
    subst hy₁
    exact lt_of_sq p₄.le (by
      linarith [mul_pos p₅ y0, mul_pos y0 y0, mul_self_nonneg q, mul_pos t0 t0])
  · -- five of `t` less than three diameters, so `t` less than three of `q`
    have h₁ : 5 * t < 3 * Space.dist a b :=
      lt_of_sq (by linarith) (by linarith [mul_pos t0 t0])
    rw [e₄'] at h₁ e₄ e₃
    have := mul_pos t0 (by linarith : 0 < 3 * q - t)
    exact lt_of_sq p₃.le (by linarith)
  · exact lt_of_sq p₂.le (by linarith [mul_pos p₂ p₂])
  · exact lt_of_sq p₁.le (by linarith [mul_pos p₁ p₁])

/-- With a rational diameter, the sides of the pyramid, octahedron and cube are rational
(in square: their squares are to the diameter's as numbers to numbers, four, three and two
to six), and those of the icosahedron and dodecahedron irrational, minor and an apotome
[Props. 13.13–13.17, 10.6]. -/
theorem proposition_18' : ∀ (ρ : Length) (a b : Space.Point) (hab : 0 < Space.dist a b),
    Rational ρ ⟨_, hab⟩ →
    ∃ (v₁ v₂ v₃ v₄ v₅ : ℕ → Space.Point) (s₁ s₂ s₃ s₄ s₅ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (h₃ : 0 < s₃) (h₄ : 0 < s₄) (h₅ : 0 < s₅) (o₁ o₂ o₃ o₄ o₅ : Space.Point)
      (r₁ r₂ r₃ r₄ r₅ : ℝ),
      RegularPyramid v₁ s₁ ∧ Enclosed 4 v₁ o₁ r₁ ∧ r₁ + r₁ = Space.dist a b ∧
      Octahedron v₂ s₂ ∧ Enclosed 6 v₂ o₂ r₂ ∧ r₂ + r₂ = Space.dist a b ∧
      Cube v₃ s₃ ∧ Enclosed 8 v₃ o₃ r₃ ∧ r₃ + r₃ = Space.dist a b ∧
      Icosahedron v₄ s₄ ∧ Enclosed 12 v₄ o₄ r₄ ∧ r₄ + r₄ = Space.dist a b ∧
      Dodecahedron v₅ s₅ ∧ Enclosed 20 v₅ o₅ r₅ ∧ r₅ + r₅ = Space.dist a b ∧
      Rational ρ ⟨s₁, h₁⟩ ∧ Rational ρ ⟨s₂, h₂⟩ ∧ Rational ρ ⟨s₃, h₃⟩ ∧
      Minor ρ ⟨s₄, h₄⟩ ∧ Apotome ρ ⟨s₅, h₅⟩ := by
  intro ρ a b hab hρ
  have hab' : a ≠ b := fun h => by rw [h, Space.dist_self] at hab; exact lt_irrefl _ hab
  obtain ⟨v₁, s₁, o₁, r₁, P₁, E₁, R₁, e₁⟩ := proposition_13 a b hab'
  obtain ⟨v₂, s₂, o₂, r₂, P₂, E₂, R₂, e₂⟩ := proposition_14 a b hab'
  obtain ⟨v₃, s₃, o₃, r₃, P₃, E₃, R₃, e₃⟩ := proposition_15 a b hab'
  obtain ⟨v₄, s₄, h₄, o₄, r₄, P₄, E₄, R₄, M₄⟩ := proposition_16 ρ a b hab hρ
  obtain ⟨v₅, s₅, h₅, o₅, r₅, P₅, E₅, R₅, A₅⟩ := proposition_17 ρ a b hab hρ
  have h₁ := P₁.1
  have h₂ := P₂.1
  have h₃ := P₃.1
  set D : Length := ⟨_, hab⟩
  set S₁ : Length := ⟨s₁, h₁⟩
  set S₂ : Length := ⟨s₂, h₂⟩
  set S₃ : Length := ⟨s₃, h₃⟩
  -- the squares on the sides commensurable with the diameter's [Prop. 10.6]
  have q₂ : sq D = (2 : ℕ+) • sq S₂ := Model.ext (by
    rw [Model.val_mult]
    show Space.dist a b * Space.dist a b = _ * (s₂ * s₂)
    rw [e₂]; push_cast; ring)
  have q₃ : sq D = (3 : ℕ+) • sq S₃ := Model.ext (by
    rw [Model.val_mult]
    show Space.dist a b * Space.dist a b = _ * (s₃ * s₃)
    rw [e₃]; push_cast; ring)
  have m0 : 0 < s₁ * s₁ / 2 := by positivity
  set m : Area := ⟨s₁ * s₁ / 2, m0⟩
  have q₁ : Commensurable (sq S₁) (sq D) := ⟨m,
    ⟨2, Model.ext (by
      rw [Model.val_mult]
      show s₁ * s₁ = _ * (s₁ * s₁ / 2)
      push_cast; ring)⟩,
    ⟨3, Model.ext (by
      rw [Model.val_mult]
      show Space.dist a b * Space.dist a b = _ * (s₁ * s₁ / 2)
      rw [e₁]; push_cast; ring)⟩⟩
  have r := fun (X : Length) (h : Commensurable (sq X) (sq D)) =>
    Rational.of_sq (RationalArea.of_comm hρ.sq_rational h)
  exact ⟨v₁, v₂, v₃, v₄, v₅, s₁, s₂, s₃, s₄, s₅, h₁, h₂, h₃, h₄, h₅, o₁, o₂, o₃, o₄, o₅,
    r₁, r₂, r₃, r₄, r₅, P₁, E₁, R₁, P₂, E₂, R₂, P₃, E₃, R₃, P₄, E₄, R₄, P₅, E₅, R₅,
    r _ q₁, r _ (Commensurable.of_measures ⟨2, q₂⟩),
    r _ (Commensurable.of_measures ⟨3, q₃⟩), M₄, A₅⟩

/-- Five angles at the centre, each on a fifth of the circle, make four right angles:
laid round the circle (Prop. 6.33's `Wound`), they fill it and pass no remainder. -/
theorem five_angles {α : Circle} {f : Point} {θ A : ℝ}
    (hw : Elements.Book6.Wound α f θ A 5)
    (hu : 5 * A = α.circumference) (hf : f.isCentre α) : 5 * θ = 4 * ∟ := by
  obtain ⟨k, u, v, x, L, hu', hv, hx, huv, hfL, hxL, h⟩ := hw
  have s := Elements.Book6.semicircle_add f u v x L α ⟨hf, hu', hv, hx, huv, hfL, hxL⟩
  obtain ⟨UX, uUX, xUX⟩ := line_from_points u x (by euclid_finish)
  obtain ⟨XV, xXV, vXV⟩ := line_from_points x v (by euclid_finish)
  have p₁ := arc_pos u x f UX α ⟨hu', hx, ⟨uUX, xUX, by euclid_finish⟩, by euclid_finish⟩
  have p₂ := arc_pos x v f XV α ⟨hx, hv, ⟨xXV, vXV, by euclid_finish⟩, by euclid_finish⟩
  push_cast at h
  rcases h with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
  · -- the circle would be more than one semicircle and less than two
    exfalso
    have c0 : 0 < α.circumference := by linarith
    have hk₁ : (k : ℝ) < 2 := by
      by_contra hn
      have := mul_le_mul_of_nonneg_right (not_lt.mp hn) (by linarith : 0 ≤ α.circumference / 2)
      linarith
    have hk₂ : (1 : ℝ) < k := by
      by_contra hn
      have := mul_le_mul_of_nonneg_right (not_lt.mp hn) (by linarith : 0 ≤ α.circumference / 2)
      linarith
    have : k < 2 := by exact_mod_cast hk₁
    have : 1 < k := by exact_mod_cast hk₂
    omega
  · have c0 : 0 < α.circumference := by linarith
    have hk : (k : ℝ) = 2 := by
      have : ((k : ℝ) - 2) * (α.circumference / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    rw [h₁, hk]; ring

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The lemma of 13.18: the angle of an equilateral and equiangular pentagon is one and
a fifth of a right angle. The circle about it, its centre `f` [Prop. 4.14]; `fa`, …, `fe`
cut the angles in half [Prop. 1.8]; the five angles at `f` are equal [Prop. 1.8] and make
four right angles, each on a fifth of the circle [Prop. 3.28] (`five_angles`); so `afb`
is four fifths of a right angle, and `fab`, `fba` together one and a fifth [Prop. 1.32];
and `fab` is equal to `fbc` [Prop. 1.5], so the whole `abc` is one and a fifth. -/
theorem proposition_18_lemma : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e → 5 * ∠ e:a:b = 6 * ∟ := by
  rintro a b c d e AB BC CD DE EA ⟨hP, hE, hQ⟩
  obtain ⟨f, α, hf, hI, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀⟩ :=
    pentagon_circle a b c d e AB BC CD DE EA ⟨hP, hE, hQ⟩
  -- the circumferences equal [Prop. 3.28], each a fifth of the circle
  have hu : 5 * α.arc a b f = α.circumference := by
    have := pentagon_arcs a b c d e f AB BC CD DE EA α
      ⟨hP, hI, s₁, s₂, s₈, by euclid_finish, s₅⟩
    have := Elements.Book3.proposition_28 a b b c f f AB BC α α (by euclid_finish)
    have := Elements.Book3.proposition_28 b c c d f f BC CD α α (by euclid_finish)
    have := Elements.Book3.proposition_28 c d d e f f CD DE α α (by euclid_finish)
    have := Elements.Book3.proposition_28 d e e a f f DE EA α α (by euclid_finish)
    linarith
  -- the angle `afb` four fifths of a right angle
  have h₅ := five_angles (Elements.Book6.wound 5 a b f AB α (by euclid_finish)) hu hf
  -- `fab`, `fba` the rest of two right angles [Prop. 1.32], equal [Prop. 1.5]
  obtain ⟨FA, fFA, aFA⟩ := line_from_points f a (by euclid_finish)
  obtain ⟨FB, fFB, bFB⟩ := line_from_points f b (by euclid_finish)
  obtain ⟨FC, fFC, cFC⟩ := line_from_points f c (by euclid_finish)
  have t := Elements.Book6.triangle_angles a f b FA FB AB (by euclid_finish)
  have i := Elements.Book1.proposition_5' f a b FA AB FB
    ⟨by euclid_finish, by euclid_finish⟩
  -- `fb` cuts the angle at `b` in half [Prop. 1.8]
  have j := Elements.Book1.proposition_8 b a f b c f AB FA FB BC FC FB (by euclid_finish)
  have k := sum_angles_onlyif b a c f AB BC (by euclid_finish)
  have q := hQ.1
  have y₁ : ∠ b:a:f = ∠ f:a:b := by euclid_finish
  have y₂ : ∠ a:b:f = ∠ f:b:a := by euclid_finish
  have y₃ : ∠ c:b:f = ∠ f:b:c := by euclid_finish
  linarith
/-- The closing claim of 13.18: no figure besides the five is contained by equilateral
and equiangular figures equal to one another. `θ` the angle of an equilateral and
equiangular figure of `n` sides (its angles with four right angles make twice as many
right angles as it has sides [Prop. 1.32]: two thirds of a right angle for the triangle,
one for the square, one and a fifth for the pentagon by the lemma, one and a third for
the hexagon), `k` such angles at a solid angle, at least three (Def. 11.11), and together
less than four right angles [Prop. 11.21]: three, four or five triangles, three squares
or three pentagons. Book 11 proves 11.21 for three plane angles; for more, `k * θ < 4 * ∟`
is what Euclid takes from it. -/
theorem proposition_18_corollary : ∀ (n k : ℕ) (θ : ℝ), 3 ≤ n → 3 ≤ k →
    n * θ + 4 * ∟ = n * (2 * ∟) → k * θ < 4 * ∟ →
    (n = 3 ∧ (k = 3 ∨ k = 4 ∨ k = 5)) ∨ (n = 4 ∧ k = 3) ∨ (n = 5 ∧ k = 3) := by
  intro n k θ hn hk h₁ h₂
  have r0 : (0 : ℝ) < ∟ := Elements.Book1.right_angle_pos
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  -- `k` times the angle, `n` times over, is `k (2n - 4)` right angles, less than `4n`
  have key : (k : ℝ) * (2 * n - 4) < 4 * n := by
    have e : (n : ℝ) * θ = (2 * n - 4) * ∟ := by linarith
    have : (k : ℝ) * ((2 * n - 4) * ∟) < 4 * n * ∟ := by
      rw [← e]; nlinarith
    nlinarith
  have hn5 : n ≤ 5 := by
    by_contra h
    have : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    nlinarith
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
  · have : (k : ℝ) < 6 := by push_cast at key; linarith
    have : k < 6 := by exact_mod_cast this
    left; exact ⟨rfl, by omega⟩
  · have : (k : ℝ) < 4 := by push_cast at key; linarith
    have : k < 4 := by exact_mod_cast this
    right; left; exact ⟨rfl, by omega⟩
  · have : (k : ℝ) < 10 / 3 := by push_cast at key; linarith
    have : k < 4 := by
      have : (k : ℝ) < 4 := by linarith
      exact_mod_cast this
    right; right; exact ⟨rfl, by omega⟩

end Elements.Book13
