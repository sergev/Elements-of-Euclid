import Elements.Book12.Prop17

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- A point nearer the centre than `b`: the middle of the radius [Prop. 1.10]. -/
theorem exists_nearer (o b : Space.Point) (hob : o ≠ b) :
    ∃ g : Space.Point, g ≠ o ∧ Space.dist o g < Space.dist o b := by
  obtain ⟨π, oπ, bπ, -⟩ := Space.plane_from_points o b b
  obtain ⟨o', oo⟩ := Space.pull_point o π oπ
  obtain ⟨b', ob⟩ := Space.pull_point b π bπ
  have hob' : o' ≠ b' := fun e => hob (Space.over_unique π o' o b ⟨oo, e ▸ ob⟩)
  obtain ⟨L, hL⟩ := line_from_points o' b' hob'
  obtain ⟨m, hm, -⟩ := Elements.Book1.proposition_10 o' b' L ⟨hL.1, hL.2, hob'⟩
  obtain ⟨g, og⟩ := Space.push_point m π
  refine ⟨g, fun e => ?_, ?_⟩
  · have : m = o' := Space.over_inj π m o' o ⟨e ▸ og, oo⟩
    rw [this] at hm
    euclid_finish
  · rw [Space.over_dist π o' m o g ⟨oo, og⟩, Space.over_dist π o' b' o b ⟨oo, ob⟩]
    euclid_finish

/-- An equator of `4 · 2ᵏ` sides in a sphere: a plane through the centre, and in the
circle the polygon of 12.2. -/
theorem exists_equator (o b : Space.Point) (hob : o ≠ b) (k : ℕ) (hθ : ∟ / 2 ^ k < ∟) :
    ∃ (π : Space.Plane) (o' : Point) (α : Circle) (v : ℕ → Point) (L : ℕ → Line)
      (K : ℕ → Space.Point), Equator π o o' α k v L K ∧ |(o'─v 0)| = Space.dist o b := by
  obtain ⟨π, oπ, bπ, -⟩ := Space.plane_from_points o b b
  obtain ⟨o', oo⟩ := Space.pull_point o π oπ
  obtain ⟨b', ob⟩ := Space.pull_point b π bπ
  have hob' : o' ≠ b' := fun e => hob (Space.over_unique π o' o b ⟨oo, e ▸ ob⟩)
  obtain ⟨α, hα⟩ := circle_from_points o' b' hob'
  set G := stages hα.1 k
  obtain ⟨K, oK⟩ := exists_lift π G.v
  refine ⟨π, o', α, G.v, G.L, K, ⟨hα.1, oo, G.gon, oK, hθ⟩, ?_⟩
  rw [Space.over_dist π o' b' o b ⟨oo, ob⟩]
  have := G.gon.2.2.1 0
  have := hα
  euclid_finish

/--
The first half of 12.18: the sphere `ABC` about `o` has not to a solid `S` less than the
sphere `DEF` about `o₁` the cubed ratio of the diameter `bd` to `eh`. For if so, let `S`
be a sphere about `o₁` [`sphere_less`], and in `DEF` let a polyhedron be inscribed not
touching it [Prop. 12.17], and in `ABC` one similar to it (`Build.similar`). They are in
the cubed ratio of `bd` to `eh` [Prop. 12.17 corollary], so as the sphere `ABC` is to
`S`, so polyhedron to polyhedron; and alternately [Prop. 5.16]. The sphere `ABC` is
greater than the polyhedron in it, so `S` than the polyhedron in `DEF` [Prop. 5.14]: but
it is enclosed by it.
-/
theorem proposition_18_less (o b d o₁ e h : Space.Point) (hb : Space.between b o d)
    (hbd : Space.dist o b = Space.dist o d) (he : Space.between e o₁ h)
    (heh : Space.dist o₁ e = Space.dist o₁ h) (S : Volume)
    (hS : CubedRatio' (sphere o (Space.dist o b)) S (seg b d) (seg e h)) :
    ¬ size S < size (sphere o₁ (Space.dist o₁ e)) := by
  intro hlt
  have hob : o ≠ b := (Space.between_symm b o d hb).2.1.symm
  obtain ⟨g, hg, hglt, hgS⟩ := sphere_less o₁ (Space.dist o₁ e) (size S) hS.2.1 hlt
  -- in `DEF` the polyhedron not touching `S`, in `ABC` one built in the same way
  obtain ⟨π₁, p', β, k, w, M, K₁, E₁, hr₁, hs₁⟩ := equator_clear o₁ e g hg hglt
  obtain ⟨π, o', α, v, L, K, E, hr⟩ := exists_equator o b hob k E₁.hθ
  obtain ⟨P, P', f, f', F, U, F', U', B⟩ := E.exists_build
  obtain ⟨P₁, P₁', f₁, f₁', F₁, U₁, F₁', U₁', B₁⟩ := E₁.exists_build
  set s := Space.dist o₁ g with hs_def
  have hs₀ : 0 < s := dist_pos (Ne.symm hg)
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E₁.G.2.2.1 0
  have r₀ : 0 < |(o'─v 0)| := by
    have := size_segment_pos.mpr (show o' ≠ v 0 by euclid_finish); exact this
  have r₁ : 0 < |(p'─w 0)| := by
    have := size_segment_pos.mpr (show p' ≠ w 0 by euclid_finish); exact this
  -- the lesser sphere in `ABC` in the same ratio
  set s₂ := s * |(o'─v 0)| / |(p'─w 0)| with hs₂_def
  have hs₂₀ : 0 < s₂ := div_pos (mul_pos hs₀ r₀) r₁
  have side := chord_scale E E₁ 0 1 le_rfl (by have := two_le E; omega)
  simp only [zero_add] at side
  have hs₂ : s₂ * s₂ < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2 := by
    have e : s₂ * |(p'─w 0)| = s * |(o'─v 0)| := by
      rw [hs₂_def]; field_simp
    have key : s₂ * s₂ * (|(p'─w 0)| * |(p'─w 0)|) <
        (|(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) *
          (|(p'─w 0)| * |(p'─w 0)|) := by
      have h₁ : s₂ * s₂ * (|(p'─w 0)| * |(p'─w 0)|) = s * s * (|(o'─v 0)| * |(o'─v 0)|) :=
        by linear_combination (s₂ * |(p'─w 0)| + s * |(o'─v 0)|) * e
      have h₂ : (|(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) *
          (|(p'─w 0)| * |(p'─w 0)|) = (|(p'─w 0)| * |(p'─w 0)| -
            |(w 0─w 1)| * |(w 0─w 1)| / 2) * (|(o'─v 0)| * |(o'─v 0)|) := by
        linear_combination ((1 : ℝ) / 2) * (|(w 0─w 1)| * |(o'─v 0)| +
          |(v 0─v 1)| * |(p'─w 0)|) * side
      rw [h₁, h₂]
      exact mul_lt_mul_of_pos_right hs₁ (mul_pos r₀ r₀)
    exact lt_of_mul_lt_mul_right key (mul_pos r₁ r₁).le
  obtain ⟨I, C, -, h₂⟩ := B.props hs₂₀ hs₂
  obtain ⟨I₁, C₁, h₁, -⟩ := B₁.props hs₀ hs₁
  have A := Polyhedron.solid_of_clear C hs₂₀.le
  have A₁ := Polyhedron.solid_of_clear C₁ hs₀.le
  have Sim := B.similar B₁ A A₁
  have Cor := proposition_17_corollary _ _ _ _ b d e h ⟨Sim, A, A₁, I, I₁, hb,
    hr.symm, hbd ▸ hr.symm, he, hr₁.symm, heh ▸ hr₁.symm⟩
  -- as the sphere `ABC` is to `S`, so polyhedron to polyhedron
  have H : globe (2 ^ k) K P P' U U' o ∶ globe (2 ^ k) K₁ P₁ P₁' U₁ U₁' o₁ ∷
      sphere o (Space.dist o b) ∶ S :=
    CubedRatio'.same Cor hS (Proportional.refl hS.2.2.1 hS.2.2.2.1)
  rw [hr] at h₂
  have := Proportional.lt_of_lt H.alt.symm h₂
  rw [← hgS] at this
  exact absurd h₁ (not_le.mpr this)

/-- A sphere is a magnitude: it is greater than the polyhedron of 12.17 in it. -/
theorem sphere_pos (o b : Space.Point) (hob : o ≠ b) :
    0 < size (sphere o (Space.dist o b)) := by
  obtain ⟨g, hg, hglt⟩ := exists_nearer o b hob
  obtain ⟨π, o', α, k, v, L, K, E, hr, hs⟩ := equator_clear o b g hg hglt
  obtain ⟨P, P', f, f', F, U, F', U', B⟩ := E.exists_build
  have hs₀ : 0 < Space.dist o g := dist_pos (Ne.symm hg)
  obtain ⟨-, C, -, h₂⟩ := B.props hs₀ hs
  rw [hr] at h₂
  exact lt_trans (Polyhedron.size_pos (Polyhedron.solid_of_clear C hs₀.le)) h₂

/--
Spheres are to one another in the cubed ratio of their diameters. The spheres `ABC`,
`DEF` are about `o`, `o₁`, with the diameters `bd`, `eh`. Let the sphere `ABC` have to a
solid `S` the cubed ratio of `bd` to `eh` (fourth proportionals, a fact of the model). `S`
is not less than the sphere `DEF` (`proposition_18_less`). Nor greater: for then,
inversely, `S` has to the sphere `ABC` the cubed ratio of `eh` to `bd`, and as `S` is to
the sphere `ABC`, so is the sphere `DEF` to a solid `T` less than `ABC` [Prop. 5.14]; so
`DEF` has to `T` the cubed ratio of `eh` to `bd`, which was shown impossible. So `S` is
equal to the sphere `DEF`.
-/
theorem proposition_18 : ∀ (o b d o₁ e h : Space.Point),
    Space.between b o d ∧ Space.dist o b = Space.dist o d ∧ Space.between e o₁ h ∧
    Space.dist o₁ e = Space.dist o₁ h →
    CubedRatio' (sphere o (Space.dist o b)) (sphere o₁ (Space.dist o₁ e)) (seg b d)
      (seg e h) := by
  rintro o b d o₁ e h ⟨hb, hbd, he, heh⟩
  have hb' := Space.between_symm b o d hb
  have he' := Space.between_symm e o₁ h he
  have hc₁ := sphere_pos o b hb'.2.1.symm
  have hc₂ := sphere_pos o₁ e he'.2.1.symm
  have hr : 0 < size (seg b d) := dist_pos hb'.2.2.1
  have hs : 0 < size (seg e h) := dist_pos he'.2.2.1
  obtain ⟨S, hS⟩ := exists_cubed (p := sphere o (Space.dist o b)) (r := seg b d)
    (s := seg e h) hc₁ hr hs
  rcases lt_trichotomy (size S) (size (sphere o₁ (Space.dist o₁ e))) with hlt | heq | hgt
  · exact absurd hlt (proposition_18_less o b d o₁ e h hb hbd he heh S hS)
  · exact cubed_congr hS
      (Proportional.of_size (Proportional.refl hc₁ S.2) rfl rfl rfl heq)
  · -- inversely, and as `S` to the sphere `ABC`, so the sphere `DEF` to `T`
    obtain ⟨T, hT⟩ := volume_fourth S (mag (sphere o (Space.dist o b)) hc₁)
      (mag (sphere o₁ (Space.dist o₁ e)) hc₂)
    have hT' : S ∶ sphere o (Space.dist o b) ∷ sphere o₁ (Space.dist o₁ e) ∶ T :=
      ⟨S.2, hc₁, hc₂, T.2, hT⟩
    have hTlt : size T < size (sphere o (Space.dist o b)) :=
      (Elements.Book5.proposition_14 hT).1
        (show mag (sphere o₁ (Space.dist o₁ e)) hc₂ < S from hgt)
    exact absurd hTlt (proposition_18_less o₁ e h o b d he heh hb hbd T
      (cubed_congr (cubed_inv hS) hT'))

end Elements.Book12
