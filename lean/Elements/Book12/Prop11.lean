import Elements.Book12.Prop02
import Elements.Book12.Prop10

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- A diameter of a circle, and the square on it [Prop. 1.46]. -/
theorem exists_square_on_diameter : ∀ (o : Point) (α : Circle), o.isCentre α →
    ∃ (b d x y : Point) (BD DX XY YB : Line), b.onCircle α ∧ d.onCircle α ∧
      between b o d ∧ square b d x y BD DX XY YB := by
  intro o α ho
  obtain ⟨b, hb⟩ := exists_point_on_circle α
  obtain ⟨d, hd, hbd⟩ := exists_diameter b o α ⟨ho, hb⟩
  have hne : b ≠ d := by euclid_finish
  obtain ⟨BD, hBD⟩ := line_from_points b d hne
  obtain ⟨y, x, XY, YB, DX, P, e₁, e₂, e₃, a₁, a₂, a₃, a₄⟩ :=
    Elements.Book1.proposition_46 b d BD ⟨hBD.1, hBD.2, hne⟩
  refine ⟨b, d, x, y, BD, DX, XY, YB, hb, hd, hbd, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, ?_, ?_, ?_, ?_⟩
  · have := angle_symm y b d ⟨by euclid_finish, hne⟩
    linarith
  · exact a₃
  · have := angle_symm d x y ⟨by euclid_finish, by euclid_finish⟩
    linarith
  · have := angle_symm b y x ⟨by euclid_finish, by euclid_finish⟩
    linarith

/-- The polygons of `4 · 2ᵏ` sides in two circles are to one another as the circles
[Props. 12.1, 12.2]. -/
theorem gons_as_circles {α β : Circle} {o p : Point} {k : ℕ} {v w : ℕ → Point}
    {L M : ℕ → Line} (ho : o.isCentre α) (hp : p.isCentre β) (hv : IsGon α o k v L)
    (hw : IsGon β p k w M) :
    polygon (gonN k) v ∶ polygon (gonN k) w ∷ disc α ∶ disc β := by
  obtain ⟨b, d, x, y, BD, DX, XY, YB, hb, hd, hbd, S₁⟩ := exists_square_on_diameter o α ho
  obtain ⟨f, h, z, u, FH, HZ, ZU, UF, hf, hh, hfh, S₂⟩ := exists_square_on_diameter p β hp
  have h₁ := proposition_1 (gonN k) v w L M α β o b d x y p f h z u BD DX XY YB FH HZ ZU
    UF ⟨hv.inscribed, hw.inscribed, Gon.similar ho hp hv hw, ho, hb, hd, hbd, hp, hf, hh,
      hfh, S₁, S₂⟩
  have h₂ := proposition_2 α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF
    ⟨ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂⟩
  exact h₁.trans h₂.symm

section
variable {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point} {α β : Circle}

/-- The pyramids of two cones of the same height on the polygons of `4 · 2ᵏ` sides in
their bases are to one another as the bases of the cones [Props. 12.6, 12.1, 12.2]. -/
theorem pyramids_as_circles (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hh : Space.dist t o = Space.dist t₁ o₁) (k : ℕ) {u w : ℕ → Space.Point}
    (ou : ∀ i, π.over ((stages C₁.1 k).v i) (u i))
    (ow : ∀ i, ρ.over ((stages C₂.1 k).v i) (w i)) :
    pyramidOn t (gonN k) u ∶ pyramidOn t₁ (gonN k) w ∷ disc α ∶ disc β := by
  have h₆ := proposition_6 (gonN k) (gonN k) u w (stages C₁.1 k).v (stages C₂.1 k).v
    (stages C₁.1 k).L (stages C₂.1 k).L t t₁ π ρ (Space.dist t o)
    ⟨⟨(Gon.inscribed (stages C₁.1 k).gon).1, ou⟩,
      ⟨(Gon.inscribed (stages C₂.1 k).gon).1, ow⟩, ⟨o, C₁.2.2, rfl⟩,
      ⟨o₁, C₂.2.2, hh.symm⟩⟩
  exact h₆.symm.trans (gons_as_circles C₁.1 C₂.1 (stages C₁.1 k).gon (stages C₂.1 k).gon)

/--
The first half of 12.11: the circle `α` is not to the circle `β` as the cone on `α` to a
solid `S` less than the cone on `β`. For if so, let pyramids be set up in the cone on `β`
on the square in it, and with the circumferences cut in half, and so on, until the
segments of the cone left are less than its excess over `S` [Prop. 10.1,
`exhaust_cone`]: the pyramid is greater than `S`. Let the similar polygon be inscribed in
`α`, and the pyramid set up on it: as the circle `α` is to the circle `β`, so polygon to
polygon [Props. 12.1, 12.2], and so pyramid to pyramid [Prop. 12.6]; so as the cone on
`α` is to `S`, so pyramid to pyramid [Prop. 5.11], and the pyramid in the cone on `α`
is greater than the cone [Prop. 5.14]: but it is less.
-/
theorem proposition_11_less (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hh : Space.dist t o = Space.dist t₁ o₁) (S : Volume)
    (hprop : disc α ∶ disc β ∷ cone t π α ∶ S) : ¬ size S < size (cone t₁ ρ β) := by
  intro hS
  obtain ⟨k, hk⟩ := exhaust_cone C₂ (size (cone t₁ ρ β) - size S) (sub_pos.mpr hS)
  obtain ⟨u, ou⟩ := exists_lift π (stages C₁.1 k).v
  obtain ⟨w, ow⟩ := exists_lift ρ (stages C₂.1 k).v
  have h₁ : size S < size (pyramidOn t₁ (gonN k) w) := by
    have := hk w ow
    have : volumeOf (cone t₁ ρ β) = size (cone t₁ ρ β) := rfl
    linarith
  have h₂ := (pyramids_as_circles C₁ C₂ hh k ou ow).trans hprop
  have h₃ := h₂.lt_first h₁
  exact absurd (cone_stage C₁ k u ou) (not_lt.mpr h₃.le)

end

section
variable {X Y X' Y' : Type} {K : Type} [Magnitude K] [Kind K] [Figure X K] [Figure Y K]
  [Figure X' K] [Figure Y' K]

/-- Parts have the same ratio as their triples [Prop. 5.15]. -/
theorem Proportional.of_triple {p : X} {q : Y} {p' : X'} {q' : Y'} (hp : 0 < size p)
    (hq : 0 < size q) (h₁ : size p' = 3 * size p) (h₂ : size q' = 3 * size q) :
    p ∶ q ∷ p' ∶ q' := by
  have r₁ : p ∶ q ∷ (⟨size p + size p⟩ : Sized K) ∶ (⟨size q + size q⟩ : Sized K) :=
    Proportional.of_double hp hq rfl rfl
  refine (Proportional.add r₁.symm (Proportional.refl hp hq) ?_ ?_).symm
  · show size p' = (size p + size p) + size p
    linarith
  · show size q' = (size q + size q) + size q
    linarith

end

/--
Cones and cylinders having the same height are to one another as their bases. The cones
have the apexes `t`, `t₁` and the cylinders the axes `to`, `t₁o₁`, on the circles `α`,
`β`. Let the circle `α` be to the circle `β` as the cone on `α` to a solid `S` (a fourth
proportional, a fact of the model). `S` is not less than the cone on `β`
(`proposition_11_less`). Nor greater: for then, inversely, the circle `β` is to the
circle `α` as `S` to the cone on `α`, that is, as the cone on `β` to a solid `T` less
than the cone on `α` [Prop. 5.14], which was shown impossible. So `S` is equal to the
cone on `β`. And the cylinders are three of the cones [Props. 12.10, 5.15].
-/
theorem proposition_11 : ∀ (t o t₁ o₁ : Space.Point) (π ρ : Space.Plane) (o' p' : Point)
    (α β : Circle), Cone t o π o' α ∧ Cone t₁ o₁ ρ p' β ∧
    Space.dist t o = Space.dist t₁ o₁ →
    disc α ∶ disc β ∷ cone t π α ∶ cone t₁ ρ β ∧
    disc α ∶ disc β ∷ cylinder t o π α ∶ cylinder t₁ o₁ ρ β := by
  rintro t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂, hh⟩
  -- the circles and the cones are magnitudes: the pyramids on the squares in them are
  obtain ⟨u, ou⟩ := exists_lift π (stages C₁.1 0).v
  obtain ⟨w, ow⟩ := exists_lift ρ (stages C₂.1 0).v
  obtain ⟨hp₁, hp₂, hα, hβ, -⟩ := pyramids_as_circles C₁ C₂ hh 0 ou ow
  have hc₁ : 0 < size (cone t π α) := lt_trans hp₁ (cone_stage C₁ 0 u ou)
  have hc₂ : 0 < size (cone t₁ ρ β) := lt_trans hp₂ (cone_stage C₂ 0 w ow)
  -- as the circle `α` is to the circle `β`, so let the cone on `α` be to `S`
  obtain ⟨S, hS⟩ := solid_fourth (mag (disc α) hα) (mag (disc β) hβ)
    (mag (cone t π α) hc₁)
  have hprop : disc α ∶ disc β ∷ cone t π α ∶ S := ⟨hα, hβ, hc₁, S.2, hS⟩
  have cones : disc α ∶ disc β ∷ cone t π α ∶ cone t₁ ρ β := by
    rcases lt_trichotomy (size S) (size (cone t₁ ρ β)) with hlt | heq | hgt
    · exact absurd hlt (proposition_11_less C₁ C₂ hh S hprop)
    · exact Proportional.of_size hprop rfl rfl rfl heq
    · -- inversely, and as `S` to the cone on `α`, so the cone on `β` to `T`
      obtain ⟨T, hT⟩ := volume_fourth S (mag (cone t π α) hc₁) (mag (cone t₁ ρ β) hc₂)
      have hT' : S ∶ cone t π α ∷ cone t₁ ρ β ∶ T := ⟨S.2, hc₁, hc₂, T.2, hT⟩
      have hTlt : size T < size (cone t π α) :=
        (Elements.Book5.proposition_14 hT).1 (show mag (cone t₁ ρ β) hc₂ < S from hgt)
      exact absurd hTlt (proposition_11_less C₂ C₁ hh.symm T (hprop.inv.trans hT'))
  refine ⟨cones, cones.trans (Proportional.of_triple hc₁ hc₂ ?_ ?_)⟩
  · exact proposition_10 t o π o' α C₁
  · exact proposition_10 t₁ o₁ ρ p' β C₂

end Elements.Book12
