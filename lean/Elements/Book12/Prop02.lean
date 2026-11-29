import Elements.Book12.Prop01

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/--
Lemma: if an area `S` is greater than the circle `β`, then as `S` is to the circle `α`,
so is `β` to some area `T` less than `α`. "Let it be contrived": the fourth proportional
`T` is a fact of the model (`Area.fourth`), which Euclid assumes; it is less than `α`
[Prop. 5.14].
-/
theorem proposition_2_lemma : ∀ (α β : Circle) (S : Area),
    0 < size (disc α) ∧ size (disc β) < size S ∧ 0 < size (disc β) →
    ∃ T : Area, S ∶ disc α ∷ disc β ∶ T ∧ size T < size (disc α) := by
  rintro α β S ⟨hα, hlt, hβ⟩
  obtain ⟨T, hT⟩ := Area.fourth S (mag (disc α) hα) (mag (disc β) hβ)
  refine ⟨T, ⟨S.2, hα, hβ, T.2, hT⟩, ?_⟩
  have h₁ : mag (disc β) hβ < S := hlt
  exact (Elements.Book5.proposition_14 hT).1 h₁

/--
The first half of 12.2: the square on `bd` is not to the square on `fh` as the circle
`α` to an area `S` less than the circle `β`. For if so, cutting the circumferences of
`β` in half continually, there is left a polygon `w` in `β` greater than `S` [Prop.
10.1, `exhaust_circle`]. Let the similar polygon `v` be inscribed in `α`: as the square
on `bd` is to the square on `fh`, so is `v` to `w` [Prop. 12.1], so as the circle `α` is
to `S`, so is `v` to `w` [Prop. 5.11]; and `w` is greater than `S`, so `v` is greater
than the circle `α` [Props. 5.16, 5.14]: but it is less, being inscribed in it.
-/
theorem proposition_2_less : ∀ (α β : Circle) (o b d x y p f h z u : Point)
    (BD DX XY YB FH HZ ZU UF : Line) (S : Area),
    o.isCentre α ∧ b.onCircle α ∧ d.onCircle α ∧ between b o d ∧
    p.isCentre β ∧ f.onCircle β ∧ h.onCircle β ∧ between f p h ∧
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF ∧
    □b:d:x:y ∶ □f:h:z:u ∷ disc α ∶ S → ¬ size S < size (disc β) := by
  rintro α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF S
    ⟨ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂, hprop⟩ hS
  -- let the square be inscribed in `β`, and the circumferences cut in half, and so on,
  -- until the segments left are less than the excess of the circle over `S`
  obtain ⟨k, w, M, hw, -, hrem⟩ := exhaust_circle hp (size (disc β) - size S)
    (sub_pos.mpr hS)
  have h₁ : size S < size (polygon (gonN k) w) := by
    have : areaOf (disc β) = size (disc β) := rfl
    linarith
  -- the polygon similar to it in `α`
  obtain ⟨v, L, hv, hlt⟩ := exists_gon ho k
  have h₂ := proposition_1 (gonN k) v w L M α β o b d x y p f h z u BD DX XY YB FH HZ ZU
    UF ⟨hv.inscribed, hw.inscribed, Gon.similar ho hp hv hw, ho, hb, hd, hbd, hp, hf, hh,
      hfh, S₁, S₂⟩
  -- as the circle `α` is to `S`, so is the polygon in `α` to the polygon in `β`
  have h₃ : polygon (gonN k) v ∶ polygon (gonN k) w ∷ disc α ∶ S := h₂.trans hprop
  -- the polygon in `β` is greater than `S`: so that in `α` is greater than the circle
  have h₄ := h₃.lt_first h₁
  -- but also less
  exact absurd hlt (not_lt.mpr h₄.le)

/--
Circles are to one another as the squares on their diameters: `bd`, `fh` are diameters
of `α`, `β`, with the squares `bdxy`, `fhzu` on them. Let the square on `bd` be to the
square on `fh` as the circle `α` to an area `S` (a fourth proportional, a fact of the
model). `S` is not less than the circle `β` (`proposition_2_less`). Nor greater: for
then, inversely, the square on `fh` is to the square on `bd` as `S` to `α`, that is, as
`β` to an area `T` less than `α` (the lemma), which was shown impossible. So `S` is equal
to `β`.
-/
theorem proposition_2 : ∀ (α β : Circle)
    (o b d x y p f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    o.isCentre α ∧ b.onCircle α ∧ d.onCircle α ∧ between b o d ∧
    p.isCentre β ∧ f.onCircle β ∧ h.onCircle β ∧ between f p h ∧
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF →
    disc α ∶ disc β ∷ □b:d:x:y ∶ □f:h:z:u := by
  rintro α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF
    ⟨ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂⟩
  -- the squares and the circles are magnitudes: the squares in the circles are
  obtain ⟨v, L, hv, hvlt⟩ := exists_gon ho 0
  obtain ⟨w, M, hw, hwlt⟩ := exists_gon hp 0
  obtain ⟨hpv, hpw, hq₁, hq₂, -⟩ := proposition_1 (gonN 0) v w L M α β o b d x y p f h z
    u BD DX XY YB FH HZ ZU UF ⟨hv.inscribed, hw.inscribed, Gon.similar ho hp hv hw, ho,
      hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂⟩
  have hα : 0 < size (disc α) := lt_trans hpv hvlt
  have hβ : 0 < size (disc β) := lt_trans hpw hwlt
  -- as the square on `bd` is to the square on `fh`, so let the circle `α` be to `S`
  obtain ⟨S, hS⟩ := Area.fourth (mag (□b:d:x:y) hq₁) (mag (□f:h:z:u) hq₂)
    (mag (disc α) hα)
  have hprop : □b:d:x:y ∶ □f:h:z:u ∷ disc α ∶ S := ⟨hq₁, hq₂, hα, S.2, hS⟩
  rcases lt_trichotomy (size S) (size (disc β)) with hlt | heq | hgt
  · -- `S` is not less than the circle `β`
    exact absurd hlt (proposition_2_less α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF S
      ⟨ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂, hprop⟩)
  · -- so it is equal to it
    exact (Proportional.of_size hprop rfl rfl rfl heq).symm
  · -- nor greater: inversely, as the square on `fh` to the square on `bd`, so `S` to
    -- `α`, and so `β` to an area `T` less than `α` [Lemma, Prop. 5.11]
    obtain ⟨T, hT, hTlt⟩ := proposition_2_lemma α β S ⟨hα, hgt, hβ⟩
    exact absurd hTlt (proposition_2_less β α p f h z u o b d x y FH HZ ZU UF BD DX XY YB
      T ⟨hp, hf, hh, hfh, ho, hb, hd, hbd, S₂, S₁, hprop.inv.trans hT⟩)

end Elements.Book12
