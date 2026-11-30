import Elements.Book12.Prop01

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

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
  obtain ⟨k, w, M, hw, -, hrem⟩ := exhaust_circle areaLike hp (size (disc β) - size S)
    (sub_pos.mpr hS)
  have h₁ : size S < size (polygon (gonN k) w) := by
    have : areaOf (disc β) = size (disc β) := rfl
    linarith
  -- the polygon similar to it in `α`
  obtain ⟨v, L, hv, hlt⟩ := exists_gon areaLike ho k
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
`β` to an area `T` less than `α` [Props. 5.11, 5.14], which was shown impossible. So `S`
is equal to `β` (`reductio`).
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
  obtain ⟨v, L, hv, hvlt⟩ := exists_gon areaLike ho 0
  obtain ⟨w, M, hw, hwlt⟩ := exists_gon areaLike hp 0
  obtain ⟨hpv, hpw, hq₁, hq₂, -⟩ := proposition_1 (gonN 0) v w L M α β o b d x y p f h z
    u BD DX XY YB FH HZ ZU UF ⟨hv.inscribed, hw.inscribed, Gon.similar ho hp hv hw, ho,
      hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂⟩
  have hα : 0 < size (disc α) := lt_trans hpv hvlt
  have hβ : 0 < size (disc β) := lt_trans hpw hwlt
  -- as the square on `bd` is to the square on `fh`, so let the circle `α` be to `S`
  obtain ⟨S, hS⟩ := Area.fourth (mag (□b:d:x:y) hq₁) (mag (□f:h:z:u) hq₂)
    (mag (disc α) hα)
  refine reductio hα hβ (P := fun S => □b:d:x:y ∶ □f:h:z:u ∷ disc α ∶ S)
    ⟨S, hq₁, hq₂, hα, S.2, hS⟩
    (fun S r => proposition_2_less α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF S
      ⟨ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂, r⟩)
    (fun T r => proposition_2_less β α p f h z u o b d x y FH HZ ZU UF BD DX XY YB T
      ⟨hp, hf, hh, hfh, ho, hb, hd, hbd, S₂, S₁, r⟩)
    (fun _ _ r r' => r.inv.trans r') (fun _ r e => (Proportional.of_size r rfl rfl rfl e).symm)

end Elements.Book12
