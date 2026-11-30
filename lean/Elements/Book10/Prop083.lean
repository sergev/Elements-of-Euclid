import Elements.Book10.Definitions2
import Elements.Book10.Prop036
import Elements.Book10.Prop042
import Elements.Book10.Prop079

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- Only one line, incommensurable in square with the whole and making with it the squares
medial and twice the rectangle rational, can be attached to that which makes with a
rational area a medial whole. The mirror of 10.46. -/
theorem proposition_83 {l x y x' y' : Length} (h : RationalMedialTerms ρ x y)
    (h' : RationalMedialTerms ρ x' y') (hl : l + y = x) (hl' : l + y' = x') :
    x = x' ∧ y = y' := by
  obtain ⟨-, hs, hr, -⟩ := h
  obtain ⟨-, hs', hr', -⟩ := h'
  exact eq_of_squares_eq_sub hl hl'
    (medial_add_rational_eq hs hs' hr'.twice hr.twice (squares_sub_eq hl hl'))

end Elements.Book10
