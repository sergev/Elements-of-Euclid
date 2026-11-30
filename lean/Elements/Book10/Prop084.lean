import Elements.Book10.Definitions2
import Elements.Book10.Prop036
import Elements.Book10.Prop044
import Elements.Book10.Prop079
import Elements.Book10.Prop081

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- Only one line, incommensurable in square with the whole and making with it the squares
medial, twice the rectangle medial and incommensurable with the squares, can be attached
to that which makes with a medial area a medial whole. The mirror of 10.47. -/
theorem proposition_84 {l x y x' y' : Length} (h : TwoMedialTerms ρ x y)
    (h' : TwoMedialTerms ρ x' y') (hl : l + y = x) (hl' : l + y' = x') :
    x = x' ∧ y = y' := by
  obtain ⟨-, hs, hr, hi, hyx⟩ := h
  obtain ⟨-, hs', hr', hi', hyx'⟩ := h'
  exact eq_of_squares_eq_sub hl hl' (medial_sub_medial_eq hs hs' hr.twice hr'.twice
    (incomm_twice hi) (incomm_twice hi') (twice_rect_lt_squares hyx)
    (twice_rect_lt_squares hyx') (squares_sub_eq hl hl'))

end Elements.Book10
