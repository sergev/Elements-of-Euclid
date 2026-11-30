import Elements.Book10.Definitions2
import Elements.Book10.Prop036
import Elements.Book10.Prop042
import Elements.Book10.Prop044

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- The square root of two medial areas can be divided into its terms at one point
only. -/
theorem proposition_47 {x y x' y' : Length} (h : TwoMedialTerms ρ x y)
    (h' : TwoMedialTerms ρ x' y') (he : x + y = x' + y') : x = x' ∧ y = y' := by
  obtain ⟨-, hs, hr, hi, hyx⟩ := h
  obtain ⟨-, hs', hr', hi', hyx'⟩ := h'
  -- the squares and twice the rectangles are medial, and incommensurable [Prop. 10.6,
  -- 10.13]: applied to a rational line, each pair makes a binomial as breadth, divided at
  -- two points; which is impossible [Prop. 10.42]
  exact eq_of_squares_eq hyx hyx' he (medial_add_medial_eq hs hs' hr.twice hr'.twice
    (incomm_twice hi) (incomm_twice hi') (twice_rect_lt_squares hyx)
    (twice_rect_lt_squares hyx') (squares_add_eq he))

end Elements.Book10
