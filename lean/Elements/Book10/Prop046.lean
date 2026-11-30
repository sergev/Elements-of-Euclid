import Elements.Book10.Definitions2
import Elements.Book10.Prop036
import Elements.Book10.Prop042

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- The square root of a rational plus a medial area can be divided into its terms at one
point only. -/
theorem proposition_46 {x y x' y' : Length} (h : RationalMedialTerms ρ x y)
    (h' : RationalMedialTerms ρ x' y') (he : x + y = x' + y') : x = x' ∧ y = y' := by
  obtain ⟨-, hs, hr, hyx⟩ := h
  obtain ⟨-, hs', hr', hyx'⟩ := h'
  -- twice the rectangles are rational, the squares medial: by whatever twice the one
  -- rectangle exceeds the other, the other squares exceed the squares [Prop. 2.4], by a
  -- rational area; which is impossible [Prop. 10.26]
  exact eq_of_squares_eq hyx hyx' he
    (medial_add_rational_eq hs hs' hr.twice hr'.twice (squares_add_eq he))

end Elements.Book10
