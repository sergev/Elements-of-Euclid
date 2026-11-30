import Elements.Book10.Definitions2
import Elements.Book10.Prop036
import Elements.Book10.Prop042

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- A first bimedial can be divided into its terms at one point only. -/
theorem proposition_43 {x y x' y' : Length} (h : FirstBimedialTerms ρ x y)
    (h' : FirstBimedialTerms ρ x' y') (he : x + y = x' + y') : x = x' ∧ y = y' := by
  obtain ⟨hx, -, hxy, hr, hyx⟩ := h
  obtain ⟨hx', -, hxy', hr', hyx'⟩ := h'
  -- twice the rectangles are rational, the squares medial [Props. 10.15, 10.23 corr.]:
  -- by whatever twice the one rectangle exceeds the other, so do the squares the other
  -- squares [Props. 2.4, 10.41 lem.], by a rational area; which is impossible [Prop.
  -- 10.26]
  exact eq_of_squares_eq hyx hyx' he (medial_add_rational_eq (hx.squares hxy.1)
    (hx'.squares hxy'.1) hr.twice hr'.twice (squares_add_eq he))

end Elements.Book10
