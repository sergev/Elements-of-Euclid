import Elements.Book10.Definitions2
import Elements.Book10.Prop013
import Elements.Book10.Prop017

namespace Elements.Book10

open Elements.Book5 Elements.Book5.Magnitude

/--
If a rectangle equal to the fourth part of the square on the lesser `a` of two unequal
lines, falling short by a square, is applied to the greater `l`, cutting it into `x` and
`y`, then `x` and `y` are incommensurable in length exactly when the square on `l` exceeds
the square on `a` by the square on a line incommensurable in length with `l`. The same
construction as 10.17, and its negation: Euclid's argument with 10.16 and 10.13 for 10.15
and 10.12 is not repeated.
-/
theorem proposition_18 {a l h x y : Length} (hal : a < l) (hh : h + h = a)
    (hxy : x + y = l) (hr : rect x y = sq h) :
    ¬ Commensurable x y ↔ ExceedsIncomm l a := by
  -- the excess is the same line [Prop. 10.13 lem.]: incommensurable with `l` exactly when
  -- `x`, `y` are not commensurable [Prop. 10.17]
  rw [exceedsIncomm_iff hal, proposition_17 hal hh hxy hr]

end Elements.Book10
