import Elements.Book9.Prop04

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- If a cube number `a` multiplying some number `b` makes a cube number, the number
multiplied is cube. `b` is a number, greater than the unit. -/
theorem proposition_5 {a b : ℕ} (hb : 1 < b) (ha : CubeNumber a)
    (hc : CubeNumber (b * a)) : CubeNumber b := by
  have ha1 := one_lt_of_cube ha
  -- let `a` multiplying itself make `d`, cube [Prop. 9.3]; as `a` is to `b`, so `d` is to
  -- `c` [Prop. 7.17]
  have h17 := Elements.Book7.proposition_17 (a := a) (b := a) (c := b) (by omega)
    (by omega) (by omega)
  -- two numbers fall between `d` and `c` [Prop. 8.19], and so between `a` and `b`
  -- [Prop. 8.8]; and `a` is cube, so `b` is cube [Prop. 8.23]
  exact cube_of_fallBetween (Elements.Book8.proposition_8 (by omega) (by omega)
    (fallBetween_cubes (proposition_3 ha) hc) h17.symm) hb ha

end Elements.Book9
