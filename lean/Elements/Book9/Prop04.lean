import Elements.Book8.Prop19
import Elements.Book9.Prop03

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- Cube numbers are similar solid numbers: two numbers fall between them
[Prop. 8.19]. -/
theorem fallBetween_cubes {a b : ℕ} (ha : CubeNumber a) (hb : CubeNumber b) :
    FallBetween 2 a b := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  exact (Elements.Book8.proposition_19 hc0 hc0 hc0 hd0 hd0 hd0 (proportion_self c d)
    (proportion_self c d)).1

/-- If a cube number `a` multiplies another cube number `b`, the number made is cube. -/
theorem proposition_4 {a b : ℕ} (ha : CubeNumber a) (hb : CubeNumber b) :
    CubeNumber (b * a) := by
  have ha1 := one_lt_of_cube ha
  have hb1 := one_lt_of_cube hb
  -- let `a` multiplying itself make `d`, cube [Prop. 9.3]; as `a` is to `b`, so `d` is to
  -- `c` [Prop. 7.17]
  have h17 := Elements.Book7.proposition_17 (a := a) (b := a) (c := b) (by omega)
    (by omega) (by omega)
  -- two numbers fall between `a` and `b` [Prop. 8.19], and so between `d` and `c`
  -- [Prop. 8.8]; and `d` is cube, so `c` is cube [Prop. 8.23]
  exact cube_of_fallBetween (Elements.Book8.proposition_8 (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (by omega) (by omega)) (fallBetween_cubes ha hb) h17)
    (one_lt_mul ha1 (by omega)) (proposition_3 ha)

end Elements.Book9
