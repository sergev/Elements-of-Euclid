import Elements.Book8.Prop08
import Elements.Book8.Prop23
import Elements.Book9.Lemmas

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- If two numbers fall between a cube number `a` and a number `b`, then `b` is cube
[Prop. 8.23]. -/
theorem cube_of_fallBetween {a b : ℕ} (h : FallBetween 2 a b) (hb : 1 < b)
    (ha : CubeNumber a) : CubeNumber b := by
  obtain ⟨-, -, x, y, hx, hy, h₁, h₂⟩ := h.two
  exact Elements.Book8.proposition_23 hx hy hb h₁ h₂ ha

/-- If a cube number multiplies itself, the number made is cube. -/
theorem proposition_3 {a : ℕ} (ha : CubeNumber a) : CubeNumber (a * a) := by
  have ha1 := one_lt_of_cube ha
  have ha' := ha
  obtain ⟨c, hc, rfl⟩ := ha
  have hc0 : 0 < c := by omega
  have hd : 0 < c * c := Nat.mul_pos hc0 hc0
  -- as the unit is to `c`, so `c` is to `d = c * c`, and `d` to `a = d * c` [Def. 7.20]:
  -- two numbers fall between the unit and `a`
  have h₁ := unit_proportion c hc0
  have h₂ := unit_proportion (c * c) hc0
  have hfall := fallBetween_two Nat.one_pos hc0 hd (by omega) h₁
    (proportion_trans hc0 hd Nat.one_pos hc0 h₁.symm h₂)
  -- as the unit is to `a`, so `a` is to `b = a * a`: two fall between `a` and `b`
  -- [Prop. 8.8]; and `a` is cube, so `b` is cube [Prop. 8.23]
  exact cube_of_fallBetween (Elements.Book8.proposition_8 (by omega)
    (Nat.mul_pos (by omega) (by omega)) hfall (unit_proportion _ (by omega)))
    (one_lt_mul ha1 (by omega)) ha'

end Elements.Book9
