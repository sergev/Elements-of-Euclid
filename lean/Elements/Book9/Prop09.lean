import Elements.Book9.Prop03
import Elements.Book9.Prop08

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/--
If any multitude of numbers are continuously proportional from a unit, and the number
after the unit is square, all the rest are square; and if it is cube, all the rest are
cube. Euclid takes each from the one two places (three places) before it, by 8.22
(8.23), and says "similarly": `squares_from`, `cubes_from`.
-/
theorem proposition_9 {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1) :
    (SquareNumber (a 1) → ∀ k (hk : k ≤ n), 0 < k → SquareNumber (a ⟨k, by omega⟩)) ∧
    (CubeNumber (a 1) → ∀ k (hk : k ≤ n), 0 < k → CubeNumber (a ⟨k, by omega⟩)) := by
  constructor
  · intro hs k hk hk0
    have h1 := one_lt_of_square hs
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · -- the third from the unit is square [Prop. 9.8], and every second after it
      exact squares_from hcon h0 h1 (i := 2) hk (by omega) (by omega)
        ((proposition_8 hcon h0 h1).1 1 (by omega) Nat.one_pos)
    · -- `a 1` is square, and every second after it
      exact squares_from hcon h0 h1 (i := 1) hk (by omega) (by omega)
        (by rwa [fin_one_eq (by omega)])
  · intro hc k hk hk0
    have h1 := one_lt_of_cube hc
    obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    · -- the fourth from the unit is cube [Prop. 9.8], and every third after it
      exact cubes_from hcon h0 h1 (i := 3) hk (by omega) (by omega)
        ((proposition_8 hcon h0 h1).2.1 1 (by omega) Nat.one_pos)
    · -- `a 1` is cube, and every third after it
      exact cubes_from hcon h0 h1 (i := 1) hk (by omega) (by omega)
        (by rwa [fin_one_eq (by omega)])
    · -- `a 1` multiplying itself makes `a 2`, so it is cube [Prop. 9.3], and every third
      -- after it
      exact cubes_from hcon h0 h1 (i := 2) hk (by omega) (by omega)
        (by rw [unit_two hcon h0 (by omega)]; exact proposition_3 hc)

end Elements.Book9
