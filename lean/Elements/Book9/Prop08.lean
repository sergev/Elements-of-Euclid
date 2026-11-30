import Elements.Book8.Prop22
import Elements.Book8.Prop23
import Elements.Book9.Lemmas

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- From a unit, the fourth is the number after the unit made into a cube: `a 1`
multiplying itself makes `a 2`, and multiplying `a 2` makes `a 3` [Def. 7.20]. -/
theorem unit_three {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (hn : 3 ≤ n) : a ⟨3, by omega⟩ = a 1 * a 1 * a 1 := by
  rw [unit_succ hcon h0 (k := 2) hn, unit_two hcon h0 (by omega)]

/-- From a unit, every second number after a square `a i` is square: three in a row are
continuously proportional, and the first is square, so the third is [Prop. 8.22]. -/
theorem squares_from {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (h1 : 1 < a 1) {i j : ℕ} (hj : j ≤ n) (hij : i ≤ j) (h : (j - i) % 2 = 0)
    (hs : SquareNumber (a ⟨i, by omega⟩)) : SquareNumber (a ⟨j, by omega⟩) := by
  have ha := unit_pos hcon h0 h1
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 * k := ⟨(j - i) / 2, by omega⟩
  clear h
  induction k with
  | zero => exact hs
  | succ k ih =>
    exact Elements.Book8.proposition_22 (ha _) (unit_one_lt hcon h0 h1 hj (by omega))
      (Continued.step ha hcon (k := i + 2 * k) hj) (ih (by omega) (by omega) hs)

/-- From a unit, every third number after a cube `a i` is cube: four in a row are
continuously proportional, and the first is cube, so the fourth is [Prop. 8.23]. -/
theorem cubes_from {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (h1 : 1 < a 1) {i j : ℕ} (hj : j ≤ n) (hij : i ≤ j) (h : (j - i) % 3 = 0)
    (hc : CubeNumber (a ⟨i, by omega⟩)) : CubeNumber (a ⟨j, by omega⟩) := by
  have ha := unit_pos hcon h0 h1
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 3 * k := ⟨(j - i) / 3, by omega⟩
  clear h
  induction k with
  | zero => exact hc
  | succ k ih =>
    exact Elements.Book8.proposition_23 (ha _) (ha _)
      (unit_one_lt hcon h0 h1 hj (by omega))
      (Continued.step ha hcon (k := i + 3 * k) (by omega))
      (Continued.step ha hcon (k := i + 3 * k + 1) hj) (ih (by omega) (by omega) hc)

/--
If any multitude of numbers `a 0`, …, `a n` are continuously proportional from a unit,
the third from the unit is square, and every second after it, `a (2 * k)`; the fourth is
cube, and every third after it, `a (3 * k)`; and the seventh is both, and every sixth
after it, `a (6 * k)`. The unit is the first, `a 0`; the number after it is a number.
Euclid shows the first of each and says "similarly": the induction is in `squares_from`
and `cubes_from`.
-/
theorem proposition_8 {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (h1 : 1 < a 1) :
    (∀ k (hk : 2 * k ≤ n), 0 < k → SquareNumber (a ⟨2 * k, by omega⟩)) ∧
    (∀ k (hk : 3 * k ≤ n), 0 < k → CubeNumber (a ⟨3 * k, by omega⟩)) ∧
    (∀ k (hk : 6 * k ≤ n), 0 < k →
      SquareNumber (a ⟨6 * k, by omega⟩) ∧ CubeNumber (a ⟨6 * k, by omega⟩)) := by
  -- the unit measures `a 1` as `a 1` measures `a 2`: `a 1` multiplying itself makes
  -- `a 2`, square [Defs. 7.15, 7.20]
  have hs : ∀ hn : 2 ≤ n, SquareNumber (a ⟨2, by omega⟩) := fun hn =>
    ⟨a 1, h1, unit_two hcon h0 hn⟩
  -- and `a 1` multiplying `a 2` makes `a 3`, cube [Def. 7.19]
  have hc : ∀ hn : 3 ≤ n, CubeNumber (a ⟨3, by omega⟩) := fun hn =>
    ⟨a 1, h1, unit_three hcon h0 hn⟩
  exact ⟨fun k hk hk0 => squares_from hcon h0 h1 hk (by omega) (by omega) (hs (by omega)),
    fun k hk hk0 => cubes_from hcon h0 h1 hk (by omega) (by omega) (hc (by omega)),
    fun k hk hk0 => ⟨squares_from hcon h0 h1 hk (by omega) (by omega) (hs (by omega)),
      cubes_from hcon h0 h1 hk (by omega) (by omega) (hc (by omega))⟩⟩

end Elements.Book9
