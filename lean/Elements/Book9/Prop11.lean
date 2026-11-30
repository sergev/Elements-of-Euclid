import Elements.Book7.Prop15
import Elements.Book9.Lemmas

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/--
Corollary: the number according to which it measures is as far from the measured as the
measuring is from the unit: `a i` measures `a j` according to `a (j - i)`.

Euclid's argument in 9.11: as the unit is to `a i`, so `a (j - i)` is to `a j`
[Prop. 9.8's step, via equality]; so the unit measures `a (j - i)` as many times as `a i`
measures `a j` [Prop. 7.15].
-/
theorem proposition_11_corollary {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a)
    (h0 : a 0 = 1) (h1 : 1 < a 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    a ⟨j, by omega⟩ = a ⟨i, by omega⟩ * a ⟨j - i, by omega⟩ := by
  have ha := unit_pos hcon h0 h1
  -- as the unit is to `a i`, so `a (j - i)` is to `a j`
  have h := continued_ratio ha hcon 0 i (j - i) j
  rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, h0] at h
  -- the unit measures `a i` according to its units, and `a (j - i)` measures `a j` as
  -- many times [Def. 7.20]; alternately, the unit measures `a (j - i)` as many times as
  -- `a i` measures `a j` [Prop. 7.15]
  obtain ⟨m, hm, hjm⟩ := Elements.Book7.proposition_15 (ha _) (ha _)
    (Nat.one_mul _).symm (eq_mul_of_unit h)
  rw [Nat.one_mul] at hm
  rw [hjm, hm]

/-- If any multitude of numbers are continuously proportional from a unit, a lesser
measures a greater according to one of the proportional numbers. -/
theorem proposition_11 {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (h1 : 1 < a 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ k : Fin (n + 1), a ⟨j, by omega⟩ = a ⟨i, by omega⟩ * a k :=
  ⟨_, proposition_11_corollary hcon h0 h1 hij hj⟩

end Elements.Book9
