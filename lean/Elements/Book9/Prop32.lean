import Elements.Book9.Prop13

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/--
Each of the numbers doubled from a dyad is even-times-even only: not even-times-odd.
The dyad is `powers 1 2 1`, and Euclid's numbers are those after it, `powers 1 2 n` with
`2 ≤ n`.
-/
theorem proposition_32 {n : ℕ} (hn : 2 ≤ n) :
    EvenTimesEven (powers 1 2 n (Fin.last n)) ∧
      ¬ EvenTimesOdd (powers 1 2 n (Fin.last n)) := by
  obtain ⟨hcon, h0, h1⟩ := powers_two_continued n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · -- it is doubled from a dyad: the one before it, even, taken twice [Def. 7.8]
    rw [powers_last]
    exact ⟨_, 2, powers_two_even (Fin.last m) (by simp only [Fin.val_last]; omega),
      ⟨1, Nat.one_pos, rfl⟩, rfl⟩
  · -- the last is measured by none but the numbers doubled from the unit, the dyad
    -- being prime [Prop. 9.13]; and they are all even, but the unit
    rintro ⟨e, f, -, hf, hf1, hef⟩
    have hp : PrimeNumber (powers 1 2 (m + 1) 1) := by rw [h1 (by omega)]; exact prime_two
    have hpos := powers_pos Nat.one_pos (show 0 < 2 by omega) (m + 1) (Fin.last _)
    obtain ⟨i, rfl⟩ := proposition_13 hcon h0 hp ⟨e, by
      rw [hef, Elements.Book7.proposition_16 hf.1 (pos_of_mul_left hpos hef)]⟩
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · rw [show i = 0 from Fin.ext hi, h0] at hf1; omega
    · exact hf.2 (powers_two_even i hi)

end Elements.Book9
