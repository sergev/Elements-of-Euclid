import Elements.Book9.Prop29

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- If an odd number `a` measures an even number `h + h`, it also measures its half
`h`. -/
theorem proposition_30 {a h : ℕ} (ha : OddNumber a) (hh : 0 < h) (hab : a ∣ h + h) :
    a ∣ h := by
  -- let `a` measure `b` according to `c`
  obtain ⟨c, hc⟩ := hab
  -- `c` is not odd: else `b` is made by odd numbers, and is odd [Prop. 9.29]
  have hce : EvenNumber c := by
    rcases even_or_odd (pos_of_mul_right (by omega) hc) with h' | h'
    · exact h'
    · exact absurd ⟨h, hh, hc.symm⟩ (proposition_29 h' ha).2
  -- so `a` measures `b` an even number of times, and its half half as many
  obtain ⟨k, -, rfl⟩ := hce
  exact ⟨k, by rw [Nat.mul_add] at hc; omega⟩

end Elements.Book9
