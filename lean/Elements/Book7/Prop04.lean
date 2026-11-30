import Elements.Book7.Prop02

namespace Elements.Book7

/-- Any number `b` is either part or parts of any greater number `a`. -/
theorem proposition_4 {a b : ℕ} (hb : 1 < b) (hba : b < a) :
    (∃ n, PartOf b a n) ∨ (∃ m n, PartsOf b a m n) := by
  by_cases hm : b ∣ a
  · -- `b` measures `a`: it is part of it
    obtain ⟨n, rfl⟩ := hm
    exact Or.inl ⟨n, one_lt_of_lt_mul hba, rfl⟩
  · -- the remainder `d` of the process of 7.1 measures `a` and `b` [Prop. 7.2]: their
    -- greatest common measure, or the unit if they are prime to one another
    obtain ⟨⟨n, hn⟩, ⟨m, hm'⟩⟩ := remainder_measures a b
    generalize remainder a b = d at hn hm'
    -- `b` divided into `m` numbers equal to `d`, each a part of `a`
    refine Or.inr ⟨m, n, ?_, ?_, d, hm', hn⟩
    · rcases m with _ | _ | m
      · rw [Nat.mul_zero] at hm'
        omega
      · rw [Nat.mul_one] at hm'
        exact absurd ⟨n, hm' ▸ hn⟩ hm
      · omega
    · exact Nat.lt_of_mul_lt_mul_left (hm' ▸ hn ▸ hba)

end Elements.Book7
