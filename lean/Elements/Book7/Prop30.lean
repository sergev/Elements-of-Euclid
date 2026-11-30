import Elements.Book7.Prop24
import Elements.Book7.Prop29

namespace Elements.Book7

/-- If `a` and `b` make `b * a` by multiplying one another, and a prime number `d`
measures it, then `d` measures one of `a` and `b`. -/
theorem proposition_30 {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : PrimeNumber d)
    (h : d ∣ b * a) : d ∣ a ∨ d ∣ b := by
  -- let `d` not measure `a`
  by_cases hda : d ∣ a
  · exact Or.inl hda
  -- `a` and `d` are prime to one another [Prop. 7.29], and `d` measures `b * a`: it
  -- measures `b` [Props. 7.19–7.21]
  exact Or.inr (measures_of_primeTo ha hb (Nat.lt_of_succ_lt hd.1)
    (proposition_29 hd hda).symm h)

end Elements.Book7
