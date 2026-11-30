import Elements.Book9.Prop30

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- A number measuring an odd number is odd: an even number measures only even numbers
[Prop. 9.28]. -/
theorem OddNumber.of_measures {a d : ℕ} (ha : OddNumber a) (hd : d ∣ a) :
    OddNumber d := by
  obtain ⟨m, hm⟩ := hd
  rcases even_or_odd (pos_of_mul_left ha.1 hm) with h | h
  · exact absurd (hm ▸ h.mul (pos_of_mul_right ha.1 hm)) ha.2
  · exact h

/-- If an odd number `a` is prime to some number `b`, it is also prime to its double. -/
theorem proposition_31 {a b : ℕ} (ha : OddNumber a) (hb : 0 < b) (h : PrimeTo a b) :
    PrimeTo a (b + b) := by
  -- if not, some `d` measures them
  intro d hda hdb
  -- `a` is odd, so `d` is odd -- Missed by Euclid.
  -- `d`, odd, measures the even `b + b`, so it measures its half `b` [Prop. 9.30]; and
  -- it measures `a`: `a` and `b` are prime to one another
  exact h d hda (proposition_30 (ha.of_measures hda) hb hdb)

end Elements.Book9
