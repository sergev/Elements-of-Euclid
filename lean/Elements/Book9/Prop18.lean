import Elements.Book9.Lemmas

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- For three numbers `a`, `b`, `c`, a fourth proportional can be found exactly when `a`
measures `b` multiplying `c` [Prop. 7.19]. -/
theorem fourth_proportional_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ e, 0 < e ∧ a ∶ b ∷ c ∶ e) ↔ a ∣ c * b := by
  constructor
  · -- if found, `a` multiplying `e` makes `c * b` [Prop. 7.19], so `a` measures it
    rintro ⟨e, he, h⟩
    rw [Elements.Book7.proposition_19 ha hb hc he] at h
    exact ⟨e, by rw [← h, Elements.Book7.proposition_16 ha he]⟩
  · -- if `a` measures `c * b` according to `e`, then `a` multiplying `e` makes what `b`
    -- multiplying `c` makes, and as `a` is to `b`, so `c` is to `e` [Prop. 7.19]
    rintro ⟨e, he⟩
    have he0 := pos_of_mul_right (Nat.mul_pos hc hb) he
    refine ⟨e, he0, ?_⟩
    rw [Elements.Book7.proposition_19 ha hb hc he0, Elements.Book7.proposition_16 ha he0,
      he]

/--
For two given numbers `a`, `b`, to investigate whether a third proportional can be found:
it can exactly when `a` measures `b` multiplying itself.

Euclid first sets aside numbers prime to one another, for which there is none
[Prop. 9.16]; the criterion covers them (`a` prime to `b` measures `b * b` only if it is
the unit).
-/
theorem proposition_18 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ d, 0 < d ∧ a ∶ b ∷ b ∶ d) ↔ a ∣ b * b :=
  fourth_proportional_iff ha hb hb

end Elements.Book9
