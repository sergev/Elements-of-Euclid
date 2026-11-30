import Elements.Book7.Prop05

namespace Elements.Book7

/-- Euclid's argument: let `g` be `a - e` taken `n` times; `g` and `e` taken `n` times are
`a` taken `n` times [Prop. 7.5], so `g` is the remainder. -/
theorem proposition_7' {a e : ℕ} (n : ℕ) (hea : e ≤ a) : a * n - e * n = (a - e) * n := by
  have h := proposition_5' e (a - e) n
  rw [Nat.add_sub_cancel' hea] at h
  omega

/-- If `a` is that part of `b` that `e` taken away is of `f` taken away, then the
remainder `a - e` is the same part of the remainder `b - f`. -/
theorem proposition_7 {a b e f n : ℕ} (h₁ : PartOf a b n) (h₂ : PartOf e f n)
    (hea : e ≤ a) : PartOf (a - e) (b - f) n := by
  obtain ⟨hn, rfl⟩ := h₁
  obtain ⟨-, rfl⟩ := h₂
  exact ⟨hn, proposition_7' n hea⟩

end Elements.Book7
