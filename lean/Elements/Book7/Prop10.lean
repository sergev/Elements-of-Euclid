import Elements.Book7.Prop09

namespace Elements.Book7

/--
If `a` is parts of `c`, and `d` is the same parts of `f`, then, alternately, whichever
parts, or part, `a` is of `d`, `c` is the same parts, or part, of `f`: `a ∶ d ∷ c ∶ f`.
-/
theorem proposition_10 {a c d f m n : ℕ} (ha : 0 < a) (hd : 0 < d) (h₁ : PartsOf a c m n)
    (h₂ : PartsOf d f m n) : a ∶ d ∷ c ∶ f := by
  -- `a` divided into the `m` parts `x` of `c`, and `d` into the parts `y` of `f`
  obtain ⟨-, -, x, rfl, rfl⟩ := h₁
  obtain ⟨-, -, y, rfl, rfl⟩ := h₂
  have hx := pos_of_mul_left ha rfl
  have hy := pos_of_mul_left hd rfl
  -- as `x` is to `y`, so is `c` to `f` [Prop. 7.9], and so is `a` to `d` [Props. 7.5,
  -- 7.6]; so they are as one another -- Missed by Euclid.
  exact proportion_trans ha hd hx hy (proposition_9' m hx hy).symm (proposition_9' n hx hy)

end Elements.Book7
