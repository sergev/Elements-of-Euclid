import Elements.Book8.Prop12

namespace Elements.Book8

open Elements.Book7

/-- Euclid's step in 8.13: if `a ∶ b ∷ c ∶ d`, their squares are proportional. `a * a`,
`b * a`, `b * b` are continuously proportional in the ratio of `a` to `b`, and `c * c`,
`d * c`, `d * d` in that of `c` to `d`, the same; so, via equality, as `a * a` is to
`b * b`, so `c * c` to `d * d` [Prop. 7.14]. -/
theorem squares_proportion {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a ∶ b ∷ c ∶ d) : a * a ∶ b * b ∷ c * c ∶ d * d := by
  obtain ⟨h₁, h₂⟩ := squares_continued ha hb
  obtain ⟨h₃, h₄⟩ := squares_continued hc hd
  have p₁ := Nat.mul_pos ha ha
  have p₂ := Nat.mul_pos hb ha
  have p₃ := Nat.mul_pos hb hb
  exact Elements.Book7.proposition_14' p₁ p₂ p₃ (Nat.mul_pos hc hc) (Nat.mul_pos hd hc)
    (Nat.mul_pos hd hd) (proportion_through p₁ p₂ ha hb hc hd h₁ h h₃)
    (proportion_through p₂ p₃ ha hb hc hd h₂ h h₄)

/-- The same for cubes, with four numbers each: `a * a * a`, `b * a * a`, `b * a * b`,
`b * b * b` in the ratio of `a` to `b`, and the same for `c`, `d` [Props. 8.12,
7.14]. -/
theorem cubes_proportion {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a ∶ b ∷ c ∶ d) :
    a * a * a ∶ b * b * b ∷ c * c * c ∶ d * d * d := by
  obtain ⟨h₁, h₂, h₃⟩ := cubes_continued ha hb
  obtain ⟨h₄, h₅, h₆⟩ := cubes_continued hc hd
  have p₁ := Nat.mul_pos (Nat.mul_pos ha ha) ha
  have p₂ := Nat.mul_pos (Nat.mul_pos hb ha) ha
  have p₃ := Nat.mul_pos (Nat.mul_pos hb ha) hb
  have p₄ := Nat.mul_pos (Nat.mul_pos hb hb) hb
  have q₁ := Nat.mul_pos (Nat.mul_pos hc hc) hc
  have q₂ := Nat.mul_pos (Nat.mul_pos hd hc) hc
  have q₃ := Nat.mul_pos (Nat.mul_pos hd hc) hd
  have q₄ := Nat.mul_pos (Nat.mul_pos hd hd) hd
  -- each of the one is to the next as each of the other to the next
  exact Elements.Book7.proposition_14' p₁ p₃ p₄ q₁ q₃ q₄
    (Elements.Book7.proposition_14' p₁ p₂ p₃ q₁ q₂ q₃
      (proportion_through p₁ p₂ ha hb hc hd h₁ h h₄)
      (proportion_through p₂ p₃ ha hb hc hd h₂ h h₅))
    (proportion_through p₃ p₄ ha hb hc hd h₃ h h₆)

/--
If there are any multitude whatsoever of continuously proportional numbers `a`, and each
makes some number by multiplying itself, the numbers created are continuously
proportional; and so are those the original numbers make by multiplying the created.
Euclid takes three numbers and says "similarly"; each pair is the same step, so the
statement is for any multitude.
-/
theorem proposition_13 {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hc : Continued a) :
    Continued (fun i => a i * a i) ∧ Continued (fun i => a i * a i * a i) :=
  ⟨fun i => squares_proportion (ha _) (ha _) (ha 0) (ha 1) (hc i),
    fun i => cubes_proportion (ha _) (ha _) (ha 0) (ha 1) (hc i)⟩

end Elements.Book8
