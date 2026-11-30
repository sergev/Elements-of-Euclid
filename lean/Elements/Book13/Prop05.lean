import Elements.Book13.Lemmas

namespace Elements.Book13

open Elements.Book6

set_option maxHeartbeats 1000000 in
/-- If `ab` is cut in extreme and mean ratio at `c`, `ac` the greater piece, and `ad`
equal to `ac` is added, `db` is cut in extreme and mean ratio at `a`, and `ab` is the
greater piece. The square `AE` on `ab` with its figure (Prop. 2.4), and `DK`, the
rectangle on `bd`, `da` (Book 2's `rectangle_on'`). -/
theorem proposition_5 : ∀ (a b c d : Point),
    extremeMeanRatio a b c ∧ between d a b ∧ |(a─d)| = |(a─c)| →
    extremeMeanRatio b d a ∧ |(a─d)| < |(b─a)| := by
  rintro a b c d ⟨⟨hb, hp⟩, hd, hh⟩
  -- the rectangle on `ab`, `bc` is the square on `ac` [Def. 6.3, Prop. 6.17]
  have h17 := proposition_17 a b a c c b hp
  -- the square `AE` on `ab`: `CH` on `ac`, `HE`, and the rectangle on `ab`, `bc`
  obtain ⟨d₁, e₁, f₁, g₁, h₁, k₁, hAE, hCH, hCK, hAG, hHE, hCE, hsum, -, -⟩ :=
    Elements.Book2.proposition_4_figure a b c hb
  -- `DK`, the rectangle on `bd`, `da`
  euclid_apply line_from_points b d as BD
  have hda : d ≠ a := by euclid_finish
  obtain ⟨x, y, -, -, -, -, -, -, -, -, -, -, -, hDK⟩ :=
    Elements.Book2.rectangle_on' b d d a BD ⟨by euclid_finish, hda⟩
  have q₁ : |(d─a)| + |(a─b)| = |(d─b)| := between_if d a b hd
  have q₂ : |(a─c)| + |(c─b)| = |(a─b)| := between_if a c b hb
  have q₃ : |(d─a)| = |(a─d)| := segment_symmetric d a
  have q₄ : |(b─d)| = |(d─b)| := segment_symmetric b d
  have q₅ : |(b─c)| = |(c─b)| := segment_symmetric b c
  -- `CE` is equal to `CH`, `HE` to `CE` [Prop. 1.43], and `DH`, the square on `da`, to
  -- `HC`: so `DH` is equal to `HE`
  have s₁ : ▱ h₁:k₁:a:b = ▱ d₁:f₁:h₁:g₁ := by rw [hCE, hCH, q₅]; exact h17
  have s₂ : |(d─a)| * |(d─a)| = ▱ d₁:f₁:h₁:g₁ := by rw [hCH, q₃, hh]
  -- with `HB`, `DK` is equal to `AE`: the rectangle on `bd`, `da` is the square on `ab`
  have s₃ : |(b─d)| * |(d─a)| = |(a─b)| * |(a─b)| := by
    have : ▱ x:y:b:d = ▱ d₁:e₁:a:b := by
      rw [hDK, hAE, q₄, ← q₁, ← q₂, q₃, hh]
      linear_combination -h17 - |(c─b)| * q₂
    rw [← hDK, ← hAE]; exact this
  -- as `db` to `ba`, so `ba` to `ad` [Prop. 6.17]
  have hbd : b ≠ d := by euclid_finish
  have hba : b ≠ a := by euclid_finish
  have had : a ≠ d := by euclid_finish
  have q₆ : |(b─a)| = |(a─b)| := segment_symmetric b a
  refine ⟨⟨by euclid_finish, proposition_17' b d b a a d ⟨hbd, hba, had, ?_⟩⟩, ?_⟩
  · rw [q₆, ← q₃]; exact s₃
  -- `db` is greater than `ba`, so `ba` than `ad` [Prop. 5.14]
  have : 0 < |(a─d)| := by euclid_finish
  have : |(a─b)| < |(b─d)| := by linarith
  by_contra hn
  have t₁ : |(a─b)| * |(a─b)| ≤ |(a─b)| * |(a─d)| :=
    mul_le_mul_of_nonneg_left (q₆ ▸ not_lt.mp hn) (by euclid_finish)
  have t₂ : |(a─b)| * |(a─d)| < |(b─d)| * |(a─d)| := mul_lt_mul_of_pos_right ‹_› ‹_›
  rw [q₃] at s₃
  linarith

end Elements.Book13
