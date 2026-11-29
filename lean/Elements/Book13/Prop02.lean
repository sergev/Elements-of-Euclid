import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book6

/-- Double the piece `ac` is greater than the rest `cb`. If not, the square on `cb` would
be at least four times the square on `ca`, and the squares on `bc`, `ca` together at
least five times, that is, the square on `ba`; impossible [Prop. 2.4]. -/
theorem proposition_2_lemma : ∀ (a b c : Point),
    between a c b ∧ |(a─b)| * |(a─b)| = 5 * (|(a─c)| * |(a─c)|) →
    |(c─b)| < |(a─c)| + |(a─c)| := by
  rintro a b c ⟨hb, h5⟩
  have h₄ := Elements.Book2.proposition_4 a b c hb
  have : 0 < |(a─c)| := by euclid_finish
  have : 0 < |(c─b)| := by euclid_finish
  by_contra hn
  nlinarith

set_option maxHeartbeats 1000000 in
/-- If the square on `ab` is five times the square on its piece `ac`, and `cd`, double
`ac`, is cut in extreme and mean ratio, the greater piece is `cb`, the rest of `ab`. The
squares `AF` on `ab`, with its figure (Prop. 2.4), and `CG` on `cd`, cut by `BE`
(Prop. 2.2). -/
theorem proposition_2 : ∀ (a b c d : Point),
    between a c b ∧ |(a─b)| * |(a─b)| = 5 * (|(a─c)| * |(a─c)|) ∧ between a c d ∧
    |(c─d)| = |(a─c)| + |(a─c)| → extremeMeanRatio c d b ∧ |(b─d)| < |(c─b)| := by
  rintro a b c d ⟨hb, h5, hd, h2⟩
  -- `dc` is greater than `cb` (the lemma), so `b` is between `c` and `d`
  have hl := proposition_2_lemma a b c ⟨hb, h5⟩
  have hcbd : between c b d := by
    euclid_apply line_from_points a b as AB
    have hbd : b ≠ d := by
      intro h
      subst h
      linarith
    rcases between_points c b d AB (by euclid_finish) with h | h | h
    · exact h
    · exfalso
      euclid_finish
    · exfalso
      have : |(c─d)| + |(d─b)| = |(c─b)| := between_if c d b h
      have : 0 < |(d─b)| := by euclid_finish
      linarith
  -- the square `AF` on `ab`, its figure: `AH` on `ac`, `HF` on `cb`, `LH`, `HB`
  obtain ⟨d₁, e₁, f₁, g₁, h₁, k₁, hAF, hAH, hHF, hHB, hLH, -, hgn, -, -⟩ :=
    Elements.Book2.proposition_4_figure a b c hb
  -- the square `CG` on `cd`, cut by `BE`: `KB` on `cb`, `BG` on `bd`
  obtain ⟨k, g, e, hCG, hKB, hBG, hsum⟩ := square_cut c d b hcbd
  -- `AF` is five times `AH`, and the gnomon `MNO` four times
  have s₁ : ▱ d₁:e₁:a:b = 5 * ▱ d₁:f₁:h₁:g₁ := by rw [hAF, hAH]; exact h5
  have s₂ : ▱ h₁:g₁:a:c + ▱ k₁:g₁:e₁:f₁ + ▱ g₁:k₁:c:b = 4 * ▱ d₁:f₁:h₁:g₁ := by
    linarith
  -- `dc` is double `ca`: `CG` is four times `AH`, and equal to the gnomon
  have s₃ : ▱ k:g:c:d = 4 * ▱ d₁:f₁:h₁:g₁ := by rw [hCG, hAH, h2]; ring
  -- `KC` is double `CH`, and `KB` double `BH` [Prop. 6.1]; `LH`, `HB` together are
  -- double `HB` [Prop. 1.43]: `KB` is equal to them
  have s₄ : ▱ k:e:c:b = ▱ h₁:g₁:a:c + ▱ k₁:g₁:e₁:f₁ := by
    rw [hKB, hHB, hLH, h2]; ring
  -- the remainder `HF` is equal to `BG`, the rectangle on `cd`, `db`
  have s₅ : |(c─d)| * |(b─d)| = |(c─b)| * |(c─b)| := by linarith
  -- as `dc` is to `cb`, so `cb` to `bd` [Prop. 6.17]
  have hcd : c ≠ d := by euclid_finish
  have hcb : c ≠ b := by euclid_finish
  have hbd : b ≠ d := by euclid_finish
  refine ⟨⟨hcbd, proposition_17' c d c b b d ⟨hcd, hcb, hbd, s₅⟩⟩, ?_⟩
  -- `dc` is greater than `cb`, so `cb` than `bd` [Prop. 5.14]
  have : 0 < |(b─d)| := by euclid_finish
  have : |(c─b)| < |(c─d)| := by linarith
  by_contra hn
  have h₁ : |(c─b)| * |(c─b)| ≤ |(c─b)| * |(b─d)| :=
    mul_le_mul_of_nonneg_left (not_lt.mp hn) (by euclid_finish)
  have h₂ : |(c─b)| * |(b─d)| < |(c─d)| * |(b─d)| := mul_lt_mul_of_pos_right ‹_› ‹_›
  linarith

end Elements.Book13
