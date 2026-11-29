import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book6

set_option maxHeartbeats 1000000 in
/-- If a straight line `ab` is cut in extreme and mean ratio at `c`, and `ad`, half of
`ab`, is added to the greater piece `ac`, the square on `cd` is five times the square on
`da`. The squares `AE` on `ab` and `DF` on `dc`, with their figures (Props. 2.2, 2.4);
the areas are products of the sides. -/
theorem proposition_1 : ∀ (a b c d : Point),
    extremeMeanRatio a b c ∧ between d a c ∧ |(a─d)| + |(a─d)| = |(a─b)| →
    |(c─d)| * |(c─d)| = 5 * (|(d─a)| * |(d─a)|) := by
  rintro a b c d ⟨⟨hb, hp⟩, hd, hh⟩
  -- the rectangle on `ab`, `bc` is the square on `ac` [Def. 6.3, Prop. 6.17]
  have h17 := proposition_17 a b a c c b hp
  -- the square `AE` on `ab`, cut by `FC` produced to `G`: `KC` on `ac`, `CE` on `cb`
  obtain ⟨k, e, g, hAE, hKC, hCE, hsum⟩ := square_cut a b c hb
  -- the square `DF` on `dc` and its figure: `DH` on `da`, `HF` on `ac`, and the
  -- complements `LH`, `HC` [Prop. 2.4]
  obtain ⟨d₁, e₁, f₁, g₁, h₁, k₁, hDF, hDH, hHF, hHC, hLH, -, hgn, -, -⟩ :=
    Elements.Book2.proposition_4_figure d c a hd
  have q₁ : |(d─a)| = |(a─d)| := by euclid_finish
  have q₂ : |(d─c)| = |(c─d)| := by euclid_finish
  -- `CE` is equal to `FH`
  have s₁ : ▱ g:e:c:b = ▱ g₁:k₁:a:c := by rw [hCE, hHF]; linarith
  -- `KA` is double `AH`, so `CK` is double `CH` [Prop. 6.1]
  have s₂ : ▱ k:g:a:c = 2 * ▱ h₁:g₁:d:a := by
    rw [hKC, hHC, q₁, ← hh]
    ring
  -- `LH` and `HC` together are double `CH` [Prop. 1.43]: `KC` is equal to them
  have s₃ : ▱ k:g:a:c = ▱ h₁:g₁:d:a + ▱ k₁:g₁:e₁:f₁ := by linarith
  -- the whole square `AE` is equal to the gnomon `MNO`
  have s₄ : ▱ k:e:a:b = ▱ h₁:g₁:d:a + ▱ k₁:g₁:e₁:f₁ + ▱ g₁:k₁:a:c := by linarith
  -- and four times `DH`, since `ba` is double `ad`
  have s₅ : ▱ k:e:a:b = 4 * ▱ d₁:f₁:h₁:g₁ := by
    rw [hAE, hDH, q₁, ← hh]
    ring
  -- the whole of `DF` is five times `AP`, the square on `da`
  rw [← q₂, ← hDF, ← hDH]
  linarith

end Elements.Book13
