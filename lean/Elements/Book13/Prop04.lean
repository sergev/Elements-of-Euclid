import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book6

set_option maxHeartbeats 1000000 in
/-- If `ab` is cut in extreme and mean ratio at `c`, `ac` the greater piece, the squares
on the whole `ab` and the lesser piece `bc` are together three times the square on `ac`.
The square `AE` on `ab` with its figure (Prop. 2.4). -/
theorem proposition_4 : ∀ (a b c : Point), extremeMeanRatio a b c →
    |(a─b)| * |(a─b)| + |(b─c)| * |(b─c)| = 3 * (|(a─c)| * |(a─c)|) := by
  rintro a b c ⟨hb, hp⟩
  -- the rectangle on `ab`, `bc` is the square on `ac` [Def. 6.3, Prop. 6.17]
  have h17 := proposition_17 a b a c c b hp
  -- the square `AE` on `ab`: `HG` on `ac`, `CK` on `cb`, `AF`, `FE`, and `AK` on `ab`,
  -- `bc`
  obtain ⟨d, e, f, g, h, k, hAE, hHG, hCK, hAF, hFE, hAK, hsum, hAK', hCE⟩ :=
    Elements.Book2.proposition_4_figure a b c hb
  have q : |(c─b)| = |(b─c)| := by euclid_finish
  -- `AK` is equal to `HG`
  have s₁ : ▱ h:k:a:b = ▱ d:f:h:g := by rw [hAK, hHG, ← q]; exact h17
  -- `AF` is equal to `FE` [Prop. 1.43]: with `CK`, `AK` is equal to `CE`
  have s₂ : ▱ h:k:a:b = ▱ f:e:c:b := by linarith
  -- `AK`, `CE` are the gnomon `LMN` and the square `CK`, and double `HG`; with `HG`,
  -- three times `HG`
  have s₃ : ▱ h:g:a:c + ▱ k:g:e:f + ▱ g:k:c:b + ▱ g:k:c:b = 2 * ▱ d:f:h:g := by
    linarith
  -- the gnomon, `CK`, `HG` are `AE` and `CK`, the squares on `ab`, `bc`
  have s₄ : |(b─c)| * |(b─c)| = ▱ g:k:c:b := by rw [hCK, q]
  rw [← hAE, ← hHG, s₄]
  linarith

end Elements.Book13
