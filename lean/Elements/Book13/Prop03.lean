import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book6

set_option maxHeartbeats 1000000 in
/-- If `ab` is cut in extreme and mean ratio at `c`, and the greater piece `ac` is cut in
half at `d`, the square on `bd` is five times the square on `dc`. The square `AE` on
`ab`, cut by the parallel through `c` (Prop. 2.2), and the square `DN` on `db` with its
figure (Prop. 2.4): Euclid's figure drawn double. -/
theorem proposition_3 : ∀ (a b c d : Point),
    extremeMeanRatio a b c ∧ between a d c ∧ |(a─d)| = |(d─c)| →
    |(b─d)| * |(b─d)| = 5 * (|(d─c)| * |(d─c)|) := by
  rintro a b c d ⟨⟨hb, hp⟩, hd, hh⟩
  -- the rectangle on `ab`, `bc` is the square on `ac` [Def. 6.3, Prop. 6.17]
  have h17 := proposition_17 a b a c c b hp
  have hdcb : between d c b := by euclid_finish
  -- `CE`, the rectangle on `ab`, `bc`
  obtain ⟨k, e, g, -, -, hCE, -⟩ := square_cut a b c hb
  -- the square `DN` on `db`: `FG` on `dc`, the square on `cb`, and `CG`, `FE`
  obtain ⟨d₁, e₁, f₁, g₁, h₁, k₁, hDN, hFG, hCN, hCG, hFE, -, hgn, -, -⟩ :=
    Elements.Book2.proposition_4_figure d b c hdcb
  have q₁ : |(a─d)| + |(d─c)| = |(a─c)| := between_if a d c hd
  have q₂ : |(a─c)| + |(c─b)| = |(a─b)| := between_if a c b hb
  have q₃ : |(b─d)| = |(d─b)| := by euclid_finish
  -- `ac` is double `dc`: the square `RS` on `ac` is four times `FG`, and so is `CE`
  have s₁ : |(a─c)| * |(a─c)| = 4 * ▱ d₁:f₁:h₁:g₁ := by
    rw [hFG, ← q₁, hh]; ring
  have s₂ : ▱ g:e:c:b = 4 * ▱ d₁:f₁:h₁:g₁ := by rw [hCE]; linarith
  -- `CG` is equal to `FE` [Props. 1.43, 6.1]; with `CN`, the gnomon `OPQ` is equal to
  -- `CE`
  have s₃ : ▱ g:e:c:b = ▱ h₁:g₁:d:c + ▱ k₁:g₁:e₁:f₁ + ▱ g₁:k₁:c:b := by
    rw [hCE, hCG, hFE, hCN, ← q₂, ← q₁, hh]; ring
  -- the gnomon and `FG`, that is `DN`, the square on `db`, are five times `FG`
  rw [q₃, ← hDN, ← hFG]
  linarith

end Elements.Book13
