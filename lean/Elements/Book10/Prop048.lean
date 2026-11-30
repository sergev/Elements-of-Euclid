import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Prop006
import Elements.Book10.Prop009
import Elements.Book10.Prop010
import Elements.Book10.Prop019
import Elements.Book10.Prop029

namespace Elements.Book10

open Elements.Book5 Elements.Book7 Number

variable {ρ : Length}

/-- If `a ∶ b ∷ c ∶ d`, numbers, and `c`, `d` are not as a square number to a square
number, neither are `a`, `b` [Prop. 5.11]. -/
theorem not_square_ratio_of_proportion {a b c d : ℕ+}
    (h : Proportion (a : Number) (b : Number) (c : Number) (d : Number))
    (hns : ¬ SquareRatio (c : Number) (d : Number)) :
    ¬ SquareRatio (a : Number) (b : Number) :=
  fun hs => hns (hs.of_proportion h.symm)

/-- If the numbers `m + k` and `k` are as the squares on `a` and `b`, and not as a square
number to a square number, then `a`, `b` are commensurable in square only [Props. 10.6,
10.9], `b` is the lesser [Prop. 5.14], and the square on `a` exceeds that on `b` by the
square on some `g`, with `m + k` to `m` as the square on `a` to the square on `g` [Prop.
5.19 corr.]: the steps of 10.48–10.53. -/
theorem terms_of_ratio {a b : Length} {m k : ℕ+}
    (h : Proportion ((m + k : ℕ+) : Number) (k : Number) (sq a) (sq b))
    (hns : ¬ SquareRatio ((m + k : ℕ+) : Number) (k : Number)) :
    InSquareOnly a b ∧ b < a ∧ ∃ g, sq b + sq g = sq a ∧
      Proportion ((m + k : ℕ+) : Number) (m : Number) (sq a) (sq g) :=
  ⟨inSquareOnly_of_ratio h hns, conversion_squares h⟩

/-- To find a first binomial, relative to a rational line `r` laid out: the numbers `4`,
`12`, their sum `16` square, and `12` not [Prop. 10.28 lem. I]. -/
theorem proposition_48 {r : Length} (hr : Rational ρ r) : ∃ l, FirstBinomial ρ r l := by
  -- let `e` be commensurable in length with `r`: `r` itself; and let it be contrived that
  -- as `16` is to `12`, so the square on `r` to the square on `f` [Prop. 10.6 corr.]
  obtain ⟨-, f, -, hf⟩ := proposition_6_corollary (4 + 12) 12 r
  -- `r`, `f` are rational, commensurable in square only [Props. 10.6, 10.9]; via
  -- conversion, `16` is to `4` as the square on `r` to the square on `g` [Prop. 5.19
  -- corr.], so `r`, `g` are commensurable in length [Prop. 10.9]
  obtain ⟨hrf, hfr, g, hg, h₂⟩ := terms_of_ratio hf (not_square_ratio_left 4 3)
  have hrg : Commensurable r g := proposition_9.mpr ⟨4, 2, h₂.symm⟩
  exact ⟨r + f, r, f, ⟨⟨hr, hr.of_inSquare hrf.1.symm, hrf, hfr⟩, ⟨g, hg, hrg.symm⟩,
    .refl r⟩, rfl⟩

end Elements.Book10
