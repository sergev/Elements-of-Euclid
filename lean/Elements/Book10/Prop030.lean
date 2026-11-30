import Elements.Book7.Definitions
import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Prop006
import Elements.Book10.Prop009
import Elements.Book10.Prop010
import Elements.Book10.Prop019
import Elements.Book10.Prop028
import Elements.Book10.Prop029

namespace Elements.Book10

open Elements.Book5 Elements.Book7 Number

variable {ρ : Length}

/-- To find two rational lines commensurable in square only, the square on the greater
exceeding the square on the lesser by the square on a line incommensurable in length with
the greater. -/
theorem proposition_30 : ∃ x y, BinomialTerms ρ x y ∧ ExceedsIncomm x y := by
  -- two square numbers `64` and `25`, their sum `89` not square [Prop. 10.28 lem. II,
  -- with `16`, `4` and `6`]
  have h89 : ¬ SquareNumber ((25 + 64 : ℕ+) : ℕ) :=
    proposition_28_lemma_2 (a := 16) (b := 4) (d := 6) rfl (by decide) (by decide)
      ⟨8, by decide, rfl⟩
  -- let it be contrived that as `89` is to `64`, so the square on `a` to the square on
  -- `f` [Prop. 10.6 corr.]: as before, `a`, `f` are rational, commensurable in square
  -- only
  obtain ⟨-, f, -, hf⟩ := proposition_6_corollary (25 + 64) 64 ρ
  have haf := inSquareOnly_of_ratio hf (not_square_ratio_of (Or.inr
    ⟨⟨8, by decide, rfl⟩, by decide, h89⟩))
  have hfr : Rational ρ f := Rational.of_inSquare (Rational.self ρ) haf.1.symm
  -- via conversion, as `89` is to `25`, so the square on `a` to the square on `g` [Props.
  -- 5.19 corr., 3.31, 1.47]
  obtain ⟨hfa, g, hg, h₂⟩ := conversion_squares hf
  -- `89` is not to `25` as a square number to a square number: `a`, `g` are
  -- incommensurable in length [Prop. 10.9]
  have hag : ¬ Commensurable ρ g := fun h => not_square_ratio_of (Or.inr
    ⟨⟨5, by decide, rfl⟩, by decide, h89⟩) ((proposition_9.mp h).of_proportion h₂)
  exact ⟨ρ, f, ⟨Rational.self ρ, hfr, haf, hfa⟩, g, hg, fun h => hag h.symm⟩

end Elements.Book10
