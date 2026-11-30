import Elements.Book7.Definitions
import Elements.Book7.Lemmas
import Elements.Book8.Prop24
import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop006
import Elements.Book10.Prop009
import Elements.Book10.Prop011

namespace Elements.Book10

open Elements.Book5 Elements.Book7 Number

/-! Numbers not having to one another the ratio of a square number to a square number, for
10.10, 10.28–10.32 and 10.48–10.53. -/

/-- A number between the squares on `k` and `k + 1` is not square: the side would fall
between `k` and `k + 1`, and the unit would be divided. -/
theorem not_square_of_between {a k : ℕ} (h₁ : k * k < a) (h₂ : a < (k + 1) * (k + 1)) :
    ¬ SquareNumber a := by
  rintro ⟨p, -, rfl⟩
  rcases Nat.lt_or_ge k p with h | h
  · exact absurd (Nat.mul_le_mul h h) (not_le.mpr h₂)
  · exact absurd (Nat.mul_le_mul h h) (not_le.mpr h₁)

/-- Numbers `a`, `b`, one square and the other not, do not have the ratio of a square
number to a square number [Prop. 8.24]. -/
theorem not_square_ratio_of {a b : ℕ+}
    (h : (SquareNumber a ∧ 1 < (b : ℕ) ∧ ¬ SquareNumber b) ∨
    (SquareNumber b ∧ 1 < (a : ℕ) ∧ ¬ SquareNumber a)) :
    ¬ SquareRatio (a : Number) (b : Number) := by
  rintro ⟨c, d, h'⟩
  have h'' := number_proportion_iff.mp h'
  simp only [val_coe, val_mul] at h''
  rcases h with ⟨ha, hb, hnb⟩ | ⟨hb, ha, hna⟩
  · exact hnb (Elements.Book8.proposition_24 c.pos d.pos hb h'' ha)
  · exact hna (Elements.Book8.proposition_24 d.pos c.pos ha h''.inv hb)

/-- The first the square on `s`, the second between the squares on `k` and `k + 1`, the
numbers checked by reckoning. -/
theorem not_square_ratio_left {a b : ℕ+} (s k : ℕ) (ha : (a : ℕ) = s * s := by decide)
    (hs : 1 < s := by decide) (h₁ : k * k < (b : ℕ) := by decide)
    (h₂ : (b : ℕ) < (k + 1) * (k + 1) := by decide) (hb : 1 < (b : ℕ) := by decide) :
    ¬ SquareRatio (a : Number) (b : Number) :=
  not_square_ratio_of (Or.inl ⟨⟨s, hs, ha⟩, hb, not_square_of_between h₁ h₂⟩)

/-- The second the square on `s`, the first between the squares on `k` and `k + 1`. -/
theorem not_square_ratio_right {a b : ℕ+} (s k : ℕ) (hb : (b : ℕ) = s * s := by decide)
    (hs : 1 < s := by decide) (h₁ : k * k < (a : ℕ) := by decide)
    (h₂ : (a : ℕ) < (k + 1) * (k + 1) := by decide) (ha : 1 < (a : ℕ) := by decide) :
    ¬ SquareRatio (a : Number) (b : Number) :=
  not_square_ratio_of (Or.inr ⟨⟨s, hs, hb⟩, ha, not_square_of_between h₁ h₂⟩)

/-- Numbers are proportional when the product of the outer is the product of the middle,
checked by multiplying. -/
theorem number_proportion {a b c d : ℕ+} (h : (a : ℕ) * d = b * c := by decide) :
    Proportion (a : Number) (b : Number) (c : Number) (d : Number) :=
  proportion_iff_mul.mpr (by
    show ((a : ℕ) : ℝ) * (d : ℕ) = (b : ℕ) * (c : ℕ)
    exact_mod_cast h)

/-- Lines whose squares are as two numbers not as a square number to a square number are
commensurable in square only [Props. 10.6, 10.9]. -/
theorem inSquareOnly_of_ratio {a b : Length} {m n : ℕ+}
    (h : Proportion (m : Number) (n : Number) (sq a) (sq b))
    (hns : ¬ SquareRatio (m : Number) (n : Number)) : InSquareOnly a b :=
  ⟨proposition_6 h.symm, fun hc => hns ((proposition_9.mp hc).of_proportion h)⟩

/--
To find two lines incommensurable with a given line `a`, the one, `d`, in length only, the
other, `e`, in square too (and so also in length). Heiberg regards the whole proposition
as interpolated. Euclid's numbers "not having the ratio of a square number to a square
number" are here `4` and `3`.
-/
theorem proposition_10 (a : Length) :
    ∃ d e : Length,
      InSquareOnly a d ∧ ¬ CommensurableInSquare a e ∧ ¬ Commensurable a e := by
  -- let it be contrived that as `4` is to `3`, so the square on `a` to the square on `d`
  -- [Prop. 10.6 corr.]
  obtain ⟨f, d, -, hd⟩ := proposition_6_corollary 4 3 a
  -- the squares are commensurable [Prop. 10.6]; they do not have the ratio of a square
  -- number to a square number, since `4` and `3` do not: `a` is incommensurable in length
  -- with `d` [Prop. 10.9]
  have had := inSquareOnly_of_ratio hd (not_square_ratio_left 2 1)
  -- let `e` be the mean proportional of `a` and `d` [Prop. 6.13]: as `a` is to `d`, so
  -- the square on `a` to the square on `e` [Def. 5.9]
  obtain ⟨e, he⟩ := Length.mean a d
  obtain ⟨g, hg₁, hg₂⟩ := squaredRatio_sq a e
  have hgd : g = d :=
    Elements.Book5.proposition_9' (Elements.Book5.proposition_11 hg₁.symm he)
  subst hgd
  -- `a` is incommensurable in length with `d`, so the square on `a` with the square on
  -- `e` [Prop. 10.11]
  have hinsq : ¬ CommensurableInSquare a e :=
    (proposition_11 hg₂.symm).2 had.2
  exact ⟨g, e, had, hinsq, fun h => hinsq (proposition_9_corollary h)⟩

end Elements.Book10
