import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop012
import Elements.Book10.Prop018
import Elements.Book10.Prop044
import Elements.Book10.Prop054

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- The terms of 10.59: the terms `x > y` of a sixth binomial, applied to a rational line
`r`, give terms `m > n` of the square root of two medial areas, the squares on them the
rectangle contained by `r`, `x`, twice the rectangle contained by them that contained by
`r`, `y`. Shared with 10.96. -/
theorem proposition_59_terms {r x y : Length} (hr : Rational ρ r)
    (h : SixthTerms ρ r x y) :
    ∃ m n, TwoMedialTerms ρ m n ∧ sq m + sq n = rect r x ∧
      (2 : ℕ+) • rect m n = rect r y := by
  -- the sixth binomial divided into its terms `x > y`, neither commensurable with `r`
  -- [Def. 10.II.6], and the construction of 10.54
  obtain ⟨⟨hx, hy, hxy, hyx⟩, hexc, hxr, hyr⟩ := h
  obtain ⟨x₁, x₂, f, m, n, hf, hx₁₂, hr₁₂, -, hm, hn, hmn, hnm, hsum, htwice⟩ :=
    proposition_54_construction r hyx
  -- `x₁`, `x₂` are incommensurable [Prop. 10.18], so `m`, `n` in square
  have h₁ := (proposition_18 hyx hf hx₁₂ hr₁₂).mpr hexc
  -- the squares on `m`, `n`, the rectangle contained by `r`, `x`, are medial; and the
  -- rectangle contained by `m`, `n`, that contained by `r`, `f`, is medial [Prop. 10.21]
  have hs : MedialArea ρ (sq m + sq n) := hsum ▸ medial_rect hr hx hxr
  have hfy : Commensurable f y := hf ▸ (double_commensurable f).symm
  -- `x` is incommensurable with `y`, so with `f` [Prop. 10.13]: the rectangles on `r`
  -- are incommensurable [Props. 6.1, 10.11]
  have hxf : ¬ Commensurable x f := fun h' => hxy.2 (proposition_12 h' hfy.symm)
  have hi : ¬ Commensurable (sq m + sq n) (rect m n) := by
    rw [hsum, hmn, rect_commensurable_iff]; exact hxf
  exact ⟨m, n, ⟨(construction_sq_iff hm hn).not.mpr h₁, hs,
    construction_rect_medial hr hy hyr hf hmn, hi, hnm⟩, hsum, htwice⟩

/-- 10.59, lemma: if a line is cut unequally, the squares on the pieces exceed twice the
rectangle contained by them. -/
theorem proposition_59_lemma {x y : Length} (h : y < x) :
    (2 : ℕ+) • rect x y < sq x + sq y :=
  -- by the square on the difference [Prop. 2.7]; Euclid cuts the line in half [Props.
  -- 2.5, 2.9]
  twice_rect_lt_squares h

/-- If an area is contained by a rational line `r` and a sixth binomial, the square root
`z` of the area is the square root of two medial areas. -/
theorem proposition_59 {r l z : Length} (hr : Rational ρ r) (hl : SixthBinomial ρ r l)
    (hz : sq z = rect r l) : SideTwoMedials ρ z := by
  obtain ⟨x, y, h, rfl⟩ := hl
  obtain ⟨m, n, hmn, hsum, htwice⟩ := proposition_59_terms hr h
  -- `m + n` is the square root of the area [Props. 10.53 lem., 2.4]
  exact ⟨m, n, hmn, side_eq_add hsum htwice hz⟩

end Elements.Book10
