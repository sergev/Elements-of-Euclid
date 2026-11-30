import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop011
import Elements.Book10.Prop012
import Elements.Book10.Prop013
import Elements.Book10.Prop015
import Elements.Book10.Prop017
import Elements.Book10.Prop019
import Elements.Book10.Prop021
import Elements.Book10.Prop053

namespace Elements.Book10

open Elements.Book5 Elements.Book5.Magnitude

variable {ρ : Length}

/-- Rectangles on the same line are commensurable exactly when their other sides are
[Props. 6.1, 10.11]. -/
theorem rect_commensurable_iff (r : Length) {a b : Length} :
    Commensurable (rect r a) (rect r b) ↔ Commensurable a b :=
  ⟨(proposition_11 (rect_proportion' a b r)).1,
    (proposition_11 (rect_proportion' a b r).symm).1⟩

/-- The rectangle contained by rational lines commensurable in square only is medial
[Prop. 10.21]. -/
theorem medial_rect {r x : Length} (hr : Rational ρ r) (hx : Rational ρ x)
    (h : ¬ Commensurable x r) : MedialArea ρ (rect r x) :=
  ⟨r, x, hr, hx, ⟨hr.inSquare_of hx, fun h' => h h'.symm⟩, rfl⟩

/--
The construction of 10.54–10.59 (and 10.91–10.96). The terms `x > y` of a line applied to
`r`: to `x` is applied the fourth part of the square on `y`, the square on its half `f`,
falling short by a square [Prop. 6.28], cutting it into `x₁ > x₂`; the squares on `m` and
`n` are made equal to the rectangles contained by `r` and `x₁`, `x₂` [Prop. 2.14]. The
rectangle contained by `r`, `f` is the mean proportional of these [Props. 6.17, 6.1], as
the rectangle contained by `m`, `n` is of the squares [Prop. 10.53 lem.], so they are
equal; and the squares on `m`, `n` are the rectangle contained by `r` and `x`, twice the
rectangle contained by them that contained by `r` and `y` [Prop. 2.1].
-/
theorem proposition_54_construction (r : Length) {x y : Length} (hyx : y < x) :
    ∃ x₁ x₂ f m n, f + f = y ∧ x₁ + x₂ = x ∧ rect x₁ x₂ = sq f ∧ x₂ < x₁ ∧
      sq m = rect r x₁ ∧ sq n = rect r x₂ ∧ rect m n = rect r f ∧ n < m ∧
      sq m + sq n = rect r x ∧ (2 : ℕ+) • rect m n = rect r y := by
  obtain ⟨f, x₁, x₂, hf, hx, hr⟩ := exists_application hyx
  -- the greater piece first; they are unequal, else `y` would be `x`
  wlog h₂₁ : x₂ < x₁ generalizing x₁ x₂
  · rcases (not_lt.mp h₂₁).lt_or_eq with hlt | rfl
    · exact this x₂ x₁ (add_comm x₂ x₁ ▸ hx) (rect_comm x₂ x₁ ▸ hr) hlt
    · exfalso
      have : f = x₁ := sq_inj (hr.symm.trans (sq_eq_rect x₁).symm)
      exact absurd (hf.symm.trans (this ▸ hx)) (ne_of_lt hyx)
  obtain ⟨m, hm⟩ := Area.side (rect r x₁)
  obtain ⟨n, hn⟩ := Area.side (rect r x₂)
  -- as `x₁` is to `f`, so `f` to `x₂` [Prop. 6.17]; so the rectangles on `r` [Prop. 6.1]
  have h₁ : Proportion x₁ f f x₂ := proportion_of_rect_eq (hr.trans (sq_eq_rect f))
  have h₂ : Proportion (rect r x₁) (rect r f) (rect r f) (rect r x₂) :=
    Elements.Book5.proposition_11 (rect_proportion' x₁ f r)
      (Elements.Book5.proposition_11 h₁ (rect_proportion' f x₂ r).symm)
  -- the rectangle contained by `m`, `n` is the mean proportional of the squares [Prop.
  -- 10.53 lem.]: so it is the rectangle contained by `r`, `f`
  have h₃ := (proposition_53_lemma m n).1
  rw [hm, hn] at h₃
  have hmn : rect m n = rect r f := mean_proportional_unique h₃ h₂
  have hnm : n < m := sq_lt_sq.mp (by rw [hm, hn]; exact rect_lt_rect.mpr h₂₁)
  refine ⟨x₁, x₂, f, m, n, hf, hx, hr, h₂₁, hm, hn, hmn, hnm, ?_, ?_⟩
  · rw [hm, hn, ← rect_add, hx]
  · rw [hmn, ← hf, rect_add, two_mult]

/-- The square on `m + n` is the rectangle contained by `r` and `x + y` [Prop. 2.4]:
`m + n` is the square root of the area [Prop. 10.53 lem.]. -/
theorem side_eq_add {r x y m n z : Length} (h₁ : sq m + sq n = rect r x)
    (h₂ : (2 : ℕ+) • rect m n = rect r y) (hz : sq z = rect r (x + y)) : z = m + n :=
  sq_inj (by rw [hz, sq_add, rect_add, ← h₁, ← h₂])

/-- In the construction, if `x`, `y` are incommensurable in length, so are `m`, `n`: `x₁`,
commensurable with `x`, is incommensurable with `f`, commensurable with `y` [Prop. 10.13];
so the rectangles on `r` [Props. 6.1, 10.11], that is, the square on `m` with the
rectangle contained by `m`, `n`, and so `m` with `n` [Props. 10.21 lem., 10.11]. -/
theorem construction_incomm {r x y x₁ f m n : Length} (hxy : ¬ Commensurable x y)
    (h₁x : Commensurable x₁ x) (hf : f + f = y) (hm : sq m = rect r x₁)
    (hmn : rect m n = rect r f) : ¬ Commensurable m n := by
  have hfy : Commensurable f y := hf ▸ (double_commensurable f).symm
  have h₃ : ¬ Commensurable x₁ f := fun h' => hxy (proposition_12
    (proposition_12 h₁x.symm h'.symm) hfy.symm)
  have h₄ : ¬ Commensurable (sq m) (rect m n) := by
    rw [hm, hmn, rect_commensurable_iff]; exact h₃
  exact fun h' => h₄
    ((proposition_11 (proposition_21_lemma m n).1).1 h')

/-- In the construction, `m`, `n` are commensurable in square exactly when `x₁`, `x₂` are
commensurable in length [Props. 6.1, 10.11]. -/
theorem construction_sq_iff {r x₁ x₂ m n : Length} (hm : sq m = rect r x₁)
    (hn : sq n = rect r x₂) : CommensurableInSquare m n ↔ Commensurable x₁ x₂ := by
  show Commensurable (sq m) (sq n) ↔ _; rw [hm, hn, rect_commensurable_iff]

/-- In the construction, if `y` is rational and incommensurable with `r`, so is its half
`f` [Prop. 10.13], and the rectangle contained by `m`, `n`, that contained by `r`, `f`, is
medial [Prop. 10.21]. -/
theorem construction_rect_medial {r y f m n : Length} (hr : Rational ρ r)
    (hy : Rational ρ y) (hyr : ¬ Commensurable y r) (hf : f + f = y)
    (hmn : rect m n = rect r f) : MedialArea ρ (rect m n) := by
  have hfy : Commensurable f y := hf ▸ (double_commensurable f).symm
  exact hmn ▸ medial_rect hr (hy.of_comm hfy) (proposition_13 hfy.symm hyr)

/-- And if `y` is commensurable with `r`, so is `f` [Prop. 10.12], and the rectangle is
rational [Prop. 10.19]. -/
theorem construction_rect_rational {r y f m n : Length} (hr : Rational ρ r)
    (hyr : Commensurable y r) (hf : f + f = y) (hmn : rect m n = rect r f) :
    RationalArea ρ (rect m n) := by
  have hfr : Commensurable f r :=
    proposition_12 (hf ▸ (double_commensurable f).symm) hyr.symm
  exact hmn ▸ proposition_19 hr (hr.of_comm hfr) hfr.symm

/-- The terms of 10.54: the terms `x > y` of a first binomial, applied to a rational
line `r`, give terms `m > n` of a binomial, the squares on them the rectangle contained by
`r`, `x`, twice the rectangle contained by them that contained by `r`, `y`. Shared with
10.91. -/
theorem proposition_54_terms {r x y : Length} (hr : Rational ρ r)
    (h : FirstTerms ρ r x y) :
    ∃ m n, BinomialTerms ρ m n ∧ sq m + sq n = rect r x ∧
      (2 : ℕ+) • rect m n = rect r y := by
  -- let the first binomial be divided into its terms `x > y` [Def. 10.II.1]
  obtain ⟨⟨hx, hy, hxy, hyx⟩, hexc, hxr⟩ := h
  obtain ⟨x₁, x₂, f, m, n, hf, hx₁₂, hr₁₂, h₂₁, hm, hn, hmn, hnm, hsum, htwice⟩ :=
    proposition_54_construction r hyx
  -- the square on `x` exceeds that on `y` by the square on a line commensurable with `x`:
  -- so `x₁`, `x₂` are commensurable [Prop. 10.17], and commensurable with `x` [Prop.
  -- 10.15], and with `r` [Prop. 10.12]: they are rational
  have h₁ := (proposition_17 hyx hf hx₁₂ hr₁₂).mpr hexc
  have h₁x : Commensurable x₁ x := hx₁₂ ▸ (proposition_15.1 h₁).1.symm
  have h₂x : Commensurable x₂ x := hx₁₂ ▸ (proposition_15.1 h₁).2.symm
  have h₁r := proposition_12 h₁x hxr.symm
  have h₂r := proposition_12 h₂x hxr.symm
  -- so the rectangles contained by `r` and them are rational [Prop. 10.19], and so the
  -- squares on `m`, `n`, and `m`, `n` are rational
  have hmr : Rational ρ m := Rational.of_sq
    (hm ▸ proposition_19 hr (hr.of_comm h₁r) h₁r.symm)
  have hnr : Rational ρ n := Rational.of_sq
    (hn ▸ proposition_19 hr (hr.of_comm h₂r) h₂r.symm)
  -- `x` is incommensurable in length with `y`: so `m` with `n`
  have h₅ := construction_incomm hxy.2 h₁x hf hm hmn
  -- `m`, `n` are rational, commensurable in square only: `m + n`, the square root of the
  -- area [Props. 10.53 lem., 2.4], is a binomial
  exact ⟨m, n, ⟨hmr, hnr, ⟨hmr.inSquare_of hnr, h₅⟩, hnm⟩, hsum, htwice⟩

/-- If an area is contained by a rational line `r` and a first binomial, the square root
`z` of the area is a binomial. -/
theorem proposition_54 {r l z : Length} (hr : Rational ρ r) (hl : FirstBinomial ρ r l)
    (hz : sq z = rect r l) : Binomial ρ z := by
  obtain ⟨x, y, h, rfl⟩ := hl
  obtain ⟨m, n, hmn, hsum, htwice⟩ := proposition_54_terms hr h
  -- `m + n` is the square root of the area [Props. 10.53 lem., 2.4]
  exact ⟨m, n, hmn, side_eq_add hsum htwice hz⟩

end Elements.Book10
