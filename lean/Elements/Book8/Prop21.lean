import Elements.Book8.Prop02

namespace Elements.Book8

open Elements.Book7

/--
If two numbers fall between two numbers in mean proportion, the latter are similar solid
numbers: `p * q * r` and `s * t * u` with `p ∶ q ∷ s ∶ t` and `q ∶ r ∷ t ∶ u`
(Def. 7.21). As in 8.20, the sides may be the unit (`2`, `4`, `8`, `16`).
-/
theorem proposition_21 {a b : ℕ} (hab : FallBetween 2 a b) :
    ∃ p q r s t u, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧
      a = p * q * r ∧ b = s * t * u ∧ p ∶ q ∷ s ∶ t ∧ q ∶ r ∷ t ∶ u := by
  obtain ⟨ha, hb, c, d, hc, hd, h₁, h₂⟩ := hab.two
  -- let the three least numbers `e`, `f`, `g` having the same ratio as `a`, `c`, `d` be
  -- taken [Props. 7.33, 8.2], in the ratio of `x` to `y`: the outermost, `e` and `g`,
  -- are prime to one another [Prop. 8.3]
  obtain ⟨x, y, hx, hy, -, hsame, hprime⟩ :=
    least_of_continued (three_pos ha hc hd) (three_continued ha hc h₁)
  have hP := powers_pos hx hy 2
  have hxy : powers x y 2 0 ∶ powers x y 2 1 ∷ x ∶ y := powers_continuedIn hx hy 2 0
  have hac : powers x y 2 0 ∶ powers x y 2 1 ∷ a ∶ c := (hsame 0).symm
  have hcd : powers x y 2 1 ∶ powers x y 2 (Fin.last 2) ∷ c ∶ d := (hsame 1).symm
  -- via equality, as `e` is to `g`, so `a` to `d`, and `c` to `b` [Prop. 7.14]
  have had := Elements.Book7.proposition_14' (hP 0) (hP 1) (hP _) ha hc hd hac hcd
  have hcb := Elements.Book7.proposition_14' (hP 0) (hP 1) (hP _) hc hd hb
    (proportion_trans (hP 0) (hP 1) ha hc hac h₁)
    (proportion_trans (hP 1) (hP _) hc hd hcd h₂)
  -- `e`, `g` are prime, so the least [Prop. 7.21]: `e` measures `a` as many times, `n`,
  -- as `g` measures `d`, and `c` as many times, `o`, as `g` measures `b` [Prop. 7.20]
  have hleast := Elements.Book7.proposition_21 (hP 0) (hP _) hprime
  obtain ⟨n, hn, -⟩ := Elements.Book7.proposition_20 ha hd (hP 0) (hP _) hleast had
  obtain ⟨o, ho, ho'⟩ := Elements.Book7.proposition_20 hc hb (hP 0) (hP _) hleast hcb
  have hn0 := pos_of_mul_right ha hn
  have ho0 := pos_of_mul_right hc ho
  -- `n`, `o` have made `a`, `c` by multiplying `e`: as `n` is to `o`, so `a` to `c`
  -- [Prop. 7.18], that is, `e` to `f`, and so `x` to `y`
  have hno : n ∶ o ∷ x ∶ y := proportion_trans hn0 ho0 ha hc
    (by rw [hn, ho]; exact Elements.Book7.proposition_18 hn0 ho0 (hP 0))
    (proportion_trans ha hc (hP 0) (hP 1) hac.symm hxy)
  -- `e`, `g` are the squares of `x`, `y` [Prop. 8.2 corollary]: similar plane numbers,
  -- as in 8.20, with sides `x`, `x` and `y`, `y`; and, alternately, as `x` is to `n`, so
  -- `y` to `o` [Prop. 7.13]
  rw [(powers_two x y).1] at hn
  rw [(powers_two x y).2] at ho'
  exact ⟨x, x, n, y, y, o, hx, hx, hn0, hy, hy, ho0, hn, ho', proportion_self x y,
    Elements.Book7.proposition_13 hx hy hn0 ho0 hno.symm⟩

end Elements.Book8
