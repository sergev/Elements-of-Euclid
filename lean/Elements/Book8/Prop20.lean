import Elements.Book8.Lemmas

namespace Elements.Book8

open Elements.Book7

/--
If one number falls between two numbers in mean proportion, the numbers are similar plane
numbers: `p * q` and `r * s` with `p ∶ q ∷ r ∶ s` (Def. 7.21).

The sides may be the unit, and then the numbers are not plane (Def. 7.16): one number,
`4`, falls between `2` and `8`, but `2` is prime. Euclid does not notice; the statement
is for sides that may be the unit.
-/
theorem proposition_20 {a b : ℕ} (h : FallBetween 1 a b) :
    ∃ p q r s, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ a = p * q ∧ b = r * s ∧ p ∶ q ∷ r ∶ s := by
  obtain ⟨ha, hb, e, he, h⟩ := h.one
  -- let the least numbers `p`, `r` having the same ratio as `a` and `e` be taken
  -- [Prop. 7.33]
  obtain ⟨p, r, hp, hr, hpr, hl⟩ := Elements.Book7.proposition_33' ha he
  -- `p` measures `a` as many times, `q`, as `r` measures `e` [Prop. 7.20]: `q` has made
  -- `a` by multiplying `p`. And so `q` has made `e` by multiplying `r`: Euclid takes `q`
  -- from `p` and `a` alone, and does not show it. -- Missed by Euclid.
  obtain ⟨q, rfl, rfl⟩ := Elements.Book7.proposition_20 ha he hp hr hl hpr
  -- `p`, `r` are the least having the same ratio as `e` and `b`, so `p` measures `e` as
  -- many times as `r` measures `b`, `s` times [Prop. 7.20]
  have hpr' : p ∶ r ∷ r * q ∶ b := proportion_trans hp hr ha he hpr h
  obtain ⟨s, -, rfl⟩ := Elements.Book7.proposition_20 he hb hp hr hl hpr'
  have hq := pos_of_mul_right ha rfl
  have hs := pos_of_mul_right hb rfl
  -- `q`, `s` multiplying `r` make `r * q`, `r * s`: as `q` is to `s`, so they
  -- [Prop. 7.18], and so `p` to `r`; alternately, as `p` is to `q`, so `r` to `s`
  -- [Prop. 7.13]
  have hqs : q ∶ s ∷ p ∶ r := proportion_trans hq hs he hb
    (Elements.Book7.proposition_18 hq hs hr) hpr'.symm
  exact ⟨p, q, r, s, hp, hq, hr, hs, rfl, rfl,
    Elements.Book7.proposition_13 hp hr hq hs hqs.symm⟩

end Elements.Book8
