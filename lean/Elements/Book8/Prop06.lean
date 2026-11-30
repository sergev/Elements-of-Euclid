import Elements.Book8.Prop02

namespace Elements.Book8

open Elements.Book7

/-- Continuously proportional numbers whose first does not measure the second: the first
does not measure the last. Euclid's argument, for `A`, `B`, `C`. -/
theorem not_measures_last {m : ℕ} {c : Fin (m + 1) → ℕ} (hc : ∀ i, 0 < c i)
    (hcon : Continued c) (h : ¬ c 0 ∣ c 1) : ¬ c 0 ∣ c (Fin.last m) := by
  intro hlast
  -- as many as `c`, let so many least numbers `f` be taken, of those having the same
  -- ratio [Props. 7.33, 8.2]; via equality, the first of `c` is to each as the first of
  -- `f` to each [Prop. 7.14]
  obtain ⟨x, y, hx, hy, -, hsame, hprime⟩ := least_of_continued hc hcon
  have hf := powers_pos hx hy m
  have h14 := hsame.extremes hf hc
  -- `c 0` does not measure `c 1`, so `f 0` does not measure `f 1` [Def. 7.20]
  have h01 : ¬ powers x y m 0 ∣ powers x y m 1 := fun hd =>
    h (measures_of_proportion (hf 0) (hf 1) (hc 0) (hc 1) (h14 1).symm hd)
  -- so `f 0` is not a unit, for a unit measures all numbers
  have h1 : powers x y m 0 ≠ 1 := fun h1 => h01 (by rw [h1]; exact unit_measures _)
  -- `f 0` and the last are prime to one another [Prop. 8.3], so `f 0` does not measure
  -- the last; nor does `c 0` [Def. 7.20]
  exact h1 (hprime _ (measures_self _)
    (measures_of_proportion (hc 0) (hc _) (hf 0) (hf _) (h14 _) hlast))

/--
If there are any multitude whatsoever of continuously proportional numbers, and the first
does not measure the second, no other will measure any other: no `a i` measures a later
`a j`. (A later one may measure an earlier, as `2` measures `4` in `4`, `2`, `1`: Euclid
means the earlier.) He shows that `A` does not measure `C`, and says "similarly": `a i`,
…, `a j` are continuously proportional, and the first does not measure the second.
-/
theorem proposition_6 {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hc : Continued a) (h : ¬ a 0 ∣ a 1) (i j : Fin (n + 1)) (hij : i < j) :
    ¬ a i ∣ a j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  -- `a i`, …, `a j`
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by have : i < j := hij; omega⟩
  let c : Fin (m + 2) → ℕ := fun k => a ⟨i + k, by omega⟩
  have hc' : ∀ k, 0 < c k := fun k => ha _
  -- each is to the next as `a 0` to `a 1`
  have hcin : ContinuedIn c (a 0) (a 1) := fun k => hc ⟨i + k, by omega⟩
  -- `a i` does not measure `a (i + 1)`, for `a 0` does not measure `a 1` [Def. 7.20]
  have h01 : ¬ c 0 ∣ c 1 := fun hd =>
    h (measures_of_proportion (hc' 0) (hc' 1) (ha 0) (ha 1) (hcin 0) hd)
  exact not_measures_last hc' (hcin.continued hc' (ha 0) (ha 1)) h01

end Elements.Book8
