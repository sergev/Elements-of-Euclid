import Elements.Book7.Prop29
import Elements.Book9.Prop13
import Elements.Book9.Prop35

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- The numbers doubled from the unit: each measures the last, and each is less than any
after it [Prop. 9.11 corollary]. -/
theorem powers_two_measures (n : ℕ) :
    (∀ i, powers 1 2 n i ∣ powers 1 2 n (Fin.last n)) ∧
      ∀ i j, i < j → powers 1 2 n i < powers 1 2 n j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => ⟨1, rfl⟩, fun i j hij => by
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] at hij; simp at hij⟩
  obtain ⟨hcon, h0, h1⟩ := powers_two_continued n
  have h1' : 1 < powers 1 2 n 1 := by rw [h1 hn]; omega
  have hpos := powers_pos Nat.one_pos (show 0 < 2 by omega) n
  have h11 : ∀ i j : Fin (n + 1), i ≤ j →
      powers 1 2 n j = powers 1 2 n i * powers 1 2 n ⟨j.val - i.val, by omega⟩ :=
    fun i j hij => proposition_11_corollary hcon h0 h1' (i := i.val) (j := j.val) hij
      (by omega)
  refine ⟨fun i => ⟨_, h11 i _ (Fin.le_last i)⟩, fun i j hij => ?_⟩
  have hij' : i.val < j.val := hij
  rw [h11 i j (Fin.le_of_lt hij)]
  exact lt_mul (hpos _) (unit_one_lt hcon h0 h1' (by omega) (by omega))

/-- As many numbers doubled from `e` as there are from the unit to the last `d`, but the
last of them, and `e`, make `d * e`: they are continuously proportional [Prop. 7.17], and
the excess of the second is the first, so the excess of the last is all those before it
[Prop. 9.35]. -/
theorem doubled_sum (m : ℕ) {e : ℕ} (he : 0 < e) :
    sum (fun i : Fin (m + 1) => powers 1 2 (m + 1) i.castSucc * e) + e =
      powers 1 2 (m + 1) (Fin.last (m + 1)) * e := by
  obtain ⟨hcon, h0, h1⟩ := powers_two_continued (m + 1)
  have hpos := powers_pos Nat.one_pos (show 0 < 2 by omega) (m + 1)
  have hc : ∀ i, 0 < powers 1 2 (m + 1) i * e := fun i => Nat.mul_pos (hpos i) he
  have e0 : powers 1 2 (m + 1) 0 * e = e := by rw [h0, Nat.one_mul]
  have e1 : powers 1 2 (m + 1) 1 * e = e + e := by rw [h1 (by omega)]; omega
  have h35 := proposition_35 hc
    ((ContinuedIn.mul hpos he hcon).continued hc (hpos 0) (hpos 1))
    (by show _ * e < _ * e; rw [e0, e1]; omega)
  simp only [e0, e1] at h35
  rw [show e + e - e = e by omega] at h35
  -- the last is `d * e`, and `d` is not the unit
  have hd : 2 * e ≤ powers 1 2 (m + 1) (Fin.last (m + 1)) * e := by
    rw [powers_last]
    exact Nat.mul_le_mul_right e
      (Nat.le_mul_of_pos_left 2 (powers_pos Nat.one_pos (by omega) m _))
  rw [Elements.Book7.proposition_19 he he (by omega) (sum_pos fun i => hc _)] at h35
  have := Nat.eq_of_mul_eq_mul_right he h35
  omega

/-- From a unit, the number after it prime: a number measuring the last `d` multiplied by
a prime `e` is one of the proportional numbers, or one of them multiplied by `e`. -/
theorem measures_made {n : ℕ} {a : Fin (n + 1) → ℕ} (hcon : Continued a) (h0 : a 0 = 1)
    (hp : PrimeNumber (a 1)) {e x : ℕ} (he : PrimeNumber e)
    (hx : x ∣ a (Fin.last n) * e) : (∃ i, x = a i) ∨ ∃ i, x = a i * e := by
  have ha := unit_pos hcon h0 hp.1
  have he0 : 0 < e := by have := he.1; omega
  -- let `x` measure it according to `q`
  obtain ⟨q, hq⟩ := hx
  have hx0 := pos_of_mul_left (Nat.mul_pos (ha _) he0) hq
  have hq0 := pos_of_mul_right (Nat.mul_pos (ha _) he0) hq
  -- `x` multiplying `q` makes what `e` multiplying `d` makes: as `e` is to `q`, so `x`
  -- is to `d` [Prop. 7.19]
  have hprop : e ∶ q ∷ x ∶ a (Fin.last n) := proportion_of_mul_eq he0 (ha _) hq0 hx0 (by
    rw [Elements.Book7.proposition_16 (ha _) he0, hq,
      Elements.Book7.proposition_16 hx0 hq0])
  by_cases hxd : x ∣ a (Fin.last n)
  · -- `d` is measured by none but the proportional numbers [Prop. 9.13]
    exact Or.inl (proposition_13 hcon h0 hp hxd)
  · -- `x` does not measure `d`, so `e` does not measure `q` [Def. 7.20]; `e`, prime, is
    -- prime to `q` [Prop. 7.29], and `e`, `q` are the least [Prop. 7.21]: `e` measures
    -- `x` as `q` measures `d` [Prop. 7.20], according to some `t`
    have heq : ¬ e ∣ q := fun h =>
      hxd (measures_of_proportion he0 hq0 hx0 (ha _) hprop h)
    obtain ⟨t, hxt, hdt⟩ := Elements.Book7.proposition_20 hx0 (ha _) he0 hq0
      (Elements.Book7.proposition_21 he0 hq0
        (Elements.Book7.proposition_29 he heq).symm) hprop
    -- `t` measures `d`, so it is one of them [Prop. 9.13], and `x` is `e` multiplying it
    obtain ⟨i, rfl⟩ := proposition_13 hcon h0 hp ⟨q, by
      rw [hdt, Elements.Book7.proposition_16 (pos_of_mul_right (ha _) hdt) hq0]⟩
    exact Or.inr ⟨i, by rw [hxt, Elements.Book7.proposition_16 he0 (ha i)]⟩

/--
If any multitude of numbers are set out from a unit in double proportion until all of them
added together make a prime, and the sum multiplied by the last makes some number, the
number made is perfect (Def. 7.22): the sum of its parts.

The numbers are `powers 1 2 n`, the unit and the dyad among them; the sum `e` is
`sum (powers 1 2 n)`, and the number made is the last `d` multiplied by `e`. Euclid takes
as many numbers doubled from `e` as there are from the dyad to `d`, and the number made
is double the last of them; here they are each of `powers 1 2 n` multiplied by `e`
[Prop. 7.17], the number made being the last. By 9.35 it is the sum of the unit, the
numbers doubled from it, and those doubled from `e` (`doubled_sum`); and it is measured
by no others (`measures_made`: 9.13, 7.19, 7.20). So its parts are those numbers, and
their sum is the number (`sum_parts`).
-/
theorem proposition_36 {n : ℕ} (hp : PrimeNumber (sum (powers 1 2 n))) :
    Perfect (powers 1 2 n (Fin.last n) * sum (powers 1 2 n)) := by
  -- with the unit alone, the sum is not prime
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hp.1 (by show ¬ 1 < 1; omega)
    · omega⟩
  obtain ⟨hcon, h0, h1⟩ := powers_two_continued (m + 1)
  obtain ⟨hPD, hPlt⟩ := powers_two_measures (m + 1)
  have hpos := powers_pos Nat.one_pos (show 0 < 2 by omega) (m + 1)
  have hED := sum_powers_two (m + 1)
  rw [powers_last] at hED
  set P := powers 1 2 (m + 1)
  set E := sum P
  set D := P (Fin.last (m + 1))
  have hp2 : PrimeNumber (P 1) := by rw [h1 (by omega)]; exact prime_two
  have hE0 : 0 < E := by have := hp.1; omega
  have hD : 2 ≤ D := by
    have := hPlt 0 (Fin.last _) Fin.last_pos; rw [h0] at this; omega
  -- the sum is a unit less than `d` doubled, so greater than `d`
  have hDE : D < E := by omega
  -- the parts: the unit and the numbers doubled from it, and those doubled from `e`
  let L := List.ofFn P ++ List.ofFn fun i : Fin (m + 1) => P i.castSucc * E
  have hmem : ∀ x, x ∈ L ↔ x < D * E ∧ x ∣ D * E := by
    intro x
    rw [List.mem_append, List.mem_ofFn, List.mem_ofFn]
    constructor
    · -- all of them measure the number made, and are less
      rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Nat.lt_of_le_of_lt (le_of_measures (by omega) (hPD i))
          (lt_mul (by omega) hp.1), measures_trans (hPD i) ⟨E, rfl⟩⟩
      · exact ⟨Nat.mul_lt_mul_of_pos_right (hPlt _ _ (Fin.castSucc_lt_last i)) hE0,
          Nat.mul_dvd_mul_right (hPD _) E⟩
    · -- and no others measure it; not `d * e` itself, which is not less
      rintro ⟨hx, hxd⟩
      rcases measures_made hcon h0 hp2 hp hxd with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hx (Nat.lt_irrefl _)
        | cast i => exact Or.inr ⟨i, rfl⟩
  -- they are distinct: those doubled from the unit, and from `e`, increase; and the
  -- first are at most `d`, less than `e`, and the second at least `e`
  have hnodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_ofFn_of_lt hPlt, nodup_ofFn_of_lt fun i j hij =>
      Nat.mul_lt_mul_of_pos_right (hPlt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) hE0,
      ?_⟩
    intro x hx y hy hxy
    rw [List.mem_ofFn] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have := le_of_measures (by omega) (hPD i)
    have := Nat.le_mul_of_pos_left E (hpos j.castSucc)
    omega
  refine ⟨one_lt_mul hp.1 (by omega), ?_⟩
  rw [sum_parts hnodup hmem, List.sum_append, sum_ofFn, sum_ofFn]
  exact (Nat.add_comm _ _).trans (doubled_sum m hE0)

end Elements.Book9
