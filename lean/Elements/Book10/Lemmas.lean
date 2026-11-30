import Elements.Book5
import Elements.Book10.Definitions3

/-
The commensurability of Book 5's magnitudes, as Euclid takes it for granted. The facts of
the model are in `Model.lean`.
-/

namespace Elements.Book10

open Elements.Book5 Elements.Book5.Magnitude

variable {M : Type*} [Magnitude M]

/-! Measures and commensurable magnitudes. -/

/-- A magnitude is not greater than any multiple of it. -/
theorem le_mult (n : ℕ+) (a : M) : a ≤ n • a :=
  mult_le_mult_left a (PNat.coe_le_coe 1 n |>.mp n.pos)

theorem Measures.refl (a : M) : Measures a a := ⟨1, rfl⟩

/-- What measures a measure measures the magnitude (5.3). -/
theorem Measures.trans {a b c : M} (h₁ : Measures a b) (h₂ : Measures b c) :
    Measures a c := by
  obtain ⟨m, rfl⟩ := h₁
  obtain ⟨n, rfl⟩ := h₂
  exact ⟨n * m, Elements.Book5.proposition_3 m n a⟩

/-- A measure of two magnitudes measures their sum (5.2). -/
theorem Measures.add {a b c : M} (h₁ : Measures a b) (h₂ : Measures a c) :
    Measures a (b + c) := by
  obtain ⟨m, rfl⟩ := h₁
  obtain ⟨n, rfl⟩ := h₂
  exact ⟨m + n, Elements.Book5.proposition_2 m n a⟩

theorem Measures.mult {a b : M} (h : Measures a b) (n : ℕ+) : Measures a (n • b) :=
  h.trans ⟨n, rfl⟩

/-- A measure of the whole and of a part measures the remainder (5.5). -/
theorem Measures.sub {a b c : M} (h₁ : Measures a (b + c)) (h₂ : Measures a b) :
    Measures a c := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, rfl⟩ := h₂
  have hlt : n < m := lt_of_mult_lt_mult_left (hm ▸ lt_add (n • a) c)
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, (PNat.add_sub_of_lt hlt).symm⟩
  refine ⟨k, add_left_cancel (a := n • a) ?_⟩
  rw [hm, Elements.Book5.proposition_2]

/-- The measure is not greater than what it measures. -/
theorem Measures.le {a b : M} (h : Measures a b) : a ≤ b := by
  obtain ⟨n, rfl⟩ := h
  exact le_mult n a

theorem Commensurable.refl (a : M) : Commensurable a a := ⟨a, .refl a, .refl a⟩

theorem Commensurable.symm {a b : M} (h : Commensurable a b) : Commensurable b a :=
  let ⟨c, h₁, h₂⟩ := h; ⟨c, h₂, h₁⟩

theorem Commensurable.of_measures {a b : M} (h : Measures a b) : Commensurable a b :=
  ⟨a, .refl a, h⟩

/--
Def. 7.20 for magnitudes: if `c` measures `a` as many times as `u` measures `d`, then as
`c` is to `a`, so `u` is to `d`. Euclid takes it from Def. 7.20 (10.5, 10.6, with `u` the
unit and `d` a number); here it is proved from Def. 5.5.
-/
theorem proportion_mult {N : Type*} [Magnitude N] (m : ℕ+) (c : M) (u : N) :
    Proportion c (m • c) u (m • u) := by
  refine ⟨fun k l => ?_, fun k l => ?_, fun k l => ?_⟩
  · rw [Elements.Book5.proposition_3, Elements.Book5.proposition_3, mult_lt_mult_iff,
      mult_lt_mult_iff]
  · rw [Elements.Book5.proposition_3, Elements.Book5.proposition_3]
    exact ⟨fun h => congrArg (· • u) (mult_inj_left h),
      fun h => congrArg (· • c) (mult_inj_left h)⟩
  · rw [Elements.Book5.proposition_3, Elements.Book5.proposition_3, mult_lt_mult_iff,
      mult_lt_mult_iff]

/-- If `a ∶ b ∷ c ∶ d`, all of one kind, and the first is greater than the second, the
third is greater than the fourth [Props. 5.16, 5.14]. -/
theorem lt_of_proportion {a b c d : M} (h : Proportion a b c d) (hba : b < a) : d < c :=
  (Elements.Book5.proposition_14 (Elements.Book5.proposition_16 h)).1 hba

/-- Two magnitudes are the mean proportional of the same two only if equal: of unequal
means, the lesser has the greater ratio to it from the first [Prop. 5.8], and the smaller
to the last [Prop. 5.8], which cannot both be [Props. 5.13, 5.10]. -/
theorem mean_proportional_unique {a b x y : M} (hx : Proportion a x x b)
    (hy : Proportion a y y b) : x = y := by
  have key : ∀ {x y : M}, Proportion a x x b → Proportion a y y b → ¬ x < y := by
    intro x y hx hy hlt
    have h₁ := Elements.Book5.proposition_13' (Elements.Book5.proposition_8 hlt a).2 hy
    have h₂ := Elements.Book5.proposition_13 hx.symm h₁
    exact Elements.Book5.proposition_10_lemma (Elements.Book5.proposition_8 hlt b).1 h₂
  rcases lt_trichotomy x y with h | h | h
  · exact absurd h (key hx hy)
  · exact h
  · exact absurd h (key hy hx)

/-- Prop. 5.12 for two: if `a ∶ b ∷ c ∶ d`, then `a ∶ b ∷ a + c ∶ b + d`. -/
theorem proportion_add {a b c d : M} (h : Proportion a b c d) :
    Proportion a b (a + c) (b + d) :=
  Elements.Book5.proposition_12 (n := 1) (a := fun i => if i = 0 then a else c)
    (b := fun i => if i = 0 then b else d) (fun i => by
      match i with
      | ⟨0, _⟩ => exact Proportion.refl a b
      | ⟨1, _⟩ => exact h)

/-- Magnitudes in the ratio of magnitudes that are as a square number to a square number
are so too [Prop. 5.11]. -/
theorem SquareRatio.of_proportion {N : Type*} [Magnitude N] {a b : M} {c d : N}
    (hs : SquareRatio c d) (h : Proportion a b c d) : SquareRatio a b :=
  let ⟨p, q, h'⟩ := hs; ⟨p, q, Elements.Book5.proposition_11 h h'⟩

theorem Rational.self (ρ : Length) : Rational ρ ρ := Or.inl (.refl ρ)

/-- The lesser taken from the greater leaves a remainder. -/
theorem exists_add_eq {a b : M} (h : b < a) : ∃ c, c + b = a :=
  (remainder b a h).imp fun c hc => (add_comm c b).trans hc

/-- Twice a magnitude is the magnitude added to itself. -/
theorem two_mult (a : M) : (2 : ℕ+) • a = a + a := by
  rw [show (2 : ℕ+) = 1 + 1 from rfl, mult_succ, one_mult]

/-- A magnitude and its double are commensurable: it measures both. -/
theorem double_commensurable (a : M) : Commensurable (a + a) a :=
  ⟨a, ⟨2, (two_mult a).symm⟩, .refl a⟩

/-- Twice a magnitude is commensurable with it. -/
theorem twice_commensurable (a : M) : Commensurable ((2 : ℕ+) • a) a :=
  two_mult a ▸ double_commensurable a

/-- Magnitudes of a kind that can be divided into any number of equal parts, as Euclid
divides a magnitude in 10.6: lines by Prop. 6.9, areas by applying them to a line and
dividing the breadth (the instances in `Model.lean`). -/
class Divisible (K : Type*) [Magnitude K] : Prop where
  part : ∀ (a : K) (n : ℕ+), ∃ c, a = n • c

end Elements.Book10
