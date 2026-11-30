import Elements.Book8.Prop01

namespace Elements.Book8

open Elements.Book7

/--
The numbers Euclid finds in 8.2, in the ratio of `a` to `b`, `n + 1` of them: from `n`
of them, `a` multiplying each makes the first `n`, and `b` multiplying the last makes the
last (`A` multiplying `C`, `D`, `E` makes `F`, `G`, `H`, and `B` multiplying `E` makes
`K`). The count starts from the unit, alone: one step makes `a`, `b`.
-/
def powers (a b : ℕ) : (n : ℕ) → Fin (n + 1) → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun i => Fin.lastCases (powers a b n (Fin.last n) * b)
      (fun j => powers a b n j * a) i

theorem powers_castSucc (a b n : ℕ) (i : Fin (n + 1)) :
    powers a b (n + 1) i.castSucc = powers a b n i * a := by
  simp only [powers, Fin.lastCases_castSucc]

theorem powers_last (a b n : ℕ) :
    powers a b (n + 1) (Fin.last (n + 1)) = powers a b n (Fin.last n) * b := by
  simp only [powers, Fin.lastCases_last]

theorem powers_zero (a b n : ℕ) : powers a b (n + 1) 0 = powers a b n 0 * a :=
  powers_castSucc a b n 0

/-- From the unit: `powers 1 a k` are the unit, `a`, `a * a`, …, continuously
proportional in the ratio of the unit to `a`. The first is the unit. -/
theorem powers_one_zero (a k : ℕ) : powers 1 a k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powers_zero, ih]

/-- The first of `powers a b k` is the last from the unit in the ratio of the unit to `a`
(`a` made by multiplying itself `k` times, 8.2's corollary). -/
theorem powers_zero_eq (a b k : ℕ) : powers a b k 0 = powers 1 a k (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powers_zero, powers_last, ih]

/-- The last of `powers a b k` is the last from the unit in the ratio of the unit to
`b`. -/
theorem powers_last_eq (a b k : ℕ) :
    powers a b k (Fin.last k) = powers 1 b k (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powers_last, powers_last, ih]

/-- The outermost of three are squares. -/
theorem powers_two (x y : ℕ) : powers x y 2 0 = x * x ∧ powers x y 2 (Fin.last 2) = y * y :=
  ⟨by show 1 * x * x = _; rw [Nat.one_mul], by show 1 * y * y = _; rw [Nat.one_mul]⟩

/-- The outermost of four are cubes. -/
theorem powers_three (x y : ℕ) :
    powers x y 3 0 = x * x * x ∧ powers x y 3 (Fin.last 3) = y * y * y :=
  ⟨by show 1 * x * x * x = _; rw [Nat.one_mul],
    by show 1 * y * y * y = _; rw [Nat.one_mul]⟩

theorem powers_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (i : Fin (n + 1)) :
    0 < powers a b n i := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [powers_last]; exact Nat.mul_pos (ih _) hb
    | cast i => rw [powers_castSucc]; exact Nat.mul_pos (ih _) ha

/-- The numbers are continuously proportional in the ratio of `a` to `b`: each is to the
next as `a` to `b`, by 7.17 (`a` multiplying both) or 7.18 (`a`, `b` multiplying the
last). -/
theorem powers_continuedIn {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ContinuedIn (powers a b n) a b := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i
    induction i using Fin.lastCases with
    | last =>
      -- `a`, `b` multiplying the last make the last two: as `a` is to `b`, so are they
      -- [Prop. 7.18]
      rw [Fin.succ_last, powers_last, powers_castSucc]
      exact (Elements.Book7.proposition_18 ha hb (powers_pos ha hb n _)).symm
    | cast i =>
      -- `a` multiplying two of them makes two in the same ratio [Prop. 7.17], which is
      -- that of `a` to `b`
      rw [Fin.succ_castSucc, powers_castSucc, powers_castSucc]
      exact proportion_mul (powers_pos ha hb n _) (powers_pos ha hb n _) ha (ih i)

/--
If `a`, `b` are prime to one another, so are the outermost of the numbers. Euclid cites
7.27, for squares and cubes; for any multitude it is 7.24 and 7.26, once for each step:
the first is prime to `b`, `a` to the last, and the first to the last.
-/
theorem powers_primeTo {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : PrimeTo a b) (n : ℕ) :
    PrimeTo (powers a b n 0) (powers a b n (Fin.last n)) := by
  have hp := powers_pos ha hb
  suffices PrimeTo (powers a b n 0) (powers a b n (Fin.last n)) ∧
      PrimeTo (powers a b n 0) b ∧ PrimeTo a (powers a b n (Fin.last n)) from this.1
  induction n with
  | zero =>
    have h1 : ∀ c, PrimeTo 1 c := fun c d hd _ => Nat.dvd_one.mp hd
    exact ⟨h1 1, h1 b, (h1 a).symm⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [powers_zero, powers_last]
    refine ⟨Elements.Book7.proposition_26 ha (hp n 0) hb (hp n _) h h₂ h₃ h₁,
      (Elements.Book7.proposition_24 ha (hp n 0) hb h h₂).symm,
      Elements.Book7.proposition_24 hb (hp n _) ha h.symm h₃.symm⟩

/--
To find the least numbers, as many as may be prescribed, continuously proportional in a
given ratio, of `a` to `b` in least numbers: `powers a b n`, `n + 1` of them. Euclid finds
three and four; the construction is the same for any multitude, one step at a time.
-/
theorem proposition_2 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Least a b) (n : ℕ) :
    (∀ i, 0 < powers a b n i) ∧ ContinuedIn (powers a b n) a b ∧
      LeastSeq (powers a b n) := by
  -- `a`, `b` are the least, so prime to one another [Prop. 7.22]; so are the outermost
  -- [Prop. 7.27], and the numbers are the least [Prop. 8.1]
  have hp := Elements.Book7.proposition_22 ha hb h
  exact ⟨powers_pos ha hb n, powers_continuedIn ha hb n,
    proposition_1 (powers_pos ha hb n) (powers_primeTo ha hb hp n)⟩

/--
What Euclid does with continuously proportional numbers `c`: let the least numbers `x`,
`y` in the ratio of the first to the second be taken [Prop. 7.33], and the least numbers
in that ratio, as many as `c` [Prop. 8.2]. They have the same ratios as `c`, and their
outermost are prime to one another [Props. 7.22, 7.27], as in 8.3.
-/
theorem least_of_continued {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : ∀ i, 0 < c i)
    (hcon : Continued c) :
    ∃ x y, 0 < x ∧ 0 < y ∧ Least x y ∧ SameRatios c (powers x y n) ∧
      PrimeTo (powers x y n 0) (powers x y n (Fin.last n)) := by
  obtain ⟨x, y, hx, hy, hxy, hl⟩ := Elements.Book7.proposition_33' (hc 0) (hc 1)
  exact ⟨x, y, hx, hy, hl,
    (powers_continuedIn hx hy n).sameRatios hx hy hc (hcon.in_ratio hc hxy.symm),
    powers_primeTo hx hy (Elements.Book7.proposition_22 hx hy hl) n⟩

/--
Numbers `e`, `f` in the ratio of the outermost of continuously proportional numbers `c`
are the outermost of the least numbers in the same ratio taken some `m` times: via
equality, the outermost of the least are as those of `c` [Prop. 7.14]; they are prime, so
the least [Prop. 7.21], and measure `e`, `f` an equal number of times [Prop. 7.20].
-/
theorem outer_measured {n e f : ℕ} {c : Fin (n + 1) → ℕ} (hc : ∀ i, 0 < c i)
    (hcon : Continued c) (he : 0 < e) (hf : 0 < f) (h : c 0 ∶ c (Fin.last n) ∷ e ∶ f) :
    ∃ x y m, 0 < x ∧ 0 < y ∧ 0 < m ∧ e = powers x y n 0 * m ∧
      f = powers x y n (Fin.last n) * m := by
  obtain ⟨x, y, hx, hy, -, hsame, hprime⟩ := least_of_continued hc hcon
  have hp := powers_pos hx hy n
  obtain ⟨m, h₁, h₂⟩ := Elements.Book7.proposition_20 he hf (hp 0) (hp _)
    (Elements.Book7.proposition_21 (hp 0) (hp _) hprime)
    (proportion_trans (hp 0) (hp _) (hc 0) (hc _) (hsame.extremes hp hc _).symm h)
  exact ⟨x, y, m, hx, hy, pos_of_mul_right he h₁, h₁, h₂⟩

/-- Any least numbers `c` continuously proportional are Euclid's numbers, in the least
numbers of the ratio of the first to the second [Props. 7.33, 8.2]. -/
theorem eq_powers {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : ∀ i, 0 < c i) (hcon : Continued c)
    (hl : LeastSeq c) :
    ∃ a b, 0 < a ∧ 0 < b ∧ Least a b ∧ c = powers a b n := by
  obtain ⟨a, b, ha, hb, hlab, hsame, -⟩ := least_of_continued hc hcon
  exact ⟨a, b, ha, hb, hlab,
    LeastSeq.eq (powers_pos ha hb n) hc (proposition_2 ha hb hlab n).2.2 hl hsame⟩

/--
So it is clear that if three continuously proportional numbers are the least of those
having the same ratio as them, the outermost of them are squares, and, if four, cubes:
of the least numbers in their ratio. They may be squares of the unit (`1`, `2`, `4`).
-/
theorem proposition_2_corollary :
    (∀ c : Fin 3 → ℕ, (∀ i, 0 < c i) → Continued c → LeastSeq c →
      ∃ p q, c 0 = p * p ∧ c 2 = q * q) ∧
    (∀ c : Fin 4 → ℕ, (∀ i, 0 < c i) → Continued c → LeastSeq c →
      ∃ p q, c 0 = p * p * p ∧ c 3 = q * q * q) := by
  constructor <;> intro c hc hcon hl <;> obtain ⟨a, b, -, -, -, rfl⟩ := eq_powers hc hcon hl
  · exact ⟨a, b, powers_two a b⟩
  · exact ⟨a, b, powers_three a b⟩

end Elements.Book8
