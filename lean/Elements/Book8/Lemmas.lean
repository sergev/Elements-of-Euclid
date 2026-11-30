import Elements.Book8.Definitions

/-
What Book 8 does again and again with any multitude of numbers: ex aequali along a
sequence (Prop. 7.14, one step at a time), and the least numbers in given ratios being
equal to one another. Euclid's "similarly" is induction on the multitude.
-/

namespace Elements.Book8

open Elements.Book7

/-- Numbers the same ratio as themselves, the first to the first and the second to the
second, both being once themselves (Def. 7.20). -/
theorem proportion_self (a b : ℕ) : a ∶ a ∷ b ∶ b :=
  proportion_iff.mpr ⟨1, 1, a, b, Nat.one_pos, Nat.one_pos, (Nat.mul_one a).symm,
    (Nat.mul_one a).symm, (Nat.mul_one b).symm, (Nat.mul_one b).symm⟩

/-- Numbers taken `k` times are in the ratio of the numbers [Prop. 7.17]. -/
theorem proportion_mul {a b r s k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : a ∶ b ∷ r ∶ s) : a * k ∶ b * k ∷ r ∶ s :=
  proportion_trans (Nat.mul_pos ha hk) (Nat.mul_pos hb hk) ha hb
    (Elements.Book7.proposition_17 hk ha hb).symm h

/-- Two ratios, the same as two ratios that are the same, are the same [Prop. 5.11]. -/
theorem proportion_through {x y z w a b c d : ℕ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hxy : x ∶ y ∷ a ∶ b) (h : a ∶ b ∷ c ∶ d)
    (hzw : z ∶ w ∷ c ∶ d) : x ∶ y ∷ z ∶ w :=
  proportion_trans hx hy ha hb hxy (proportion_trans ha hb hc hd h hzw.symm)

/-- Numbers in the same ratios are, via equality, the first to each as the first to each
[Prop. 7.14]: `b 0 ∶ b i ∷ a 0 ∶ a i`, by 7.14 for three numbers, once for each. -/
theorem SameRatios.extremes {n : ℕ} {a b : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (h : SameRatios b a) (i : Fin (n + 1)) :
    b 0 ∶ b i ∷ a 0 ∶ a i := by
  induction i using Fin.induction with
  | zero => exact proportion_self (b 0) (a 0)
  | succ i ih =>
    exact Elements.Book7.proposition_14' (hb 0) (hb _) (hb _) (ha 0) (ha _) (ha _) ih
      (h i)

/-- Alternately [Prop. 7.13]: the first of `b` is to the first of `a` as each of `b` to
each of `a`. -/
theorem SameRatios.alt {n : ℕ} {a b : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (h : SameRatios b a) (i : Fin (n + 1)) :
    b 0 ∶ a 0 ∷ b i ∶ a i :=
  Elements.Book7.proposition_13 (hb 0) (hb i) (ha 0) (ha i) (h.extremes ha hb i)

/-- Numbers continuously proportional in the same ratio have the same ratios
[Prop. 5.11]. -/
theorem ContinuedIn.sameRatios {n r s : ℕ} {a b : Fin (n + 1) → ℕ} (hr : 0 < r)
    (hs : 0 < s) (hb : ∀ i, 0 < b i) (ha : ContinuedIn a r s) (hb' : ContinuedIn b r s) :
    SameRatios b a :=
  fun i => proportion_trans (hb _) (hb _) hr hs (hb' i) (ha i).symm

/-- Numbers continuously proportional in the ratio of `r` to `s` are continuously
proportional: each to the next as the first to the second [Prop. 5.11]. -/
theorem ContinuedIn.continued {n r s : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hr : 0 < r) (hs : 0 < s) (h : ContinuedIn a r s) : Continued a := by
  intro i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have h0 : a 0 ∶ a 1 ∷ r ∶ s := h 0
  exact proportion_trans (ha _) (ha _) hr hs (h i) h0.symm

/-- Continuously proportional numbers are so in any ratio the first has to the second
[Prop. 5.11]. -/
theorem Continued.in_ratio {n r s : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (h : Continued a) (hrs : a 0 ∶ a 1 ∷ r ∶ s) : ContinuedIn a r s :=
  fun i => proportion_trans (ha _) (ha _) (ha 0) (ha 1) (h i) hrs

/-- Numbers continuously proportional in a ratio, taken `k` times, are so in that ratio
[Prop. 7.17]. -/
theorem ContinuedIn.mul {n r s k : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hk : 0 < k) (h : ContinuedIn a r s) : ContinuedIn (fun i => a i * k) r s :=
  fun i => proportion_mul (ha _) (ha _) hk (h i)

/--
The least numbers having the same ratios are one: if `a` and `b` are both least, in the
same ratios, they are equal, each to each. Euclid takes it for granted (8.3: "and they are
equal in multitude, so each is equal to each"). Alternately, as `b 0` is to `a 0`, so is
each of `b` to each of `a`: if `b 0` were less than `a 0`, each of `b` would be less than
each of `a` [Prop. 5.13], and `a` would not be the least; and the same the other way
round. So `b 0` is `a 0`, and the rest are equal [Prop. 5.9]. -- Missed by Euclid.
-/
theorem LeastSeq.eq {n : ℕ} {a b : Fin (n + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hla : LeastSeq a) (hlb : LeastSeq b) (h : SameRatios b a) :
    b = a := by
  have halt := h.alt ha hb
  have h' : SameRatios a b := fun i => (h i).symm
  have hlt : ¬ b 0 < a 0 := fun hlt =>
    hla b hb h fun i => lt_of_proportion (ha 0) (hb 0) (ha i) (halt i).inv hlt
  have hgt : ¬ a 0 < b 0 := fun hgt =>
    hlb a ha h' fun i => lt_of_proportion (hb 0) (ha 0) (hb i) (halt i) hgt
  have h0 : b 0 = a 0 := by omega
  funext i
  have := Elements.Book7.proposition_13 (hb 0) (ha 0) (hb i) (ha i) (halt i)
  rw [h0] at this
  exact (eq_of_proportion (ha 0) (hb i) this)

/-! One or two numbers falling between: three or four numbers, as Euclid has them. -/

/-- Three numbers `a`, `e`, `b`. -/
def three (a e b : ℕ) : Fin 3 → ℕ :=
  fun i => if i.val = 0 then a else if i.val = 1 then e else b

/-- Four numbers `a`, `e`, `f`, `b`. -/
def four (a e f b : ℕ) : Fin 4 → ℕ :=
  fun i => if i.val = 0 then a else if i.val = 1 then e else if i.val = 2 then f else b

theorem three_pos {a e b : ℕ} (ha : 0 < a) (he : 0 < e) (hb : 0 < b) :
    ∀ i, 0 < three a e b i := fun i => by
  unfold three
  split_ifs <;> assumption

theorem four_pos {a e f b : ℕ} (ha : 0 < a) (he : 0 < e) (hf : 0 < f) (hb : 0 < b) :
    ∀ i, 0 < four a e f b i := fun i => by
  unfold four
  split_ifs <;> assumption

/-- `a`, `e`, `b` are continuously proportional when `a ∶ e ∷ e ∶ b`. -/
theorem three_continued {a e b : ℕ} (ha : 0 < a) (he : 0 < e) (h : a ∶ e ∷ e ∶ b) :
    Continued (three a e b) := fun ⟨i, hi⟩ =>
  match i, hi with
  | 0, _ => Proportion.refl ha he
  | 1, _ => h.symm

/-- `a`, `e`, `f`, `b` are continuously proportional when `a ∶ e ∷ e ∶ f` and
`e ∶ f ∷ f ∶ b`. -/
theorem four_continued {a e f b : ℕ} (ha : 0 < a) (he : 0 < e) (hf : 0 < f) (hb : 0 < b)
    (h₁ : a ∶ e ∷ e ∶ f) (h₂ : e ∶ f ∷ f ∶ b) : Continued (four a e f b) :=
  fun ⟨i, hi⟩ => match i, hi with
  | 0, _ => Proportion.refl ha he
  | 1, _ => h₁.symm
  | 2, _ => proportion_trans hf hb he hf h₂.symm h₁.symm

/-- One number `e` falls between `a` and `b` when `a ∶ e ∷ e ∶ b`. -/
theorem fallBetween_one {a e b : ℕ} (ha : 0 < a) (he : 0 < e) (hb : 0 < b)
    (h : a ∶ e ∷ e ∶ b) : FallBetween 1 a b :=
  ⟨three a e b, three_pos ha he hb, three_continued ha he h, rfl, rfl⟩

/-- Two numbers `e`, `f` fall between `a` and `b` when `a ∶ e ∷ e ∶ f` and
`e ∶ f ∷ f ∶ b`. -/
theorem fallBetween_two {a e f b : ℕ} (ha : 0 < a) (he : 0 < e) (hf : 0 < f)
    (hb : 0 < b) (h₁ : a ∶ e ∷ e ∶ f) (h₂ : e ∶ f ∷ f ∶ b) : FallBetween 2 a b :=
  ⟨four a e f b, four_pos ha he hf hb, four_continued ha he hf hb h₁ h₂, rfl, rfl⟩

/-- If one number falls between `a` and `b`, it is some `e` with `a ∶ e ∷ e ∶ b`. -/
theorem FallBetween.one {a b : ℕ} (h : FallBetween 1 a b) :
    0 < a ∧ 0 < b ∧ ∃ e, 0 < e ∧ a ∶ e ∷ e ∶ b := by
  obtain ⟨c, hc, hcon, rfl, rfl⟩ := h
  exact ⟨hc 0, hc _, c 1, hc 1, (hcon 1).symm⟩

/-- If two numbers fall between `a` and `b`, they are some `e`, `f` with
`a ∶ e ∷ e ∶ f` and `e ∶ f ∷ f ∶ b`. -/
theorem FallBetween.two {a b : ℕ} (h : FallBetween 2 a b) :
    0 < a ∧ 0 < b ∧ ∃ e f, 0 < e ∧ 0 < f ∧ a ∶ e ∷ e ∶ f ∧ e ∶ f ∷ f ∶ b := by
  obtain ⟨c, hc, hcon, rfl, rfl⟩ := h
  have h₂ : c 2 ∶ c 3 ∷ c 0 ∶ c 1 := hcon 2
  exact ⟨hc 0, hc _, c 1, c 2, hc 1, hc 2, (hcon 1).symm,
    proportion_trans (hc 1) (hc 2) (hc 0) (hc 1) (hcon 1) h₂.symm⟩

/-- The mean of a squared ratio falls between [Prop. 5.11]. -/
theorem SquaredRatio.fallBetween {c d a b : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (h : SquaredRatio c d a b) : FallBetween 1 c d := by
  obtain ⟨x, hx, h₁, h₂⟩ := h
  exact fallBetween_one hc hx hd (proportion_trans hc hx ha hb h₁ h₂.symm)

/-- The means of a cubed ratio fall between [Prop. 5.11]. -/
theorem CubedRatio.fallBetween {c d a b : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (h : CubedRatio c d a b) : FallBetween 2 c d := by
  obtain ⟨x, y, hx, hy, h₁, h₂, h₃⟩ := h
  exact fallBetween_two hc hx hy hd (proportion_trans hc hx ha hb h₁ h₂.symm)
    (proportion_trans hx hy ha hb h₂ h₃.symm)

/-- The squared ratio of a ratio is that of the same ratio [Prop. 5.11]. -/
theorem SquaredRatio.of_ratio {c d a b e f : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (h : SquaredRatio c d a b) (hab : a ∶ b ∷ e ∶ f) :
    SquaredRatio c d e f := by
  obtain ⟨x, hx, h₁, h₂⟩ := h
  exact ⟨x, hx, proportion_trans hc hx ha hb h₁ hab, proportion_trans hx hd ha hb h₂ hab⟩

/-- The cubed ratio of a ratio is that of the same ratio [Prop. 5.11]. -/
theorem CubedRatio.of_ratio {c d a b e f : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (h : CubedRatio c d a b) (hab : a ∶ b ∷ e ∶ f) : CubedRatio c d e f := by
  obtain ⟨x, y, hx, hy, h₁, h₂, h₃⟩ := h
  exact ⟨x, y, hx, hy, proportion_trans hc hx ha hb h₁ hab,
    proportion_trans hx hy ha hb h₂ hab, proportion_trans hy hd ha hb h₃ hab⟩

end Elements.Book8
