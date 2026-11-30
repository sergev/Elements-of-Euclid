import Elements.Book8.Prop02

namespace Elements.Book8

open Elements.Book7

/--
If between two numbers `a`, `b` there fall `n` numbers in continued proportion, then as
many will fall in continued proportion between any two numbers `e`, `f` having the same
ratio. Euclid has two numbers fall between; the argument is the same for any multitude.
-/
theorem proposition_8 {n a b e f : ℕ} (he : 0 < e) (hf : 0 < f) (h : FallBetween n a b)
    (hab : a ∶ b ∷ e ∶ f) : FallBetween n e f := by
  obtain ⟨c, hc, hcon, rfl, rfl⟩ := h
  -- as many as `c` are, let so many least numbers `g` having the same ratio be taken
  -- [Props. 7.33, 8.2]: their outermost are prime to one another [Prop. 8.3], and as `e`
  -- to `f` [Prop. 7.14], so the first measures `e` as many times, `k`, as the last
  -- measures `f` [Props. 7.21, 7.20]
  obtain ⟨x, y, k, hx, hy, hk, rfl, rfl⟩ := outer_measured hc hcon he hf hab
  -- as many times, let each of `g` measure the numbers `d`: they are in the same ratio as
  -- `g` [Def. 7.20, Prop. 7.17], so continuously proportional
  have hg := powers_pos hx hy (n + 1)
  have hd : ∀ i, 0 < powers x y (n + 1) i * k := fun i => Nat.mul_pos (hg i) hk
  exact ⟨_, hd, ((powers_continuedIn hx hy _).mul hg hk).continued hd hx hy, rfl, rfl⟩

end Elements.Book8
