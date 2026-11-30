import Elements.Book7.Prop12
import Elements.Book7.Prop13

namespace Elements.Book7

/--
The least numbers `c`, `d` of those having the same ratio measure those having the same
ratio as them, `a` and `b`, an equal number of times, the greater the greater and the
lesser the lesser.
-/
theorem proposition_20 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hl : Least c d) (h : c ∶ d ∷ a ∶ b) : ∃ n, a = c * n ∧ b = d * n := by
  -- alternately [Prop. 7.13], whichever `c` is of `a`, `d` is the same of `b`
  -- [Def. 7.20]: `c` is `m` parts `x` of `a`, and `d` as many parts `y` of `b`
  obtain ⟨m, n, x, y, hm, -, rfl, rfl, rfl, rfl⟩ :=
    proportion_iff.mp (proposition_13 hc hd ha hb h)
  have hx := pos_of_mul_left hc rfl
  have hy := pos_of_mul_left hd rfl
  -- as `x` is to `y`, so `c` is to `d` [Prop. 7.12]; were `c` parts of `a`, `x`, `y`
  -- would be less than `c`, `d`: impossible. So `m` is the unit
  obtain rfl : m = 1 := by
    by_contra h1
    exact hl x y hx hy (proposition_12_equal hx hy hm)
      ⟨lt_mul hx (by omega), lt_mul hy (by omega)⟩
  -- `c` is part of `a`, and `d` the same part of `b`
  exact ⟨n, by rw [Nat.mul_one], by rw [Nat.mul_one]⟩

end Elements.Book7
