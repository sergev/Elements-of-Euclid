import Elements.Book8.Prop02
import Elements.Book8.Prop14

namespace Elements.Book8

open Elements.Book7

/--
If three numbers `a`, `b`, `c` are continuously proportional, and the first is square,
the third is also square.

Euclid: `a` and `c` are similar plane numbers [Prop. 8.20], and `a` is square, so `c` is
square [Def. 7.21]. That does not follow: the sides 8.20 finds for a square need not be
equal (`4` is `1 * 4`). The step is 8.21's: `a`, `c` are `x * x`, `y * y` taken `m`
times; `x * x` measures the square `a`, so `x` measures its side [Prop. 8.14], and `m` is
a square. -- Missed by Euclid.
-/
theorem proposition_22 {a b c : ℕ} (hb : 0 < b) (hc : 1 < c) (h : a ∶ b ∷ b ∶ c)
    (ha : SquareNumber a) : SquareNumber c := by
  obtain ⟨p, hp, rfl⟩ := ha
  have ha : 0 < p * p := Nat.mul_pos (by omega) (by omega)
  have hc0 : 0 < c := by omega
  -- `a`, `c` are the least numbers `x * x`, `y * y` in their ratio, taken `m` times
  -- [Props. 8.2 corollary, 7.20]
  obtain ⟨x, y, m, hx, hy, hm, h₁, h₂⟩ := outer_measured (three_pos ha hb hc0)
    (three_continued ha hb h) ha hc0 (Proportion.refl ha hc0)
  rw [(powers_two x y).1] at h₁
  rw [(powers_two x y).2] at h₂
  -- `x * x` measures `p * p`, so `x` measures `p` [Prop. 8.14]
  obtain ⟨t, rfl⟩ := (proposition_14 hx (by omega)).1 ⟨m, h₁⟩
  -- so `m` is `t * t` [Prop. 7.16; associativity -- Missed by Euclid.]
  obtain rfl : m = t * t := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hx) (by
    rw [← h₁]; ring)
  -- and `c` is the square of `y * t` [Prop. 7.16; associativity -- Missed by Euclid.]
  refine ⟨y * t, Nat.lt_of_not_le fun hyt => ?_, by rw [h₂]; ring⟩
  have := Nat.mul_le_mul hyt hyt
  rw [Nat.mul_one, show y * t * (y * t) = c by rw [h₂]; ring] at this
  omega

end Elements.Book8
