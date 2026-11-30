import Elements.Book7.Prop16
import Elements.Book7.Prop19
import Elements.Book7.Prop20
import Elements.Book7.Prop21
import Elements.Book7.Prop23

namespace Elements.Book7

/-- Euclid's argument in 7.24 and 7.30: a number `e` prime to `a` and measuring the number
`b * a` made by `a` multiplying `b` measures `b`. -/
theorem measures_of_primeTo {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hea : PrimeTo e a) (h : e ∣ b * a) : e ∣ b := by
  -- `e` measures `b * a`, `f` times
  obtain ⟨f, hf⟩ := h
  have hf0 := pos_of_mul_right (Nat.mul_pos hb ha) hf
  -- `e` multiplying `f` makes it, as `a` multiplying `b` [Def. 7.15, Prop. 7.16]; so
  -- `e ∶ a ∷ b ∶ f` [Prop. 7.19]
  have h : e ∶ a ∷ b ∶ f := by
    rw [proposition_19 he ha hb hf0, hf, proposition_16 hf0 he]
  -- `e`, `a` are the least in their ratio [Prop. 7.21], and measure `b`, `f` as many
  -- times [Prop. 7.20]: `e` measures `b`
  obtain ⟨n, hn, -⟩ := proposition_20 hb hf0 he ha (proposition_21 he ha hea) h
  exact ⟨n, hn⟩

/-- If `a` and `b` are prime to `c`, the number `b * a` made by `a` multiplying `b` is
prime to `c`. -/
theorem proposition_24 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hac : PrimeTo a c) (hbc : PrimeTo b c) : PrimeTo c (b * a) := by
  -- if not, some number `e` measures `c` and `d = b * a`
  intro e hec hed
  -- `c` and `a` are prime to one another, and `e` measures `c`: `a`, `e` are prime to
  -- one another [Prop. 7.23]
  have hae : PrimeTo e a := proposition_23 hac.symm hec
  -- so `e` measures `b`, and `c`: but `b`, `c` are prime to one another
  exact hbc e (measures_of_primeTo ha hb (Nat.pos_of_dvd_of_pos hec hc) hae hed) hec

end Elements.Book7
