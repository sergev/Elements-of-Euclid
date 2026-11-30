import Elements.Book7.Prop16
import Elements.Book7.Prop17

namespace Elements.Book7

/-- The least numbers `a`, `b` of those having the same ratio as them are prime to one
another. -/
theorem proposition_22 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Least a b) :
    PrimeTo a b := by
  -- if not, some number `c` measures them, `d` and `e` times
  intro c ⟨d, hd⟩ ⟨e, he⟩
  by_contra hc1
  have hc := pos_of_mul_left ha hd
  have hd0 := pos_of_mul_right ha hd
  have he0 := pos_of_mul_right hb he
  -- `c` has made `a` and `b` by multiplying `d` and `e` [Def. 7.15, Prop. 7.16]
  rw [proposition_16 hd0 hc] at hd
  rw [proposition_16 he0 hc] at he
  -- so as `d` is to `e`, so is `a` to `b` [Prop. 7.17]
  have h' := proposition_17 hc hd0 he0
  rw [← hd, ← he] at h'
  -- `d`, `e` are less than `a`, `b`: impossible
  exact h d e hd0 he0 h' ⟨hd ▸ lt_mul hd0 (by omega), he ▸ lt_mul he0 (by omega)⟩

end Elements.Book7
