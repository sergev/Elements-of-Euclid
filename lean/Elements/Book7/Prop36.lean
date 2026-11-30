import Elements.Book7.Prop34
import Elements.Book7.Prop35

namespace Elements.Book7

/-- To find the least number that three given numbers `a`, `b`, `c` measure. It is the
least that `c` measures with the least `d` that `a`, `b` measure; if `c` measures `d`, it
is `d`, which is Euclid's first case. -/
theorem proposition_36 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ d, LeastMeasured₃ d a b c := by
  -- the least number `d` that `a` and `b` measure [Prop. 7.34]
  obtain ⟨d, hd⟩ := proposition_34 ha hb
  -- the least number `e` that `c` and `d` measure [Prop. 7.34]
  obtain ⟨e, he0, hce, hde, hleast⟩ := proposition_34 hc hd.1
  -- `a`, `b` measure `d`, which measures `e`; and `c` measures `e`
  refine ⟨e, he0, measures_trans hd.2.1 hde, measures_trans hd.2.2.1 hde, hce,
    fun f hf haf hbf hcf => ?_⟩
  -- a number `f` that they measure is measured by `d` [Prop. 7.35], and by `c`: it is
  -- not less than `e`
  exact hleast f hf hcf (proposition_35 hd haf hbf)

end Elements.Book7
