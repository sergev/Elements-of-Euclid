import Elements.Book7.Prop02

namespace Elements.Book7

/-- To find the greatest common measure of three numbers `a`, `b`, `c` not prime to one
another. It is the greatest common measure of `c` and that of `a`, `b`; if the latter
measures `c`, it is itself, which is Euclid's first case. -/
theorem proposition_3 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ¬ PrimeTo₃ a b c) : ∃ g, 1 < g ∧ GreatestCommonMeasure₃ g a b c := by
  -- some number `k` measures `a`, `b` and `c`
  simp only [PrimeTo₃, not_forall] at h
  obtain ⟨k, hka, hkb, hkc, hk⟩ := h
  -- the greatest common measure `d` of `a`, `b` [Prop. 7.2]
  obtain ⟨d, -, hd⟩ := proposition_2 ha hb fun h' => hk (h' k hka hkb)
  have hdpos := Nat.pos_of_dvd_of_pos hd.1 ha
  -- `k` measures `d` [Prop. 7.2 corr.] and `c`, so they are not prime to one another:
  -- their greatest common measure `e` [Prop. 7.2]
  obtain ⟨e, he1, hed, hec, hgreat⟩ := proposition_2 hdpos hc fun h' =>
    hk (h' k (proposition_2_corollary ha hb hd hka hkb) hkc)
  -- `e` measures `d`, so `a` and `b`; and it measures `c`
  refine ⟨e, he1, measures_trans hed hd.1, measures_trans hed hd.2.1, hec,
    fun f hfa hfb hfc => ?_⟩
  -- a number `f` measuring `a`, `b`, `c` measures `d` [Prop. 7.2 corr.], and `c`: it is
  -- not greater than `e`
  exact hgreat f (proposition_2_corollary ha hb hd hfa hfb) hfc

end Elements.Book7
