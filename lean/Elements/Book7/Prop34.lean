import Elements.Book7.Prop16
import Elements.Book7.Prop17
import Elements.Book7.Prop19
import Elements.Book7.Prop20
import Elements.Book7.Prop21
import Elements.Book7.Prop33

namespace Elements.Book7

/-- If `b ∶ e ∷ c ∶ d` and `b` measures `e`, then `c` measures `d` [Prop. 7.19]. -/
theorem measures_of_proportion {b c d e : ℕ} (hb : 0 < b) (he : 0 < e) (hc : 0 < c)
    (hd : 0 < d) (h : b ∶ e ∷ c ∶ d) (hbe : b ∣ e) : c ∣ d := by
  obtain ⟨n, rfl⟩ := hbe
  rw [proposition_19 hb he hc hd] at h
  -- `d * b = c * (b * n)` [Prop. 7.16, associativity -- Missed by Euclid.]
  exact ⟨n, Nat.eq_of_mul_eq_mul_right hb (by rw [h]; ring)⟩

/-- Euclid's argument: if `f`, `e` are the least numbers in the ratio of `a` to `b`, the
number `e * a` made by `a` multiplying `e` is the least that `a` and `b` measure. -/
theorem leastMeasured_of_least {a b e f : ℕ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (he : 0 < e) (hfe : f ∶ e ∷ a ∶ b) (hl : Least f e) : LeastMeasured (e * a) a b := by
  -- `a * e = b * f` [Prop. 7.19]: `b` multiplying `f` makes `c = e * a` too
  have hc : e * a = f * b := by
    rw [proposition_16 ha he, proposition_16 hb hf]
    exact ((proposition_19 hf he ha hb).mp hfe).symm
  refine ⟨Nat.mul_pos he ha, ⟨e, proposition_16 ha he⟩,
    ⟨f, hc.trans (proposition_16 hb hf)⟩, fun d hd ⟨g, hdg⟩ ⟨h, hdh⟩ => ?_⟩
  -- if not least, they measure some `d` less than `c`, `g` and `h` times
  by_contra hlt
  have hg := pos_of_mul_right hd hdg
  have hh := pos_of_mul_right hd hdh
  -- `a` multiplying `g`, and `b` multiplying `h`, make `d`: `a ∶ b ∷ h ∶ g`
  -- [Prop. 7.19]
  have h₁ : a ∶ b ∷ h ∶ g := by
    rw [proposition_19 ha hb hh hg, proposition_16 ha hg, proposition_16 hb hh, ← hdg,
      ← hdh]
  -- and `f ∶ e ∷ h ∶ g` -- Missed by Euclid.
  have h₂ := proportion_trans hf he ha hb hfe h₁
  -- `f`, `e` are the least: `e` measures `g` [Prop. 7.20]
  obtain ⟨n, -, hgn⟩ := proposition_20 hh hg hf he hl h₂
  -- `a` multiplying `e` and `g` makes `c` and `d`: `e ∶ g ∷ c ∶ d` [Prop. 7.17]
  have h₃ := proposition_17 ha he hg
  rw [proposition_16 ha hg, ← hdg] at h₃
  -- `e` measures `g`, so `c` measures `d`, the greater the lesser: impossible
  exact not_measures_of_lt hd (by omega)
    (measures_of_proportion he hg (Nat.mul_pos he ha) hd h₃ ⟨n, hgn⟩)

/-- To find the least number `c` that two given numbers `a`, `b` measure. -/
theorem proposition_34 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c, LeastMeasured c a b := by
  by_cases hp : PrimeTo a b
  · -- prime to one another: they are the least in their ratio [Prop. 7.21], and the
    -- number `a` multiplying `b` makes is the least they measure
    exact ⟨b * a, leastMeasured_of_least ha hb ha hb (Proportion.refl ha hb)
      (proposition_21 ha hb hp)⟩
  · -- not prime to one another: the least `f`, `e` in the ratio of `a`, `b` [Prop. 7.33]
    obtain ⟨f, e, hf, he, hfe, hl⟩ := proposition_33' ha hb
    exact ⟨e * a, leastMeasured_of_least ha hb hf he hfe hl⟩

end Elements.Book7
