import Elements.Book7.Prop36
import Elements.Book7.Prop37
import Elements.Book7.Prop38

namespace Elements.Book7

/--
To find the least number `g` that has given parts: an `a`th part, a `b`th part and a `c`th
part.
-/
theorem proposition_39 {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ g, 0 < g ∧ (∃ x, PartOf x g a) ∧ (∃ y, PartOf y g b) ∧ (∃ z, PartOf z g c) ∧
      ∀ h, 0 < h → (∃ x, PartOf x h a) → (∃ y, PartOf y h b) → (∃ z, PartOf z h c) →
        g ≤ h := by
  -- the numbers called the same as the parts are `a`, `b`, `c`; the least number `g`
  -- they measure [Prop. 7.36]
  obtain ⟨g, hg, hag, hbg, hcg, hleast⟩ := proposition_36 (a := a) (b := b) (c := c)
    (by omega) (by omega) (by omega)
  -- `g` has parts called the same as `a`, `b`, `c` [Prop. 7.37]
  refine ⟨g, hg, proposition_37 ha hag, proposition_37 hb hbg, proposition_37 hc hcg,
    fun h hh ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ => ?_⟩
  -- a number `h` less than `g` with these parts is measured by `a`, `b`, `c`
  -- [Prop. 7.38]: impossible
  exact hleast h hh (proposition_38 (pos_of_mul_left hh hx.2) hx)
    (proposition_38 (pos_of_mul_left hh hy.2) hy) (proposition_38 (pos_of_mul_left hh hz.2) hz)

end Elements.Book7
