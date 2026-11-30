import SystemE
import Elements.Book1.Prop05
import Elements.Book1.Prop06
import Elements.Book1.Prop31
import Elements.Book6.Prop02

namespace Elements.Book6

open Elements.Book5

/--
The figure of Prop. 6.3: through `c`, `CE` parallel to `DA` [Prop. 1.31], meeting `BA`
produced at `e`: if `BA` did not meet it, `BA` and `AD` would be two parallels to `CE`
through `a` (Post. 5). The angle `ace` is equal to `cad`, alternate, and `bad` to `aec`,
exterior and interior [Prop. 1.29].
-/
theorem proposition_3_figure : ∀ (a b c d : Point) (AB BC CA AD : Line),
  formTriangle a b c AB BC CA ∧ between b d c ∧ a.onLine AD ∧ d.onLine AD →
  ∃ (e : Point) (CE : Line), e.onLine AB ∧ e.onLine CE ∧ c.onLine CE ∧ between b a e ∧
  ¬(AD.intersectsLine CE) ∧ ∠ a:c:e = ∠ c:a:d ∧ ∠ b:a:d = ∠ a:e:c :=
by
  euclid_intros
  euclid_apply (Elements.Book1.proposition_31 c a d AD) as CE
  have : AB.intersectsLine CE := by
    by_contra
    euclid_finish
  euclid_apply (intersection_lines AB CE) as e
  euclid_apply (Elements.Book1.proposition_29_alternate e d c a CE AD CA)
  euclid_apply (Elements.Book1.proposition_29_exterior d c b a e AD CE AB)
  use e, CE
  euclid_finish

/--
If the angle `bac` of the triangle `abc` is cut in half by `AD`, meeting the base at `d`,
the segments of the base have the same ratio as the remaining sides: `bd : dc :: ba : ac`.
-/
theorem proposition_3 : ∀ (a b c d : Point) (AB BC CA : Line),
  formTriangle a b c AB BC CA ∧ between b d c ∧ ∠ b:a:d = ∠ d:a:c →
  (b─d) ∶ (d─c) ∷ (b─a) ∶ (a─c) :=
by
  euclid_intros
  euclid_apply (line_from_points a d) as AD
  euclid_apply (proposition_3_figure a b c d AB BC CA AD) as (e, CE)
  -- `ACE` is equal to `CAD`, and `BAD` to `AEC` [Prop. 1.29]; so `ACE` is equal to `AEC`,
  -- and `AE` to `AC` [Prop. 1.6]
  euclid_apply (Elements.Book1.proposition_6 a e c AB CE CA)
  -- `AD` is parallel to the side `EC` of the triangle `BCE`: `BD : DC :: BA : AE`
  -- [Props. 6.2, 5.7 corollary]
  have h₁ := proposition_2 b c e d a BC CE AB AD
    ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›, by euclid_finish⟩
  -- `AE` is equal to `AC`: `BA : AE :: BA : AC` [Prop. 5.7], so `BD : DC :: BA : AC`
  -- [Prop. 5.11]
  exact h₁.inv.congr

/--
If the segments of the base have the same ratio as the remaining sides of the triangle,
`bd : dc :: ba : ac`, the straight line `AD` cuts the angle `bac` in half.
-/
theorem proposition_3' : ∀ (a b c d : Point) (AB BC CA : Line),
  formTriangle a b c AB BC CA ∧ between b d c ∧ (b─d) ∶ (d─c) ∷ (b─a) ∶ (a─c) →
  ∠ b:a:d = ∠ d:a:c :=
by
  euclid_intros
  euclid_apply (line_from_points a d) as AD
  euclid_apply (proposition_3_figure a b c d AB BC CA AD) as (e, CE)
  -- `BD : DC :: BA : AE` [Props. 6.2, 5.7 corollary]
  have h₁ : (b─d) ∶ (d─c) ∷ (b─a) ∶ (e─a) := (proposition_2 b c e d a BC CE AB AD
    ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›, by euclid_finish⟩).inv.congr
  -- so `BA : AC :: BA : AE` [Prop. 5.11], and `AC` is equal to `AE` [Prop. 5.9]
  have : |(a─c)| = |(e─a)| :=
    (‹(b─d) ∶ (d─c) ∷ (b─a) ∶ (a─c)›.symm.trans h₁).eq_right rfl

  -- so `AEC` is equal to `ACE` [Prop. 1.5], and they are equal to `BAD`, `CAD`
  -- [Prop. 1.29]
  euclid_apply (Elements.Book1.proposition_5' a e c AB CE CA)
  euclid_finish

end Elements.Book6
