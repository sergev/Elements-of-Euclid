import Elements.Book1.Prop03
import Elements.Book1.Prop04
import Elements.Book1.Prop16

namespace Elements.Book1

-- No side of ABC is greater than the corresponding side of DEF.
theorem proposition_26_not_greater : ∀ (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  formTriangle a b c AB BC AC ∧ formTriangle d e f DE EF DF ∧
  (∠ a:b:c = ∠ d:e:f) ∧ (∠ b:c:a = ∠ e:f:d) ∧ (|(b─c)| = |(e─f)| ∨ |(a─b)| = |(d─e)|) →
  ¬(|(a─b)| > |(d─e)|) ∧ ¬(|(b─c)| > |(e─f)|) :=
by
  euclid_intros
  split_ors
  · have : ¬(|(a─b)| > |(d─e)|) := by
      by_contra
      euclid_apply (proposition_3 b a e d AB DE) as g
      euclid_apply (line_from_points g c) as GC
      euclid_apply (proposition_4 b g c e d f AB GC BC DE DF EF)
      euclid_finish
    euclid_finish
  · have : ¬(|(b─c)| > |(e─f)|) := by
      by_contra
      euclid_apply (proposition_3 b c e f BC EF) as h
      euclid_apply (line_from_points a h) as AH
      euclid_apply (proposition_4 b a h e d f AB AH BC DE DF EF)
      euclid_apply (proposition_16 a c h b AC BC AH)
      euclid_finish
    euclid_finish

theorem proposition_26 : ∀ (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  formTriangle a b c AB BC AC ∧ formTriangle d e f DE EF DF ∧
  (∠ a:b:c = ∠ d:e:f) ∧ (∠ b:c:a = ∠ e:f:d) ∧ (|(b─c)| = |(e─f)| ∨ |(a─b)| = |(d─e)|) →
  (|(a─b)| = |(d─e)|) ∧ (|(b─c)| = |(e─f)|) ∧ (|(a─c)| = |(d─f)|) ∧ (∠ b:a:c = ∠ e:d:f) ∧
  Triangle.area △ a:b:c = Triangle.area △ d:e:f :=
by
  euclid_intros
  euclid_apply (proposition_26_not_greater a b c d e f AB BC AC DE EF DF)
  -- Omitted by Euclid: nor is the side of DEF the greater.
  have := (‹|(b─c)| = |(e─f)| ∨ |(a─b)| = |(d─e)|›).imp Eq.symm Eq.symm
  euclid_apply (proposition_26_not_greater d e f a b c DE EF DF AB BC AC)
  euclid_apply (proposition_4 b a c e d f AB AC BC DE DF EF)
  euclid_finish

end Elements.Book1
