import Elements.Book1.Prop03
import Elements.Book1.Prop04
import Elements.Book1.Prop05
import Elements.Book1.Prop13
import Elements.Book1.Prop17
import Elements.Book1.Prop19
import Elements.Book1.Prop23

namespace Elements.Book1

theorem proposition_24 : ∀ (a b c d e f : Point) (AB BC AC DE EF DF : Line),
  formTriangle a b c AB BC AC ∧ formTriangle d e f DE EF DF ∧
  (|(a─b)| = |(d─e)|) ∧ (|(a─c)| = |(d─f)|) ∧ (∠ b:a:c > ∠ e:d:f) →
  |(b─c)| > |(e─f)| :=
by
  euclid_intros
  euclid_apply (proposition_23_side d e a b c f DE AB AC) as g'
  euclid_apply (line_from_points d g') as DG
  euclid_apply (extend_point_longer DG d g' (a─c)) as g''
  euclid_apply (proposition_3 d g'' a c DG AC) as g
  -- Omitted by Euclid: G is off DF, or angles EDG and EDF would be equal.
  have : ¬(g.onLine DF) := by
    intro h
    euclid_finish
  euclid_apply (line_from_points e g) as EG
  euclid_apply (line_from_points f g) as FG
  euclid_apply (proposition_4 a b c d e g AB BC AC DE EG DG)
  euclid_apply (proposition_5' d g f DG FG DF)
  have hgf : ¬ g.sameSide e DF := by
    by_contra h
    euclid_finish
  by_cases (d.sameSide g EF)
  · euclid_assert (∠ d:f:g > ∠ e:g:f)
    euclid_apply (proposition_19 e f g EF FG EG)
    euclid_finish
  · -- Omitted by Euclid.
    by_cases g.onLine EF
    · euclid_finish
    · euclid_apply (extend_point FG g f) as h
      euclid_apply (proposition_13 d f g h DF FG)
      euclid_apply (proposition_13 e f g h EF FG)
      euclid_apply (proposition_17 d g e DG EG DE)
      euclid_apply (proposition_17 d f e DF EF DE)
      euclid_assert (∠ e:f:g + ∠ g:f:d + ∠ d:f:e = ∟ + ∟ + ∟ + ∟)
      euclid_apply (proposition_19 e f g EF FG EG)
      euclid_finish

end Elements.Book1
