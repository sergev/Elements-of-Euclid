import Elements.Book1.Prop31
import Elements.Book1.Prop38
import Elements.Book1.Prop39

namespace Elements.Book1

theorem proposition_40 : ∀ (a b c d e : Point) (AB BC AC CD DE AD : Line),
  formTriangle a b c AB BC AC ∧ formTriangle d c e CD BC DE ∧ a.sameSide d BC ∧ b ≠ e ∧ |(b─c)| = |(c─e)| ∧
  distinctPointsOnLine a d AD ∧ (Triangle.area △ a:b:c = Triangle.area △ d:c:e) →
  ¬(AD.intersectsLine BC) :=
by
  euclid_intros
  by_contra
  euclid_apply (proposition_31 a b c BC) as AF
  euclid_apply (intersection_lines AF CD) as f
  euclid_apply (line_from_points f e) as FE
  euclid_apply (proposition_38 a b c f c e AF BC AB AC CD FE)
  euclid_apply (eq_of_equal_areas c d f e CD BC)
  euclid_finish

end Elements.Book1
