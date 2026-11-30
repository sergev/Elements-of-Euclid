import SystemE
import Elements.Book1.Prop46
import Elements.Book2.Lemmas

namespace Elements.Book2

open Elements.Book1

theorem proposition_2 : ∀ (a b c : Point),
  between a c b →
  |(a─b)| * |(b─c)| + |(b─a)| * |(a─c)| = |(a─b)| * |(a─b)| :=
by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  euclid_apply (proposition_46 a b AB) as (d, e, DE, AD, BE)
  -- AF, CE
  euclid_apply (rectangle_cut a b c d e DE AB AD BE) as (f, CF)
  euclid_finish

end Elements.Book2
