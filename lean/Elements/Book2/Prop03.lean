import SystemE
import Elements.Book2.Lemmas

namespace Elements.Book2

theorem proposition_3 : ∀ (a b c : Point),
  between a c b →
  |(a─b)| * |(b─c)| = |(a─c)| * |(c─b)| + |(b─c)| * |(b─c)| :=
by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  -- AE, with AF equal to CB
  euclid_apply (rectangle_on' a b c b AB) as (f, e, FE, AF, BE)
  -- AD, and the square CE
  euclid_apply (rectangle_cut a b c f e FE AB AF BE) as (d, CD)
  euclid_finish

end Elements.Book2
