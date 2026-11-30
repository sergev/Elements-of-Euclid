import SystemE
import Elements.Book1.Prop03
import Elements.Book1.Prop46
import Elements.Book2.Prop04

namespace Elements.Book2

open Elements.Book1

theorem proposition_8 : ∀ (a b c : Point),
  between a c b →
  4 * (|(a─b)| * |(b─c)|) + |(a─c)| * |(a─c)| = (|(a─b)| + |(b─c)|) * (|(a─b)| + |(b─c)|) :=
by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  euclid_apply (extend_point_longer AB a b (c─b)) as x
  euclid_apply (Elements.Book1.proposition_3 b x c b AB AB) as d
  euclid_apply (proposition_46 a d AB) as (e, f, EF, AE, DF)
  euclid_apply (line_from_points d e) as DE
  -- AK, KF are equal, with the squares ML on AB and KD on BD
  euclid_apply (square_cut a d b e f EF AB AE DF DE) as (l, k, m, n, BL, MN)
  -- AK is AG and CK
  euclid_apply (rectangle_cut a b c m k MN AB AE BL) as (g, CH)
  -- MQ, QL are equal, with the squares OH on AC and GR on CB
  euclid_apply (proposition_4_square m k g e l EF MN AE BL) as (h, q, o, r)
  -- the squares CK, KD, GR are equal, and the rectangles AG, MQ: so the gnomon is four AK,
  -- and with OH it is the whole, the square on AB, BC as one
  have : |(a─d)| = |(a─b)| + |(b─c)| := by euclid_finish
  rw [← this]
  euclid_finish

end Elements.Book2
