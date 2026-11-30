import SystemE
import Elements.Book1.Prop46
import Elements.Book2.Lemmas

namespace Elements.Book2

open Elements.Book1

theorem proposition_6 : ∀ (a b c d : Point),
  between a c b ∧ between c b d ∧ |(a─c)| = |(c─b)| →
  |(a─d)| * |(d─b)| + |(c─b)| * |(c─b)| = |(c─d)| * |(c─d)| :=
by
  euclid_intros
  euclid_apply (line_from_points a d) as AB
  euclid_apply (proposition_46 c d AB) as (e, f, EF, CE, DF)
  euclid_apply (line_from_points d e) as DE
  -- the squares LG on CB and BM on BD; the complements CH, HF are equal
  euclid_apply (square_cut c d b e f EF AB CE DF DE) as (g, h, l, m, BG, KM)
  -- AM, the rectangle on AD, DB, since DM = DB; it is CM and AL
  euclid_apply (rectangle_extend d c a m l KM AB DF CE) as (k, AK)
  -- AL = CH, on the equal AC, CB: so AM is the gnomon; with LG, the square on CD
  euclid_finish

end Elements.Book2
