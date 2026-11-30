import SystemE
import Elements.Book1.Prop46
import Elements.Book2.Lemmas

namespace Elements.Book2

open Elements.Book1

theorem proposition_5 : ∀ (a b c d : Point),
  between a c b ∧ between c d b ∧ |(a─c)| = |(c─b)| →
  |(a─d)| * |(d─b)| + |(c─d)| * |(c─d)| = |(c─b)| * |(c─b)| :=
by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  euclid_apply (proposition_46 c b AB) as (e, f, EF, CE, BF)
  euclid_apply (line_from_points b e) as BE
  -- the squares LG on CD and DM on DB; the complements CH, HF are equal
  euclid_apply (square_cut c b d e f EF AB CE BF BE) as (g, h, l, m, DG, KM)
  -- AH, the rectangle on AD, DB, since DH = DB
  euclid_apply (rectangle_extend b d a m h KM AB BF DG) as (k, AK)
  -- it is AL and CH; and AL = CM, on the equal AC, CB: so it is the gnomon
  euclid_apply (rectangle_cut' d a c h k l KM AB DG AK CE)
  -- the gnomon and LG are the square on CB
  euclid_finish

end Elements.Book2
