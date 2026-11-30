import SystemE
import Elements.Book2.Prop04

namespace Elements.Book2

theorem proposition_7 : ∀ (a b c : Point),
  between a c b →
  |(a─b)| * |(a─b)| + |(b─c)| * |(b─c)| = 2 * (|(a─b)| * |(b─c)|) + |(c─a)| * |(c─a)| :=
by
  euclid_intros
  -- the figure of Prop. 2.4
  euclid_apply (proposition_4_figure a b c) as (d, e, f, g, h, k)
  -- AG = GE; add CK: AK = CE, so the gnomon and CK are twice AK; add HF, the square on AC
  euclid_finish

end Elements.Book2
