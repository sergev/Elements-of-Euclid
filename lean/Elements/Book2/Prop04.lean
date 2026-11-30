import SystemE
import Elements.Book1.Prop46
import Elements.Book2.Lemmas

namespace Elements.Book2

open Elements.Book1

/--
The figure of Prop. 2.4 on a given square `ADEB`: its diagonal `BD`, the parallel `CF` to `AD`
meeting `BD` at `G`, and `HK` through `G` parallel to `AB`.
-/
theorem proposition_4_square : ∀ (a b c d e : Point) (DE AB AD BE : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ |(a─d)| = |(a─b)| ∧ between a c b →
  ∃ (f g h k : Point), SquareAreas a b c d e f g h k :=
by
  euclid_intros
  euclid_apply (line_from_points b d) as BD
  euclid_apply (square_cut a b c d e DE AB AD BE BD) as (f, g, h, k, CF, HK)
  use f, g, h, k

/--
The figure of Props. 2.4 and 2.7: `proposition_4_square` on the square described on `AB`.
-/
theorem proposition_4_figure : ∀ (a b c : Point),
  between a c b →
  ∃ (d e f g h k : Point), SquareAreas a b c d e f g h k :=
by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  euclid_apply (proposition_46 a b AB) as (d, e, DE, AD, BE)
  euclid_apply (proposition_4_square a b c d e DE AB AD BE) as (f, g, h, k)
  use d, e, f, g, h, k

theorem proposition_4 : ∀ (a b c : Point),
  between a c b →
  |(a─b)| * |(a─b)| = |(a─c)| * |(a─c)| + |(c─b)| * |(c─b)| + 2 * (|(a─c)| * |(c─b)|) :=
by
  euclid_intros
  euclid_apply (proposition_4_figure a b c) as (d, e, f, g, h, k)
  -- the square on AB is HF, CK, and AG, GE, each the rectangle on AC, CB
  euclid_finish

end Elements.Book2
