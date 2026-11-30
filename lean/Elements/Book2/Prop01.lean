import SystemE
import Elements.Book2.Lemmas

namespace Elements.Book2

theorem proposition_1 : ∀ (a₁ a₂ b c d e : Point),
  a₁ ≠ a₂ ∧ between b d c ∧ between d e c →
  |(a₁─a₂)| * |(b─c)| = |(a₁─a₂)| * |(b─d)| + |(a₁─a₂)| * |(d─e)| + |(a₁─a₂)| * |(e─c)| :=
by
  euclid_intros
  euclid_apply (line_from_points b c) as BC
  -- BH, with BG equal to A
  euclid_apply (rectangle_on' b c a₁ a₂ BC) as (g, h, GH, BG, CH)
  -- BK, DL, EH
  euclid_apply (rectangle_cut b c d g h GH BC BG CH) as (k, DK)
  euclid_apply (rectangle_cut d c e k h GH BC DK CH) as (l, EL)
  euclid_finish

end Elements.Book2
