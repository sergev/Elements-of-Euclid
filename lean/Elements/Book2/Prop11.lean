import SystemE
import Elements.Book1.Prop03
import Elements.Book1.Prop10
import Elements.Book1.Prop17
import Elements.Book1.Prop19
import Elements.Book1.Prop46
import Elements.Book1.Prop47
import Elements.Book2.Prop06

namespace Elements.Book2

open Elements.Book1

theorem proposition_11 : ∀ (a b : Point) (AB : Line),
  distinctPointsOnLine a b AB →
  ∃ h : Point, between a h b ∧ |(a─b)| * |(b─h)| = |(a─h)| * |(a─h)| :=
by
  euclid_intros
  euclid_apply (proposition_46 a b AB) as (c, d, CD, AC, BD)
  euclid_apply (Elements.Book1.proposition_10 a c AC) as e
  euclid_apply (line_from_points b e) as BE
  euclid_apply (extend_point_longer AC e a (e─b)) as x
  euclid_apply (Elements.Book1.proposition_3 e x e b AC BE) as f
  -- Missed by Euclid: F falls beyond A, since EB is greater than EA [Props. 1.17, 1.19].
  euclid_apply (proposition_17 e a b AC AB BE)
  euclid_apply (proposition_19 e a b AC AB BE)
  -- CF, FA with the square on AE are the square on EF [Prop. 2.6],
  -- which is the squares on BA, AE [Prop. 1.47]
  euclid_apply (Elements.Book2.proposition_6 c a e f)
  euclid_apply (proposition_47 a b e AB BE AC)
  have h₁ : |(c─f)| * |(f─a)| = |(a─b)| * |(a─b)| := by euclid_finish
  -- Missed by Euclid: FA is less than AB, so H, with AH equal to AF, falls between A and B.
  have : |(f─a)| < |(a─b)| := by
    have h₂ : |(c─f)| = |(a─b)| + |(f─a)| := by euclid_finish
    rw [h₂] at h₁
    nlinarith [segment_gte_zero (f─a), length_pos_of_ne a b ‹_›]
  euclid_apply (Elements.Book1.proposition_3 a b f a AB AC) as h
  -- AD is AK and HD
  euclid_apply (rectangle_cut a b h c d CD AB AC BD) as (k, GH)
  -- FK, the rectangle on CF, FA, is AK and the square FH
  euclid_apply (rectangle_extend c a f k h GH AC CD AB) as (g, FG)
  -- FK = AD; take away AK: FH = HD, the rectangle on AB, BH
  use h
  euclid_finish

end Elements.Book2
