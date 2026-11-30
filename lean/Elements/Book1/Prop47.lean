import Elements.Book1.Prop04
import Elements.Book1.Prop13
import Elements.Book1.Prop14
import Elements.Book1.Prop16
import Elements.Book1.Prop17
import Elements.Book1.Prop30
import Elements.Book1.Prop31
import Elements.Book1.Prop41
import Elements.Book1.Prop46

namespace Elements.Book1

-- The square on BA is double the triangle ABD, BD being at right angles to BC and equal to it.
theorem square_eq_double_triangle : ∀ (a b c d : Point) (AB BC AC BD : Line),
  formTriangle a b c AB BC AC ∧ (∠ b:a:c : ℝ) = ∟ ∧ distinctPointsOnLine b d BD ∧
  d.opposingSides a BC ∧ (∠ c:b:d : ℝ) = ∟ ∧ |(b─d)| = |(b─c)| →
  a.sameSide c BD ∧ Triangle.area △ a:b:d + Triangle.area △ a:b:d = |(b─a)| * |(b─a)| :=
by
  euclid_intros
  euclid_apply (proposition_46' b a c AB) as (f, g, FG, BF, AG)
  -- Missed by Euclid: D and C are on the same side of AB.
  have : (∠ a:b:c : ℝ) < ∟ := by
    euclid_apply (proposition_17 c a b AC AB BC)
    euclid_finish
  have : ¬(d.onLine AB) := by
    by_contra
    euclid_apply (proposition_13 c b a d BC AB)
    euclid_finish
  have : (d.sameSide c AB) := by
    by_contra
    euclid_apply (extend_point AB a b) as b'
    euclid_apply (proposition_16 c a b b' AC AB BC)
    euclid_finish
  euclid_apply (line_from_points a d) as AD
  euclid_apply (line_from_points f c) as FC
  euclid_apply (proposition_14 b a c g AB AC AG)
  euclid_apply (proposition_4 b d a b c f BD AD AB BC FC BF)
  euclid_apply (proposition_41 g f b a c AG BF FG AB FC BC)
  euclid_apply (rectangle_area b a f g AB FG BF AG)
  have hbf : |(b─f)| = |(b─a)| := by euclid_finish
  have : |(b─a)| * |(b─f)| = |(b─a)| * |(b─a)| := by rw [hbf]
  euclid_finish

theorem proposition_47 : ∀ (a b c : Point) (AB BC AC : Line),
  formTriangle a b c AB BC AC ∧ (∠ b:a:c : ℝ) = ∟ →
  |(b─c)| * |(b─c)| = |(b─a)| * |(b─a)| + |(a─c)| * |(a─c)| :=
by
  euclid_intros
  euclid_apply (proposition_46' b c a BC) as (d, e, DE, BD, CE)
  euclid_apply (square_eq_double_triangle a b c d AB BC AC BD)
  euclid_apply (square_eq_double_triangle a c b e AC BC AB CE)
  euclid_apply (proposition_31 a b d BD) as AL
  euclid_apply (proposition_30 AL CE BD)
  euclid_apply (intersection_lines AL DE) as l
  euclid_apply (intersection_lines AL BC) as l'
  euclid_apply (line_from_points a d) as AD
  euclid_apply (line_from_points a e) as AE
  euclid_apply (proposition_41 l' b d l a AL BD BC DE AB AD)
  euclid_apply (proposition_41 l' c e l a AL CE BC DE AC AE)
  euclid_apply (rectangle_area b c d e BC DE BD CE)
  -- Missed by Euclid: L lies between D and E, since AL is parallel to BD and CE.
  euclid_assert l.sameSide e BD
  euclid_assert l.sameSide d CE
  have : between d l e := by
    rcases between_points d l e DE (by euclid_finish) with h | h | h
    · exact h
    · exact absurd ‹l.sameSide e BD› (pasch_3 l d e BD ⟨h, ‹_›⟩)
    · exact absurd ‹l.sameSide d CE› (pasch_3 l e d CE ⟨(between_symm d e l h).1, ‹_›⟩)
  euclid_apply (sum_parallelograms_area b c d e l' l BC DE BD CE)
  euclid_apply (parallelogram_area b l' d l BC DE BD AL)
  have hbd : |(b─d)| = |(b─c)| := by euclid_finish
  have : |(b─c)| * |(b─d)| = |(b─c)| * |(b─c)| := by rw [hbd]
  euclid_finish

end Elements.Book1
