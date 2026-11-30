import Elements.Book1.Prop31
import Elements.Book1.Prop37

namespace Elements.Book1

-- Two points of a line through C, on one side of a line CE, with equal triangles on CE, coincide.
theorem eq_of_equal_areas : ∀ (c d f e : Point) (L M : Line),
  distinctPointsOnLine c d L ∧ f.onLine L ∧ distinctPointsOnLine c e M ∧ L ≠ M ∧
  d.sameSide f M ∧ Triangle.area △ d:c:e = Triangle.area △ f:c:e →
  d = f :=
by
  euclid_intros
  by_contra
  rcases between_points c d f L (by euclid_finish) with h | h | h
  · euclid_apply (sum_areas_if c f d e L)
    have : Triangle.area △ d:f:e = 0 := by euclid_finish
    have he := degenerated_area_if d f e L ⟨⟨‹_›, ‹_›, ‹_›⟩, this⟩
    exact ‹L ≠ M› (two_points_determine_line c e L M ⟨⟨‹_›, he, ‹_›⟩, ‹_›, ‹_›⟩)
  · exact pasch_3 d c f M ⟨h, ‹_›⟩ ‹_›
  · euclid_apply (sum_areas_if c d f e L)
    have : Triangle.area △ f:d:e = 0 := by euclid_finish
    have he := degenerated_area_if f d e L ⟨⟨‹_›, ‹_›, (‹d ≠ f›).symm⟩, this⟩
    exact ‹L ≠ M› (two_points_determine_line c e L M ⟨⟨‹_›, he, ‹_›⟩, ‹_›, ‹_›⟩)

theorem proposition_39 : ∀ (a b c d : Point) (AB BC AC BD CD AD : Line),
  formTriangle a b c AB BC AC ∧ formTriangle d b c BD BC CD ∧ a.sameSide d BC ∧
  (△ a:b:c : ℝ) = (△ d:b:c) ∧ distinctPointsOnLine a d AD →
  ¬(AD.intersectsLine BC) :=
by
  euclid_intros
  by_contra
  euclid_apply (proposition_31 a b c BC) as AE
  euclid_apply (intersection_lines AE BD) as e
  have : (△ e:b:c : ℝ) = (△ d:b:c) := by
    by_cases (a = e)
    · -- Omitted by Euclid.
      euclid_finish
    · euclid_apply (line_from_points e c) as EC
      euclid_apply (proposition_37' a b c e AB BC AC BD EC AE)
      euclid_finish
  -- Omitted by Euclid: which is the greater.
  euclid_apply (eq_of_equal_areas b e d c BD BC)
  euclid_finish

end Elements.Book1
