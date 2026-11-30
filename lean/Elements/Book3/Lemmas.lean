import SystemE
import Elements.Book1.Prop23

/-
Facts Book 3 takes for granted. Of squares, with Prop. 1.47: equal squares are on equal
lines (as in Prop. 1.48), and the greater square on the greater line. Of right angles:
a side of one is off the other's line, and two perpendiculars at a point are one line.
-/

namespace Elements.Book3

theorem length_eq_of_square_eq : ∀ (a b c d : Point),
  |(a─b)| * |(a─b)| = |(c─d)| * |(c─d)| → |(a─b)| = |(c─d)| :=
  fun _ _ _ _ h => (mul_self_inj (segment_gte_zero _) (segment_gte_zero _)).1 h

theorem square_lt_of_lt : ∀ (a b c d : Point),
  |(a─b)| < |(c─d)| → |(a─b)| * |(a─b)| < |(c─d)| * |(c─d)| :=
  fun _ _ _ _ h => mul_self_lt_mul_self (segment_gte_zero _) h

theorem lt_of_square_lt : ∀ (a b c d : Point),
  |(a─b)| * |(a─b)| < |(c─d)| * |(c─d)| → |(a─b)| < |(c─d)| :=
  fun _ _ _ _ h => lt_of_mul_self_lt_mul_self₀ (segment_gte_zero _) h

/-- A side `AY` of a right angle `CAY` is off the line `L` of the other side. -/
theorem off_line_of_right : ∀ (a c y : Point) (L : Line),
  a.onLine L ∧ c.onLine L ∧ c ≠ a ∧ y ≠ a ∧ ∠ c:a:y = ∟ → ¬(y.onLine L) :=
by
  euclid_intros
  have : (0 : ℝ) < ∠ c:a:y := by linarith [Elements.Book1.right_angle_pos]
  euclid_apply (line_from_points a y) as M
  euclid_apply (Elements.Book1.not_on_line_of_angle c a y L M)
  euclid_finish

/--
Two straight lines at right angles to `L` at `A` are one: with `CAY` and `CAX` right,
`X` is on the line `M` of `AY`.
-/
theorem perpendicular_unique : ∀ (a c x y : Point) (L M : Line),
  a.onLine L ∧ c.onLine L ∧ c ≠ a ∧ a.onLine M ∧ y.onLine M ∧ y ≠ a ∧ x ≠ a ∧
  ∠ c:a:y = ∟ ∧ ∠ c:a:x = ∟ → x.onLine M :=
by
  euclid_intros
  euclid_apply (off_line_of_right a c y L)
  euclid_apply (off_line_of_right a c x L)
  by_cases (x.sameSide y L)
  · euclid_apply (on_line_of_eq_angle x M a y c L)
    euclid_finish
  · -- X is on the other side of L, with the continuation of YA
    euclid_apply (extend_point M y a) as y'
    euclid_apply (right_angle_on_lines c a y c y' L M)
    euclid_apply (on_line_of_eq_angle x M a y' c L)
    euclid_finish

end Elements.Book3
