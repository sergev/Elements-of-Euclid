import SystemE
import Elements.Book1.Prop17
import Elements.Book3.Prop21
import Elements.Book3.Prop22

namespace Elements.Book3

/-
Prop. 3.31. Euclid's further claims, that the angle of the greater segment (between its
circumference and the chord) is greater than a right angle, and that of the lesser less,
are about angles contained by a curve, which System E does not have; they are left out,
as in Prop. 3.16.
-/

/--
The angle `BAC` in a semicircle, on the diameter `BC`, is right. Euclid's argument, from
`EA = EB = EC` [Prop. 1.5] and the exterior angles at `E` [Prop. 1.32], is that of
Prop. 3.20 with the center on the base, where 3.21 already needs it.
-/
theorem proposition_31 : ∀ (a b c e : Point) (BC : Line) (α : Circle),
  a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ e.isCentre α ∧
  distinctPointsOnLine b c BC ∧ e.onLine BC ∧ ¬(a.onLine BC) → ∠ b:a:c = ∟ :=
by
  euclid_intros
  euclid_apply (proposition_20'' a b c e BC α)
  euclid_finish

/-- The angle `ABC` in a segment greater than a semicircle (the center `E` within it) is
less than a right angle. -/
theorem proposition_31' : ∀ (a b c e : Point) (AC : Line) (α : Circle),
  a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ e.isCentre α ∧
  distinctPointsOnLine a c AC ∧ e.sameSide b AC → ∠ a:b:c < ∟ :=
by
  euclid_intros
  -- in Euclid's figure BC is a diameter; let B' be the end of the diameter through C,
  -- in the same segment as B [Prop. 3.21]
  euclid_apply (line_from_points c e) as CE
  euclid_apply (intersection_circle_line_extending_points α CE e c) as b'
  euclid_apply (proposition_21 b a c b' e AC α)
  -- the angle B'AC in the semicircle is right, so AB'C is less than a right angle
  -- [Prop. 1.17]
  euclid_apply (proposition_31 a b' c e CE α)
  euclid_apply (line_from_points a b') as AB
  euclid_apply (Elements.Book1.proposition_17 c a b' AC AB CE)
  euclid_finish

/-- The angle `ADC` in a segment less than a semicircle is greater than a right angle. -/
theorem proposition_31'' : ∀ (a c d e : Point) (AC : Line) (α : Circle),
  a.onCircle α ∧ c.onCircle α ∧ d.onCircle α ∧ e.isCentre α ∧
  distinctPointsOnLine a c AC ∧ e.opposingSides d AC → ∠ a:d:c > ∟ :=
by
  euclid_intros
  euclid_apply (line_from_points c e) as CE
  euclid_apply (intersection_circle_line_extending_points α CE e c) as b
  euclid_apply (proposition_31' a b c e AC α)
  -- ABCD is a quadrilateral in a circle: ABC and ADC make two right angles [Prop. 3.22].
  -- Missed by Euclid: its diagonals cut one another, at P inside the circle.
  euclid_apply (line_from_points b d) as BD
  euclid_apply (intersection_lines_opposing b d AC BD)
  euclid_apply (intersection_lines AC BD) as p
  euclid_apply (circle_points_between b d p α)
  euclid_apply (circle_line_intersections p a c AC α)
  euclid_apply (proposition_22_pair a b c d e AC BD α)
  euclid_finish

end Elements.Book3
