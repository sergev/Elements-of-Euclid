import SystemE
import Elements.Book1.Prop20
import Elements.Book3.Prop07

namespace Elements.Book3

/-
Prop. 3.8. `D` is a point outside a circle with center `M`, and the line `DA` through the
center meets the circle at `G` and `A`, `G` nearer. Of the straight lines from `D` to the
circle, `DA` is the greatest and `DG` the least (`proposition_8`); one nearer to `DA`, by
the angle at `M`, is greater, on the concave and on the convex circumference
(`proposition_8_nearer`); and only two equal lines fall from `D`, one on each side of `DG`
(`proposition_8_equal`, `proposition_8_only`).

Euclid proves the convex case of "nearer" by Prop. 1.21, with the point inside the
triangle read off the figure; Prop. 1.24, which he uses for the concave case, gives both,
as in Prop. 3.7.
-/

/-- `DA` is the greatest, and `DG` the least, of the lines from `D` to the circle. -/
theorem proposition_8 : ∀ (a d e g m : Point) (AD : Line) (α : Circle),
  a.onLine AD ∧ g.onLine AD ∧ a.onCircle α ∧ g.onCircle α ∧ e.onCircle α ∧ m.isCentre α ∧
  between d g m ∧ between g m a ∧ e ≠ a ∧ e ≠ g →
  |(d─e)| < |(d─a)| ∧ |(d─g)| < |(d─e)| :=
by
  euclid_intros
  euclid_apply (line_from_points m e) as ME
  euclid_apply (line_from_points d e) as DE
  euclid_apply (point_on_circle_onlyif m a e α)
  euclid_apply (point_on_circle_onlyif m g e α)
  -- AD = EM + MD, greater than ED [Prop. 1.20]
  euclid_apply (Elements.Book1.proposition_20 m e d ME DE AD)
  euclid_apply (between_if g m a)
  euclid_apply (between_if d m a)
  -- MK and KD are greater than MD, and MG = MK: KD is greater than GD [Prop. 1.20]
  euclid_apply (Elements.Book1.proposition_20 e m d ME AD DE)
  euclid_apply (between_if d g m)
  euclid_finish

/-- Of two lines `DE`, `DF`, the one nearer to `DA` (by the angle at `M`) is greater. -/
theorem proposition_8_nearer : ∀ (a d e f g m : Point) (AD : Line) (α : Circle),
  a.onLine AD ∧ g.onLine AD ∧ a.onCircle α ∧ g.onCircle α ∧ e.onCircle α ∧ f.onCircle α ∧
  m.isCentre α ∧ between d g m ∧ between g m a ∧ ¬(e.onLine AD) ∧ ¬(f.onLine AD) ∧
  ∠ f:m:d < ∠ e:m:d → |(d─f)| < |(d─e)| :=
by
  euclid_intros
  euclid_apply (proposition_7_nearer e f m d AD α)
  euclid_finish

/-- A line `DB` equal to `DK` falls on the other side of `DG`. -/
theorem proposition_8_equal : ∀ (a d g k m : Point) (AD : Line) (α : Circle),
  a.onLine AD ∧ g.onLine AD ∧ a.onCircle α ∧ g.onCircle α ∧ k.onCircle α ∧ m.isCentre α ∧
  between d g m ∧ between g m a ∧ ¬(k.onLine AD) →
  ∃ b : Point, b.onCircle α ∧ b.opposingSides k AD ∧ |(d─b)| = |(d─k)| :=
by
  euclid_intros
  euclid_apply (proposition_7_equal m d k AD α) as b
  use b

/-- No other line from `D` is equal to `DK`. -/
theorem proposition_8_only : ∀ (a b d g k m n : Point) (AD : Line) (α : Circle),
  a.onLine AD ∧ g.onLine AD ∧ a.onCircle α ∧ g.onCircle α ∧ k.onCircle α ∧ b.onCircle α ∧
  n.onCircle α ∧ m.isCentre α ∧ between d g m ∧ between g m a ∧ k.opposingSides b AD ∧
  |(d─b)| = |(d─k)| ∧ |(d─n)| = |(d─k)| → n = k ∨ n = b :=
by
  euclid_intros
  -- Missed by Euclid: DN is neither DA nor DG, so N is off AD, on the side of K or of B.
  euclid_apply (proposition_8 a d k g m AD α)
  have : n ≠ a := by rintro rfl; linarith
  have : n ≠ g := by rintro rfl; linarith
  by_cases (k.sameSide n AD)
  · euclid_apply (proposition_7_side m d k n AD α)
    euclid_finish
  · euclid_apply (proposition_7_side m d b n AD α)
    euclid_finish

end Elements.Book3
