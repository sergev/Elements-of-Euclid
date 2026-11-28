import Elements.Book11.Lemmas

set_option systemE.smt false

namespace Elements.Book11

/--
A straight line is not partly in a plane and partly above it: a line with two points
`a`, `b` on a plane has all its points on it. Fitzpatrick's note: Euclid's proof is not
rigorous (it presupposes the proposition), and 11.1–11.3 are properly axioms. This is
Hilbert's axiom I.6, `Space.line_in_plane`; Euclid's argument is not followed.
-/
theorem proposition_1 : ∀ (a b c : Space.Point) (L : Space.Line) (π : Space.Plane),
    a.onLine L ∧ b.onLine L ∧ a ≠ b ∧ a.onPlane π ∧ b.onPlane π ∧ c.onLine L →
    c.onPlane π := by
  euclid_intros
  euclid_finish

end Elements.Book11
