import Elements.Book11.Prop02

set_option systemE.smt false

namespace Elements.Book11

/--
If two planes cut one another, their common section is a straight line: some line `L` is
in both, and every common point is on it. As for 11.1, Euclid's argument is not
followed: a second common point (Hilbert's I.7) gives the line, in both planes
[Prop. 11.1], and a common point off it would make the planes one (I.5).
-/
theorem proposition_3 : ∀ (a : Space.Point) (π σ : Space.Plane),
    π ≠ σ ∧ a.onPlane π ∧ a.onPlane σ →
    ∃ L : Space.Line, L.inPlane π ∧ L.inPlane σ ∧
      ∀ p : Space.Point, p.onPlane π → p.onPlane σ → p.onLine L := by
  euclid_intros
  euclid_apply Space.planes_meet a π σ as b
  euclid_apply Space.line_from_points a b as L
  refine ⟨L, by euclid_finish, by euclid_finish, fun p hp hq => ?_⟩
  by_contra hpL
  euclid_finish

end Elements.Book11
