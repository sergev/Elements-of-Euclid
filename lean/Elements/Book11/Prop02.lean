import Elements.Book11.Prop01

set_option systemE.smt false

namespace Elements.Book11

/--
Two straight lines `L`, `M` cutting one another at `e` are in one plane, and so is every
triangle `eab` with `a` on one and `b` on the other. As for 11.1, Euclid's argument (by
11.1, on parts of the triangle) is not followed: the plane through `e`, `a`, `b`
(Hilbert's I.4) contains both lines [Prop. 11.1].
-/
theorem proposition_2 : ∀ (a b e : Space.Point) (L M : Space.Line),
    e.onLine L ∧ e.onLine M ∧ a.onLine L ∧ b.onLine M ∧ a ≠ e ∧ b ≠ e →
    ∃ π : Space.Plane, L.inPlane π ∧ M.inPlane π ∧
      e.onPlane π ∧ a.onPlane π ∧ b.onPlane π := by
  euclid_intros
  obtain ⟨π, he, ha, hb⟩ := Space.plane_from_points e a b
  exact ⟨π, by euclid_finish, by euclid_finish, he, ha, hb⟩

end Elements.Book11
