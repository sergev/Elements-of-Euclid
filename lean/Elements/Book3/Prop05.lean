import SystemE

namespace Elements.Book3

/-- Two circles that cut one another do not have the same center. -/
theorem proposition_5 : ∀ (e : Point) (α β : Circle),
  α ≠ β ∧ α.intersectsCircle β ∧ e.isCentre α → ¬(e.isCentre β) :=
by
  euclid_intros
  -- if possible, let E be the center of both, and C a point where they cut. Euclid
  -- draws EFG at random, EF = EC = EG, the lesser equal to the greater: F ≠ G is read
  -- off the figure. With one center and the radius EC, the circles are the same.
  euclid_apply (intersection_circles α β) as c
  euclid_apply (equal_circles e c c α β)
  euclid_finish

end Elements.Book3
