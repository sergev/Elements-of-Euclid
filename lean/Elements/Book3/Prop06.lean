import SystemE

namespace Elements.Book3

/-- Two circles that touch one another do not have the same center. -/
theorem proposition_6 : ∀ (c f : Point) (α β : Circle),
  α.touchesCircleAt β c ∧ f.isCentre α → ¬(f.isCentre β) :=
by
  euclid_intros
  -- if possible, let F be the center of both. Euclid draws FEB at random,
  -- FE = FC = FB, the lesser equal to the greater: E ≠ B is read off the figure. With
  -- one center and the radius FC, the circles are the same.
  euclid_apply (equal_circles f c c α β)
  euclid_finish

end Elements.Book3
