import SystemE
import Elements.Book3.Lemmas
import Elements.Book3.Prop18

namespace Elements.Book3

/-- A perpendicular `CA` to a tangent at the point of contact goes through the center. -/
theorem proposition_19 : ∀ (a c d f : Point) (DE CA : Line) (α : Circle),
  DE.touchesCircleAt α c ∧ d.onLine DE ∧ d ≠ c ∧ c.onLine CA ∧ a.onLine CA ∧ a ≠ c ∧
  ∠ d:c:a = ∟ ∧ f.isCentre α → f.onLine CA :=
by
  euclid_intros
  -- if not, let F be the center, and join CF: the angle FCD is right [Prop. 3.18], and
  -- so is ACD, the lesser equal to the greater
  euclid_apply (proposition_18 c d f DE α)
  -- Missed by Euclid: F may be on either side of DE; two right angles at C are on one
  -- line.
  euclid_apply (perpendicular_unique c d f a DE CA)
  euclid_finish

end Elements.Book3
