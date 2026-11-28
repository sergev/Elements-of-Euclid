import Elements.Book11.Prop13

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Planes `π`, `σ` to which the same straight line `ab` is at right angles are parallel.
Euclid takes the common section [Prop. 11.3] and a point on it; a common point is
enough. -/
theorem proposition_14 : ∀ (a b : Space.Point) (π σ : Space.Plane),
    RightToPlane b a π ∧ RightToPlane a b σ → ParallelPlanes π σ := by
  euclid_intros
  -- the angles `abk`, `bak` are right [Def. 11.3]: two angles of a triangle making two
  -- right angles, impossible [Prop. 1.17]
  have h₁ : Space.angle b a p = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ a → Space.angle b a x = ∟› p ‹_›
      (by euclid_finish)
  have h₂ : Space.angle a b p = ∟ :=
    ‹∀ x : Space.Point, x.onPlane σ → x ≠ b → Space.angle a b x = ∟› p ‹_›
      (by euclid_finish)
  obtain ⟨ρ, haρ, hbρ, hkρ⟩ := Space.plane_from_points a b p
  euclid_apply Space.pull_point a ρ as a'
  euclid_apply Space.pull_point b ρ as b'
  euclid_apply Space.pull_point p ρ as k'
  euclid_apply line_from_points a' b' as AB'
  euclid_apply line_from_points b' k' as BK'
  euclid_apply line_from_points k' a' as KA'
  euclid_apply off_line_of_right b' a' k' AB'
  euclid_apply Elements.Book1.proposition_17 k' a' b' KA' AB' BK'
  euclid_finish

end Elements.Book11
