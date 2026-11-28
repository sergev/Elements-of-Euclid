import Elements.Book11.Prop17

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- In a plane, two straight lines `ba`, `bg` at right angles to the same straight line
`L` at the same point `b` are one straight line. -/
theorem on_line_of_right : ∀ (a b g z : Space.Point) (AB L : Space.Line)
    (σ : Space.Plane),
    AB.inPlane σ ∧ L.inPlane σ ∧ g.onPlane σ ∧ a.onLine AB ∧ b.onLine AB ∧ b.onLine L ∧
    z.onLine L ∧ z ≠ b ∧ a ≠ b ∧ g ≠ b ∧ Space.angle a b z = ∟ ∧
    Space.angle g b z = ∟ → g.onLine AB := by
  euclid_intros
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_point b σ as b'
  euclid_apply Space.pull_point g σ as g'
  euclid_apply Space.pull_point z σ as z'
  euclid_apply Space.pull_line AB σ as AB'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply off_line_of_right z' b' a' L'
  euclid_apply off_line_of_right z' b' g' L'
  by_cases hs : g'.sameSide a' L'
  · euclid_apply on_line_of_eq_angle g' AB' b' a' z' L'
    euclid_finish
  · euclid_apply extend_point AB' a' b' as x'
    euclid_apply Elements.Book1.proposition_13 z' b' a' x' L' AB'
    euclid_apply on_line_of_eq_angle g' AB' b' x' z' L'
    euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If a straight line `ab` is at right angles to a plane `π`, every plane `σ` through it
is at right angles to `π` (Def. 11.4). -/
theorem proposition_18 : ∀ (a b : Space.Point) (π σ : Space.Plane),
    RightToPlane a b π ∧ a.onPlane σ ∧ b.onPlane σ → PlaneRightToPlane σ π := by
  rintro a b π σ ⟨hR, haσ, hbσ⟩
  have hσπ : σ ≠ π := fun h => hR.2.1 (h ▸ haσ)
  refine ⟨hσπ, fun g f z hg hf hfπ hz hzπ hfz hgπ hgfz => ?_⟩
  -- `CE` the common section of the planes [Prop. 11.3], `f` on it, `fg` at right angles
  -- to it in the plane `σ`
  obtain ⟨L, hLσ, hLπ, hL⟩ := proposition_3 b σ π ⟨hσπ, hbσ, hR.1⟩
  have hfL := hL f hf hfπ
  have hzL := hL z hz hzπ
  have hbL := hL b hbσ hR.1
  have hab : a ≠ b := fun h => hR.2.1 (h ▸ hR.1)
  have hgf : g ≠ f := fun h => hgπ (h ▸ hfπ)
  obtain ⟨AB, haAB, hbAB⟩ := Space.line_from_points a b hab
  obtain ⟨FG, hgFG, hfFG⟩ := Space.line_from_points g f hgf
  by_cases hfb : f = b
  · -- `fg` is `ab` itself
    subst hfb
    have h₁ := hR.2.2 z hzπ hfz.symm
    have := on_line_of_right a f g z AB L σ (by euclid_finish)
    exact RightToPlane.of_on_line a f g AB π (by euclid_finish)
  -- the angles `abf`, `gfb` are right [Def. 11.3]: `ab` is parallel to `fg` [Prop. 1.28],
  -- so at right angles to the plane [Prop. 11.8]
  have h₁ := hR.2.2 f hfπ hfb
  have h₂ := right_on_line g f z b L (by euclid_finish)
  have hp := parallel_of_right a b g f AB FG L σ (by euclid_finish)
  exact proposition_8 a b g f AB FG π (by euclid_finish)

end Elements.Book11
