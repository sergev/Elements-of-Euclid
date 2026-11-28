import Elements.Book11.Prop04

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If a straight line `ab` is set up at right angles to three straight lines `bc`, `bd`,
`be` cutting one another at `b`, at `b`, the three are in one plane: `bc` is in the plane
`π` through `bd` and `be`. -/
theorem proposition_5 : ∀ (a b c d e : Space.Point) (BD BE : Space.Line)
    (π : Space.Plane),
    BD.inPlane π ∧ BE.inPlane π ∧ b.onLine BD ∧ b.onLine BE ∧ d.onLine BD ∧
    e.onLine BE ∧ d ≠ b ∧ e ≠ b ∧ c ≠ b ∧ BD ≠ BE ∧ a ≠ b ∧ Space.angle a b c = ∟ ∧
    Space.angle a b d = ∟ ∧ Space.angle a b e = ∟ → c.onPlane π := by
  euclid_intros
  -- `ab` is at right angles to the reference plane [Prop. 11.4]
  have hR := proposition_4 d e b a BD BE π (by euclid_finish)
  -- if `bc` is above it, the plane through `ab`, `bc` cuts it in a straight line `bf`
  -- [Prop. 11.3]
  by_contra hc
  obtain ⟨σ, ha, hb, hc'⟩ := Space.plane_from_points a b c
  obtain ⟨L, hLσ, hLπ, hL⟩ := proposition_3 b σ π ⟨by euclid_finish, hb, by euclid_finish⟩
  have hbL := hL b hb (by euclid_finish)
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_point b σ as b'
  euclid_apply Space.pull_point c σ as c'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply line_from_points a' b' as AB'
  euclid_apply off_line_of_right a' b' c' AB'
  euclid_apply point_on_line_same_side AB' L' c' as f'
  euclid_apply Space.push_point f' σ as f
  -- `abf` is a right angle [Def. 11.3], equal to `abc`, in one plane: impossible
  have hf : Space.angle a b f = ∟ :=
    ‹∀ c : Space.Point, c.onPlane π → c ≠ b → Space.angle a b c = ∟› f
      (by euclid_finish) (by euclid_finish)
  euclid_apply on_line_of_eq_angle c' L' b' f' a' AB'
  euclid_assert c.onPlane π
  contradiction

end Elements.Book11
