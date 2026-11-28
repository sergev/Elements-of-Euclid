import Elements.Book11.Prop12

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Two different straight lines cannot be set up at the same point `a` at right angles to
the same plane `π`, on the same side: `ac` is on the straight line `AB`. -/
theorem proposition_13 : ∀ (a b c : Space.Point) (AB : Space.Line) (π : Space.Plane),
    RightToPlane b a π ∧ RightToPlane c a π ∧ b.sameSide c π ∧ a.onLine AB ∧
    b.onLine AB → c.onLine AB := by
  euclid_intros
  by_contra hc
  -- the plane through `ba`, `ac` cuts the plane in a straight line `dae` [Prop. 11.3]
  obtain ⟨σ, hbσ, haσ, hcσ⟩ := Space.plane_from_points b a c
  obtain ⟨L, hLσ, hLπ, hL⟩ := proposition_3 a σ π
    ⟨by euclid_finish, haσ, by euclid_finish⟩
  have haL := hL a haσ (by euclid_finish)
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_point b σ as b'
  euclid_apply Space.pull_point c σ as c'
  euclid_apply Space.pull_line L σ as L'
  euclid_apply Space.pull_line AB σ as AB'
  euclid_apply exists_distincts_points_on_line L' a' as e'
  euclid_apply Space.push_point e' σ as e
  -- the angles `cae`, `bae` are right [Def. 11.3]: equal, in one plane, impossible
  have h₁ : Space.angle b a e = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ a → Space.angle b a x = ∟› e
      (by euclid_finish) (by euclid_finish)
  have h₂ : Space.angle c a e = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ a → Space.angle c a x = ∟› e
      (by euclid_finish) (by euclid_finish)
  euclid_apply pull_same_side c b L c' b' L' σ π
  euclid_apply on_line_of_eq_angle c' AB' a' b' e' L'
  euclid_assert c.onLine AB
  contradiction

end Elements.Book11
