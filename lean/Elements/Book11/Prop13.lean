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
  rintro a b c AB π ⟨⟨haπ, hbπ, hR⟩, ⟨-, hcπ, hR'⟩, -, ha, hb⟩
  -- the plane through `ba`, `ac` cuts the plane in a straight line `dae` [Prop. 11.3]
  obtain ⟨σ, hbσ, haσ, hcσ⟩ := Space.plane_from_points b a c
  obtain ⟨L, hLσ, hLπ, hL⟩ := proposition_3 a σ π
    ⟨by euclid_finish, haσ, by euclid_finish⟩
  have haL := hL a haσ haπ
  obtain ⟨e, heL, hea⟩ := exists_point_ne L a
  -- the angles `cae`, `bae` are right [Def. 11.3]: equal, in one plane, impossible
  have h₁ := hR e (by euclid_finish) hea
  have h₂ := hR' e (by euclid_finish) hea
  exact on_line_of_right b a c e AB L σ (by euclid_finish)

end Elements.Book11
