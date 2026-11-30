import Elements.Book11.Prop05

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- With `ab` at right angles to a plane `π`, and `d` in it: a straight line `de` of `π` at
right angles to `db` and to `da`. For `de` drawn at right angles to `bd`, equal to `ab`,
`ad` is equal to `be` [Prop. 1.4], and the angle `abe` to `eda` [Prop. 1.8]. -/
theorem cross_perp : ∀ (a b d : Space.Point) (BD : Space.Line) (π : Space.Plane),
    RightToPlane a b π ∧ d.onPlane π ∧ d ≠ b ∧ b.onLine BD ∧ d.onLine BD →
    ∃ e : Space.Point, e.onPlane π ∧ ¬ e.onLine BD ∧ Space.angle e d b = ∟ ∧
      Space.angle e d a = ∟ := by
  rintro a b d BD π ⟨⟨hb, ha, hR⟩, hd, hdb, hbBD, hdBD⟩
  have h₁ := hR d hd hdb
  obtain ⟨e₀, he₀, he₀BD, h₀⟩ := proposition_1_11 d BD π (by euclid_finish)
  have := h₀ b (by euclid_finish) (by euclid_finish)
  euclid_apply Space.line_from_points d e₀ as DE
  obtain ⟨e, heDE, hed, -, hde⟩ := lay_space d e₀ a b DE (by euclid_finish)
  euclid_apply right_on_line b d e₀ e DE
  have h₂ := hR e (by euclid_finish) (by euclid_finish)
  euclid_apply Space.line_from_points a b as AB
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points a e as AE
  euclid_apply Space.line_from_points b e as BE
  euclid_apply proposition_1_4 b a d d e b AB AD BD DE BE BD
  euclid_apply proposition_1_8 b a e d e a AB AE BE DE AE AD
  exact ⟨e, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If two straight lines `AB`, `CD` are at right angles to the same plane, at `b` and
`d`, they are parallel: in one plane, and not meeting (Fitzpatrick's note). -/
theorem proposition_6 : ∀ (a b c d : Space.Point) (AB CD : Space.Line)
    (π : Space.Plane),
    RightToPlane a b π ∧ RightToPlane c d π ∧ b ≠ d ∧ a.onLine AB ∧ b.onLine AB ∧
    c.onLine CD ∧ d.onLine CD → Parallel AB CD := by
  rintro a b c d AB CD π ⟨⟨hb, ha, hR⟩, ⟨hd, hc, hR'⟩, hbd, haAB, hbAB, hcCD, hdCD⟩
  -- `de` in the plane at right angles to `bd` and to `da`
  obtain ⟨BD, hbBD, hdBD⟩ := Space.line_from_points b d hbd
  obtain ⟨e, heπ, heBD, h₁, h₂⟩ := cross_perp a b d BD π
    ⟨⟨hb, ha, hR⟩, hd, hbd.symm, hbBD, hdBD⟩
  -- the angles `abd`, `cdb`, `cde` are right [Def. 11.3]
  have h₃ := hR d hd hbd.symm
  have h₄ := hR' b hb hbd
  have h₅ := hR' e heπ fun h => heBD (h ▸ hdBD)
  -- `bd`, `da`, `dc` in one plane [Prop. 11.5], with `ab` [Prop. 11.2]
  obtain ⟨τ, hBD, hcτ⟩ := Space.plane_from_line BD c
  euclid_apply proposition_5 e d a b c BD CD τ
  -- the angles `abd`, `bdc` make two right angles: `AB`, `CD` do not meet [Prop. 1.28]
  exact parallel_of_right a b c d AB CD BD τ (by euclid_finish)

end Elements.Book11
