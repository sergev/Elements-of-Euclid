import Elements.Book11.Prop11

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- To set up a straight line `da` at right angles to a given plane `π` from a given point
`a` in it. -/
theorem proposition_12 : ∀ (a : Space.Point) (π : Space.Plane), a.onPlane π →
    ∃ d : Space.Point, RightToPlane d a π := by
  intro a π ha
  -- a raised point `b`, and the perpendicular `bc` to the plane [Prop. 11.11]
  obtain ⟨b, hb⟩ := Space.point_off_plane π
  obtain ⟨c, hR⟩ := proposition_11 b π hb
  by_cases hac : a = c
  · subst hac
    exact ⟨b, hR⟩
  -- `ad` drawn from `a` parallel to `bc` [Prop. 1.31]; it is at right angles to the plane
  -- [Prop. 11.8]
  euclid_apply Space.line_from_points b c as BC
  obtain ⟨σ, hBC, haσ⟩ := Space.plane_from_line BC a
  have haBC : ¬ a.onLine BC := by
    intro h
    exact hac (by euclid_finish)
  obtain ⟨AD, hADσ, haAD, hpar⟩ := proposition_1_31 a BC σ ⟨hBC, haσ, haBC⟩
  euclid_apply Space.pull_point a σ as a'
  euclid_apply Space.pull_line AD σ as AD'
  euclid_apply exists_distincts_points_on_line AD' a' as d'
  euclid_apply Space.push_point d' σ as d
  have hp : Parallel BC AD := ⟨σ, hBC, hADσ, hpar⟩
  exact ⟨d, proposition_8 b c d a BC AD π (by euclid_finish)⟩

end Elements.Book11
