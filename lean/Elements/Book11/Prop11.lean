import Elements.Book11.Prop10

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- To draw a perpendicular straight line `af` from a given raised point `a` to a given
plane `π`. -/
theorem proposition_11 : ∀ (a : Space.Point) (π : Space.Plane), ¬ a.onPlane π →
    ∃ f : Space.Point, RightToPlane a f π := by
  intro a π ha
  -- a random straight line `BC` in the plane, and `ad` perpendicular to it [Prop. 1.12]
  euclid_apply arbitrary_point as b'
  euclid_apply distinct_points b' as c'
  euclid_apply line_from_points b' c' as BC'
  euclid_apply Space.push_line BC' π as BC
  have haBC : ¬ a.onLine BC := fun h => ha (by euclid_finish)
  obtain ⟨d, hd, hR⟩ := proposition_1_12 a BC haBC
  -- if `ad` is perpendicular to the plane, done
  by_cases hAD : RightToPlane a d π
  · exact ⟨d, hAD⟩
  -- otherwise `de` in the plane at right angles to `BC` [Prop. 1.11]
  obtain ⟨e, heπ, heBC, hE⟩ := proposition_1_11 d BC π ⟨by euclid_finish, hd⟩
  euclid_apply Space.pull_point d π as d'
  euclid_apply exists_distincts_points_on_line BC' d' as c₀'
  euclid_apply Space.push_point c₀' π as c
  euclid_apply Space.line_from_points d e as DE
  euclid_apply Space.line_from_points d a as DA
  -- `af` perpendicular to `de` [Prop. 1.12]
  have haDE : ¬ a.onLine DE := fun h => ha (by euclid_finish)
  obtain ⟨f, hf, hF⟩ := proposition_1_12 a DE haDE
  have hcda : Space.angle c d a = ∟ := by
    have := hR c (by euclid_finish) (by euclid_finish)
    euclid_finish
  have hcde : Space.angle c d e = ∟ := by
    have := hE c (by euclid_finish) (by euclid_finish)
    euclid_finish
  -- `BC` is at right angles to the plane through `ed`, `da` [Prop. 11.4]
  obtain ⟨τ, hdτ, heτ, haτ⟩ := Space.plane_from_points d e a
  euclid_apply proposition_4 e a d c DE DA τ
  -- `f` is not `d`, else `ad` would be at right angles to the plane [Prop. 11.4]
  have hfd : f ≠ d := by
    intro hfd
    subst hfd
    apply hAD
    have hfe : Space.angle a f e = ∟ := hF e (by euclid_finish) (by euclid_finish)
    have hfc : Space.angle a f c = ∟ := by
      have := hR c (by euclid_finish) (by euclid_finish)
      euclid_finish
    exact proposition_4 e c f a DE BC π (by euclid_finish)
  -- `gh` through `f` parallel to `BC` [Prop. 1.31], at right angles to the same plane
  -- [Prop. 11.8], so to `fa` [Def. 11.3]
  have hfBC : ¬ f.onLine BC := by
    intro h
    exact hfd (by euclid_finish)
  obtain ⟨GH, hGHπ, hfGH, hpar⟩ := proposition_1_31 f BC π
    ⟨by euclid_finish, by euclid_finish, hfBC⟩
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_line GH π as GH'
  euclid_apply exists_distincts_points_on_line GH' f' as g'
  euclid_apply Space.push_point g' π as g
  have hp : Parallel BC GH := ⟨π, by euclid_finish, hGHπ, hpar⟩
  euclid_apply proposition_8 c d g f BC GH τ
  have hgfa : Space.angle g f a = ∟ :=
    ‹∀ x : Space.Point, x.onPlane τ → x ≠ f → Space.angle g f x = ∟› a
      (by euclid_finish) (by euclid_finish)
  -- `af` is at right angles to `gh`, `de`: to the plane [Prop. 11.4]
  have hafd : Space.angle a f d = ∟ := hF d (by euclid_finish) (by euclid_finish)
  exact ⟨f, proposition_4 g d f a GH DE π (by euclid_finish)⟩

end Elements.Book11
