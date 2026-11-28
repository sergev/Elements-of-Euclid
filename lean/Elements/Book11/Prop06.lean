import Elements.Book11.Prop05

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If two straight lines `AB`, `CD` are at right angles to the same plane, at `b` and
`d`, they are parallel: in one plane, and not meeting (Fitzpatrick's note). -/
theorem proposition_6 : ∀ (a b c d : Space.Point) (AB CD : Space.Line)
    (π : Space.Plane),
    RightToPlane a b π ∧ RightToPlane c d π ∧ b ≠ d ∧ a.onLine AB ∧ b.onLine AB ∧
    c.onLine CD ∧ d.onLine CD → Parallel AB CD := by
  euclid_intros
  -- `de` drawn in the plane at right angles to `bd`, equal to `ab`
  euclid_apply Space.line_from_points b d as BD
  obtain ⟨σ, haσ, hbσ, hdσ⟩ := Space.plane_from_points a b d
  euclid_apply Space.pull_point a σ as a₁
  euclid_apply Space.pull_point b σ as b₁
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_line BD π as BD'
  euclid_apply extend_point BD' b' d' as z'
  euclid_apply Elements.Book1.proposition_11 b' z' d' BD' as f'
  euclid_apply line_from_points d' f' as DF'
  euclid_apply Elements.Book6.lay_on_ray d' f' a₁ b₁ DF' as e'
  euclid_apply Space.push_point e' π as e
  -- the angles `abd`, `abe`, `cdb`, `cde` are right [Def. 11.3]
  have h₁ : Space.angle a b d = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ b → Space.angle a b x = ∟› d
      (by euclid_finish) (by euclid_finish)
  have h₂ : Space.angle a b e = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ b → Space.angle a b x = ∟› e
      (by euclid_finish) (by euclid_finish)
  have h₃ : Space.angle c d b = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ d → Space.angle c d x = ∟› b
      (by euclid_finish) (by euclid_finish)
  have h₄ : Space.angle c d e = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ d → Space.angle c d x = ∟› e
      (by euclid_finish) (by euclid_finish)
  -- `ad` equal to `be` [Prop. 1.4]
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points a e as AE
  euclid_apply Space.line_from_points b e as BE
  euclid_apply Space.line_from_points d e as DE
  euclid_apply proposition_1_4 b a d d e b AB AD BD DE BE BD
  -- the angle `abe` equal to `eda` [Prop. 1.8]: `ed` at right angles to `da`
  euclid_apply proposition_1_8 b a e d e a AB AE BE DE AE AD
  -- `bd`, `da`, `dc` in one plane [Prop. 11.5], with `ab` [Prop. 11.2]
  obtain ⟨τ, hBD, hcτ⟩ := Space.plane_from_line BD c
  euclid_apply proposition_5 e d a b c BD CD τ
  refine ⟨τ, by euclid_finish, by euclid_finish, fun p hpAB hpCD => ?_⟩
  -- the angles `abd`, `bdc` make two right angles: `AB`, `CD` do not meet [Prop. 1.28]
  euclid_apply Space.pull_point a τ as a'
  euclid_apply Space.pull_point b τ as b'
  euclid_apply Space.pull_point d τ as d'
  euclid_apply Space.pull_point p τ as p'
  euclid_apply Space.pull_line AB τ as AB'
  euclid_apply Space.pull_line CD τ as CD'
  euclid_apply Space.pull_line BD τ as BD'
  euclid_apply point_on_line_same_side BD' CD' a' as c'
  euclid_apply Space.push_point c' τ as c₂
  euclid_apply right_on_line b d c c₂ CD
  euclid_apply extend_point AB' a' b' as x'
  euclid_apply extend_point CD' c' d' as y'
  euclid_apply extend_point BD' d' b' as z'
  euclid_apply extend_point BD' b' d' as w'
  euclid_apply Elements.Book1.proposition_28 x' a' y' c' z' w' b' d' AB' CD' BD'
  euclid_finish

end Elements.Book11
