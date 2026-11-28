import Elements.Book11.Prop07

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If two straight lines `AB`, `CD` are parallel, and `AB` is at right angles to a plane
`π` at `b`, then `CD`, meeting the plane at `d`, is at right angles to it too. -/
theorem proposition_8 : ∀ (a b c d : Space.Point) (AB CD : Space.Line) (π : Space.Plane),
    Parallel AB CD ∧ RightToPlane a b π ∧ a.onLine AB ∧ b.onLine AB ∧ c.onLine CD ∧
    d.onLine CD ∧ d.onPlane π ∧ c ≠ d → RightToPlane c d π := by
  rintro a b c d AB CD π ⟨⟨τ, hAB, hCD, hpar⟩, hR, ha, hb, hc, hd, hdπ, hcd⟩
  have hbd : b ≠ d := fun h => hpar b hb (h ▸ hd)
  -- `ab`, `cd`, `bd` in one plane [Prop. 11.7]
  euclid_apply Space.line_from_points b d as BD
  euclid_apply proposition_7 b d AB CD BD τ
  -- `de` drawn in the plane at right angles to `bd`, equal to `ab`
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
  -- the angles `abd`, `abe` are right [Def. 11.3]
  have h₁ : Space.angle a b d = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ b → Space.angle a b x = ∟› d
      (by euclid_finish) (by euclid_finish)
  have h₂ : Space.angle a b e = ∟ :=
    ‹∀ x : Space.Point, x.onPlane π → x ≠ b → Space.angle a b x = ∟› e
      (by euclid_finish) (by euclid_finish)
  -- the angles `abd`, `cdb` make two right angles [Prop. 1.29]: `cdb` is right
  euclid_apply Space.pull_point a τ as a''
  euclid_apply Space.pull_point b τ as b''
  euclid_apply Space.pull_point d τ as d''
  euclid_apply Space.pull_line AB τ as AB''
  euclid_apply Space.pull_line CD τ as CD''
  euclid_apply Space.pull_line BD τ as BD''
  have hn : ¬ AB''.intersectsLine CD'' := fun h => by
    euclid_apply intersection_lines AB'' CD'' h as q''
    euclid_apply Space.push_point q'' τ as q
    exact hpar q (by euclid_finish) (by euclid_finish)
  euclid_apply point_on_line_same_side BD'' CD'' a'' as c''
  euclid_apply Space.push_point c'' τ as c₂
  euclid_apply extend_point AB'' a'' b'' as x''
  euclid_apply extend_point CD'' c'' d'' as y''
  euclid_apply extend_point BD'' d'' b'' as z''
  euclid_apply extend_point BD'' b'' d'' as w''
  euclid_apply Elements.Book1.proposition_29 x'' a'' y'' c'' z'' w'' b'' d''
    AB'' CD'' BD''
  euclid_apply right_on_line b d c₂ c CD
  -- `ad` equal to `be` [Prop. 1.4], the angle `abe` to `eda` [Prop. 1.8]
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points a e as AE
  euclid_apply Space.line_from_points b e as BE
  euclid_apply Space.line_from_points d e as DE
  euclid_apply proposition_1_4 b a d d e b AB AD BD DE BE BD
  euclid_apply proposition_1_8 b a e d e a AB AE BE DE AE AD
  -- `ed` is at right angles to the plane through `bd`, `da` [Prop. 11.4], so to `dc`
  euclid_apply proposition_4 b a d e BD AD τ
  have h₃ : Space.angle e d c = ∟ :=
    ‹∀ x : Space.Point, x.onPlane τ → x ≠ d → Space.angle e d x = ∟› c
      (by euclid_finish) (by euclid_finish)
  -- `cd` is at right angles to `db`, `de`: to the plane [Prop. 11.4]
  euclid_apply proposition_4 b e d c BD DE π
  euclid_finish

end Elements.Book11
