import Elements.Book11.Prop03

set_option systemE.smt false

namespace Elements.Book11

/-- A straight line `ef` at right angles to two straight lines cutting at `e` is not in
their plane. -- Missed by Euclid: he says the line is "set up". -/
theorem off_plane_of_right : ∀ (a c e f : Space.Point) (AB CD : Space.Line)
    (π : Space.Plane),
    AB.inPlane π ∧ CD.inPlane π ∧ e.onLine AB ∧ e.onLine CD ∧ a.onLine AB ∧
    c.onLine CD ∧ a ≠ e ∧ c ≠ e ∧ AB ≠ CD ∧ f ≠ e ∧ Space.angle f e a = ∟ ∧
    Space.angle f e c = ∟ → ¬ f.onPlane π := by
  euclid_intros
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line CD π as CD'
  euclid_apply line_from_points e' f' as EF'
  euclid_apply extend_point AB' a' e' as b'
  euclid_apply off_line_of_right f' e' a' EF'
  euclid_apply off_line_of_right f' e' c' EF'
  euclid_apply Elements.Book1.proposition_13 f' e' b' a' EF' AB'
  by_cases hs : c'.sameSide a' EF'
  · euclid_apply on_line_of_eq_angle c' AB' e' a' f' EF'
    euclid_finish
  · euclid_apply on_line_of_eq_angle c' AB' e' b' f' EF'
    euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 2000000 in
/-- Euclid's argument for 11.4: `ea`, `eb`, `ec`, `ed` equal, cut off on the two
straight lines in the plane, and `geh` drawn through `e`, meeting `ad` at `g` and `cb`
at `h`: `fe` is at right angles to `ge`. -/
theorem proposition_4_lemma : ∀ (a b c d e f g h : Space.Point)
    (AB CD GH : Space.Line) (π : Space.Plane),
    AB.inPlane π ∧ CD.inPlane π ∧ GH.inPlane π ∧ ¬ f.onPlane π ∧
    a.onLine AB ∧ b.onLine AB ∧ c.onLine CD ∧ d.onLine CD ∧ g.onLine GH ∧
    h.onLine GH ∧ e.onLine GH ∧ AB ≠ CD ∧ GH ≠ AB ∧ GH ≠ CD ∧
    Space.between a e b ∧ Space.between c e d ∧ Space.between a g d ∧
    Space.between c h b ∧ Space.between g e h ∧
    Space.dist e b = Space.dist e a ∧ Space.dist e c = Space.dist e a ∧
    Space.dist e d = Space.dist e a ∧
    Space.angle f e a = ∟ ∧ Space.angle f e c = ∟ → Space.angle f e g = ∟ := by
  euclid_intros
  -- in the plane: `ad` equal to `cb`, the angle `dae` to `ebc` [Props. 1.15, 1.4], and
  -- `ge` to `eh`, `ag` to `bh` [Props. 1.15, 1.26]
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_point h π as h'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line CD π as CD'
  euclid_apply Space.pull_line GH π as GH'
  euclid_apply line_from_points a' d' as AD'
  euclid_apply line_from_points c' b' as CB'
  euclid_apply Elements.Book1.proposition_15 a' b' c' d' e' AB' CD'
  euclid_apply Elements.Book1.proposition_4 e' a' d' e' b' c' AB' AD' CD' AB' CB' CD'
  euclid_apply Elements.Book1.proposition_15 g' h' a' b' e' GH' AB'
  euclid_apply Elements.Book1.proposition_26 g' a' e' h' b' e' AD' AB' GH' CB' AB' GH'
  -- `fa` equal to `fb`, `fc` to `fd` [Prop. 1.4]
  euclid_apply Space.line_from_points f a as FA
  euclid_apply Space.line_from_points f b as FB
  euclid_apply Space.line_from_points f c as FC
  euclid_apply Space.line_from_points f d as FD
  euclid_apply Space.line_from_points f e as FE
  euclid_apply Space.line_from_points f g as FG
  euclid_apply Space.line_from_points f h as FH
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points c b as CB
  euclid_apply right_on_line f e a b AB
  euclid_apply right_on_line f e c d CD
  euclid_apply proposition_1_4 e a f e b f AB FA FE AB FB FE
  euclid_apply proposition_1_4 e c f e d f CD FC FE CD FD FE
  -- the angle `fad` equal to `fbc` [Prop. 1.8]
  euclid_apply proposition_1_8 a f d b f c FA FD AD FB FC CB
  -- `fg` equal to `fh` [Prop. 1.4]
  euclid_apply angle_on_ray f a g d AD
  euclid_apply angle_on_ray f b h c CB
  euclid_apply proposition_1_4 a f g b f h FA FG AD FB FH CB
  -- the angles `gef`, `hef` equal [Prop. 1.8], so right angles [Def. 1.10]
  euclid_apply proposition_1_8 e g f e h f GH FG FE GH FH FE
  euclid_apply proposition_1_13 f g e h GH
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If a straight line `fe` is set up at right angles to two straight lines `AB`, `CD`
cutting one another at `e`, at `e`, it is at right angles to the plane `π` through
them. -/
theorem proposition_4 : ∀ (a c e f : Space.Point) (AB CD : Space.Line)
    (π : Space.Plane),
    AB.inPlane π ∧ CD.inPlane π ∧ e.onLine AB ∧ e.onLine CD ∧ a.onLine AB ∧
    c.onLine CD ∧ a ≠ e ∧ c ≠ e ∧ AB ≠ CD ∧ f ≠ e ∧ Space.angle f e a = ∟ ∧
    Space.angle f e c = ∟ → RightToPlane f e π := by
  euclid_intros
  euclid_apply off_plane_of_right a c e f AB CD π
  -- `ea`, `eb`, `ec`, `ed` cut off equal [Prop. 1.3]
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line CD π as CD'
  euclid_apply Elements.Book6.lay_beyond a' e' e' a' AB' as b'
  euclid_apply Elements.Book6.lay_on_ray e' c' e' a' CD' as c₁'
  euclid_apply Elements.Book6.lay_beyond c₁' e' e' a' CD' as d'
  euclid_apply Space.push_point b' π as b
  euclid_apply Space.push_point c₁' π as c₁
  euclid_apply Space.push_point d' π as d
  euclid_apply right_on_line f e c c₁ CD
  refine ⟨by euclid_finish, by euclid_finish, fun x hx hxe => ?_⟩
  -- `geh` drawn through `e` in the plane
  by_cases hxa : x.onLine AB
  · euclid_apply right_on_line f e a x AB
    euclid_finish
  by_cases hxc : x.onLine CD
  · euclid_apply right_on_line f e c x CD
    euclid_finish
  euclid_apply Space.pull_point x π as x'
  euclid_apply line_from_points e' x' as GH'
  euclid_apply Space.push_line GH' π as GH
  by_cases hs : d'.sameSide b' GH'
  · -- it meets `ad` at `g` and `cb` at `h`
    euclid_apply line_from_points a' d' as AD'
    euclid_apply line_from_points c₁' b' as CB'
    euclid_apply intersection_lines_opposing a' d' GH' AD'
    euclid_apply intersection_lines GH' AD' as g'
    euclid_apply intersection_lines_opposing c₁' b' GH' CB'
    euclid_apply intersection_lines GH' CB' as h'
    euclid_assert between a' g' d'
    euclid_assert between c₁' h' b'
    euclid_assert between g' e' h'
    euclid_apply Space.push_point g' π as g
    euclid_apply Space.push_point h' π as h
    euclid_apply proposition_4_lemma a b c₁ d e f g h AB CD GH π
    euclid_apply right_on_line f e g x GH
    euclid_finish
  · -- it meets `ac` at `g` and `db` at `h`: the same, with `c`, `d` exchanged
    euclid_apply line_from_points a' c₁' as AC'
    euclid_apply line_from_points d' b' as DB'
    euclid_apply intersection_lines_opposing a' c₁' GH' AC'
    euclid_apply intersection_lines GH' AC' as g'
    euclid_apply intersection_lines_opposing d' b' GH' DB'
    euclid_apply intersection_lines GH' DB' as h'
    euclid_assert between a' g' c₁'
    euclid_assert between d' h' b'
    euclid_assert between g' e' h'
    euclid_apply Space.push_point g' π as g
    euclid_apply Space.push_point h' π as h
    euclid_apply right_on_line f e c d CD
    euclid_apply proposition_4_lemma a b d c₁ e f g h AB CD GH π
    euclid_apply right_on_line f e g x GH
    euclid_finish

end Elements.Book11
