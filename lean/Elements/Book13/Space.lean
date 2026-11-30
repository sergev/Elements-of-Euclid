import Elements.Book13.Lemmas

/-! Lemmas of space for the five figures: right angles, perpendiculars to a plane and the
distances of points raised on them. -/

namespace Elements.Book13

open Elements.Book1 Elements.Book11 Elements.Book12

/-- A point `b` at right angles to the straight line `pa` at `p` is off it. -/
theorem right_off_line : ∀ (a p b : Space.Point) (L : Space.Line),
    p.onLine L ∧ a.onLine L ∧ p ≠ a ∧ b ≠ p ∧ Space.angle a p b = ∟ → ¬ b.onLine L := by
  rintro a p b L ⟨hp, ha, hpa, hbp, hR⟩ hb
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point p π as p'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_line L π as L'
  have h₁ : ∠ a':p':b' = ∟ := by euclid_finish
  have := off_line_of_right a' p' b' L' (by euclid_finish)
  euclid_finish

/-- At a corner `p` of a face in the plane `σ`, with sides `pa`, `pb` at right angles,
`qp` at right angles to both is at right angles to the plane [Prop. 11.4], and so to `pr`
for any `r` of the plane [Def. 11.3]. -/
theorem right_from_face : ∀ (q p a b r : Space.Point) (σ : Space.Plane),
    p.onPlane σ ∧ a.onPlane σ ∧ b.onPlane σ ∧ r.onPlane σ ∧ a ≠ p ∧ b ≠ p ∧ q ≠ p ∧
    r ≠ p ∧ Space.angle a p b = ∟ ∧ Space.angle q p a = ∟ ∧ Space.angle q p b = ∟ →
    Space.angle q p r = ∟ := by
  rintro q p a b r σ ⟨hp, ha, hb, hr, hap, hbp, hqp, hrp, h₁, h₂, h₃⟩
  obtain ⟨PA, pPA, aPA⟩ := Space.line_from_points p a (Ne.symm hap)
  obtain ⟨PB, pPB, bPB⟩ := Space.line_from_points p b (Ne.symm hbp)
  have hbPA := right_off_line a p b PA ⟨pPA, aPA, Ne.symm hap, hbp, h₁⟩
  have R := proposition_4 a b p q PA PB σ
    ⟨Space.line_in_plane p a PA σ ⟨Ne.symm hap, pPA, aPA, hp, ha⟩,
      Space.line_in_plane p b PB σ ⟨Ne.symm hbp, pPB, bPB, hp, hb⟩, pPA, pPB, aPA, bPB,
      hap, hbp, fun h => hbPA (h ▸ bPB), hqp, h₂, h₃⟩
  exact R.2.2 r hr hrp

/-- Prop. 1.47 in space, for a right angle `bac`. -/
theorem right_sq : ∀ (a b c : Space.Point), b ≠ a ∧ c ≠ a ∧ Space.angle b a c = ∟ →
    Space.dist b c * Space.dist b c =
      Space.dist b a * Space.dist b a + Space.dist a c * Space.dist a c := by
  rintro a b c ⟨hba, hca, hR⟩
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (Ne.symm hba)
  obtain ⟨CA, cCA, aCA⟩ := Space.line_from_points c a hca
  have hc := right_off_line b a c AB ⟨aAB, bAB, Ne.symm hba, hca, hR⟩
  have hbc : b ≠ c := fun h => hc (h ▸ bAB)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c hbc
  exact proposition_1_47 a b c AB BC CA ⟨⟨aAB, bAB, Ne.symm hba, bBC, cBC, cCA, aCA,
    fun h => hc (h ▸ cBC), fun h => hc (by
      have : CA = AB := Space.line_unique a b CA AB ⟨Ne.symm hba, aCA, h ▸ bBC,
        aAB, bAB⟩
      exact this ▸ cCA), fun h => hc (h ▸ cCA)⟩, hR⟩

/-- A distance read from the other end. -/
theorem dist_rev {x y : Space.Point} {s : ℝ} (h : Space.dist x y = s) : Space.dist y x = s :=
  Space.dist_symm y x ▸ h

/-- Ends of a side of length `s > 0` are distinct. -/
theorem ne_of_dist {a b : Space.Point} {s : ℝ} (h : Space.dist a b = s) (hs : 0 < s) :
    a ≠ b := fun e => by
  subst e
  rw [Space.dist_self] at h
  linarith

/-- A right angle at `p` makes `p`, `q`, `r` three points. -/
theorem ne_of_right {q p r : Space.Point} (hq : q ≠ p) (hr : r ≠ p)
    (h : Space.angle q p r = ∟) : q ≠ r := by
  obtain ⟨L, pL, qL⟩ := Space.line_from_points p q (Ne.symm hq)
  have := right_off_line q p r L ⟨pL, qL, Ne.symm hq, hr, h⟩
  exact fun e => this (e ▸ qL)

/-- On a straight line of space, of two points on one side of `c`, the nearer is between
`c` and the farther. -/
theorem between_of_lt : ∀ (c x y : Space.Point) (L : Space.Line),
    c.onLine L ∧ x.onLine L ∧ y.onLine L ∧ x ≠ c ∧ y ≠ c ∧ ¬ Space.between x c y ∧
    Space.dist c x < Space.dist c y → Space.between c x y := by
  rintro c x y L ⟨hc, hx, hy, hxc, hyc, hn, hlt⟩
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L c
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point x π as x'
  euclid_apply Space.pull_point y π as y'
  euclid_apply Space.pull_line L π as L'
  have e₁ : Space.dist c x = |(c'─x')| := by euclid_finish
  have e₂ : Space.dist c y = |(c'─y')| := by euclid_finish
  have hxy : x' ≠ y' := fun h => by
    have : x = y := Space.over_unique π x' x y ⟨‹_›, h ▸ ‹_›⟩
    subst this; linarith
  rcases between_points c' x' y' L' (by euclid_finish) with h | h | h
  · exact Space.over_between π c' x' y' c x y ⟨‹_›, ‹_›, ‹_›, h⟩
  · exact absurd (Space.over_between π x' c' y' x c y ⟨‹_›, ‹_›, ‹_›, h⟩) hn
  · exfalso
    have := between_if c' y' x' h
    have : 0 < |(y'─x')| := length_pos_of_ne y' x' (Ne.symm hxy)
    have : |(c'─x')| = |(c'─y')| + |(y'─x')| := by linarith
    linarith

/-- Two points raised to equal heights over `e`, `e'` of the plane, on one side, are as
far apart as `e`, `e'` [Props. 11.6, 1.33]. -/
theorem edge_level {π : Space.Plane} {e e' q q' : Space.Point} {t s : ℝ}
    (R : RightToPlane q e π) (R' : RightToPlane q' e' π) (hs : q.sameSide q' π)
    (hee : e ≠ e') (h₁ : Space.dist e q = t) (h₂ : Space.dist e' q' = t)
    (h : Space.dist e e' = s) : Space.dist q q' = s := by
  have := above_sq R R' hs hee
  rw [Space.dist_symm q e, Space.dist_symm q' e', h₁, h₂, h] at this
  exact sq_inj (Space.dist_nonneg q q') (h ▸ Space.dist_nonneg e e') (by linarith)

/-- A point raised to the height `t` over `e`, and `m` of the plane at `d` from `e`: as
far apart as the sides of the hexagon and decagon make the pentagon's `s` [Prop. 1.47]. -/
theorem edge_slant {π : Space.Plane} {e m q : Space.Point} {t d s : ℝ}
    (R : RightToPlane q e π) (hm : m.onPlane π) (hme : m ≠ e)
    (h₁ : Space.dist m e = d) (h₂ : Space.dist e q = t) (hs : s * s = t * t + d * d)
    (hs₀ : 0 ≤ s) : Space.dist m q = s := by
  have := above_dist R hm hme
  rw [h₁, h₂] at this
  exact sq_inj (Space.dist_nonneg m q) hs₀ (by linarith)

/-- A point raised to the height `h'` over `v`, and one to `t` over `e` on the same side:
`s` when the plane distance is `t`, and the excess of the heights `d`. -/
theorem edge_apex {π : Space.Plane} {v e z q : Space.Point} {t d s : ℝ}
    (Rz : RightToPlane z v π) (Rq : RightToPlane q e π) (hs : z.sameSide q π)
    (hve : v ≠ e) (h₁ : Space.dist v z = t + d) (h₂ : Space.dist e q = t)
    (h₃ : Space.dist v e = t) (hss : s * s = t * t + d * d) (hs₀ : 0 ≤ s) :
    Space.dist z q = s := by
  have := above_sq Rz Rq hs hve
  rw [Space.dist_symm z v, Space.dist_symm q e, h₁, h₂, h₃] at this
  exact sq_inj (Space.dist_nonneg z q) hs₀ (by linarith)

/-- At `e` of the plane `π`, `eq` at right angles to it on the side of `p`, equal to
`c₀c₁` [Props. 11.12, 1.3]. -/
theorem raise : ∀ (e c₀ c₁ p : Space.Point) (π : Space.Plane),
    e.onPlane π ∧ ¬ p.onPlane π ∧ c₀ ≠ c₁ →
    ∃ q : Space.Point, RightToPlane q e π ∧ q.sameSide p π ∧
      Space.dist e q = Space.dist c₀ c₁ := by
  rintro e c₀ c₁ p π ⟨he, hp, hc⟩
  obtain ⟨x, R, hx⟩ := perp_on_side e p π ⟨he, hp⟩
  have hxe : x ≠ e := fun h => R.2.1 (h ▸ he)
  obtain ⟨L, eL, xL⟩ := Space.line_from_points e x (Ne.symm hxe)
  obtain ⟨q, qL, hqe, hn, hd⟩ := lay_space e x c₀ c₁ L ⟨eL, xL, Ne.symm hxe, hc⟩
  have Rq := RightToPlane.of_on_line x e q L π ⟨R, xL, eL, qL, hqe⟩
  exact ⟨q, Rq, Space.same_side_trans q x p π
    ⟨same_side_on_ray q e x L π ⟨he, R.2.1, eL, xL, qL, hqe, hn⟩, hx⟩, hd⟩

/-- On a straight line, `o` on the ray from `b` towards `z`, and `x` on the ray towards
`y` beyond `b` from `z`: `b` is between `o` and `x`. -/
theorem between_rays : ∀ (z b y o x : Space.Point) (L : Space.Line),
    z.onLine L ∧ b.onLine L ∧ y.onLine L ∧ o.onLine L ∧ x.onLine L ∧ Space.between z b y ∧
    o ≠ b ∧ x ≠ b ∧ ¬ Space.between o b z ∧ ¬ Space.between x b y →
    Space.between o b x := by
  rintro z b y o x L ⟨hz, hb, hy, ho, hx, hzby, hob, hxb, h₁, h₂⟩
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L b
  euclid_apply Space.pull_point z π as z'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point y π as y'
  euclid_apply Space.pull_point o π as o'
  euclid_apply Space.pull_point x π as x'
  euclid_apply Space.pull_line L π as L'
  have m₁ : between z' b' y' := Space.over_between' π z' b' y' z b y ⟨‹_›, ‹_›, ‹_›, hzby⟩
  have m₂ : ¬ between o' b' z' := fun h => h₁ (Space.over_between π o' b' z' o b z
    ⟨‹_›, ‹_›, ‹_›, h⟩)
  have m₃ : ¬ between x' b' y' := fun h => h₂ (Space.over_between π x' b' y' x b y
    ⟨‹_›, ‹_›, ‹_›, h⟩)
  have m₄ : o' ≠ b' := fun h => hob (Space.over_unique π o' o b ⟨‹_›, h ▸ ‹_›⟩)
  have m₅ : x' ≠ b' := fun h => hxb (Space.over_unique π x' x b ⟨‹_›, h ▸ ‹_›⟩)
  have : between o' b' x' := by euclid_finish
  exact Space.over_between π o' b' x' o b x ⟨‹_›, ‹_›, ‹_›, this⟩

end Elements.Book13
