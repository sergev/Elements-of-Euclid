import Elements.Book13.Prop09
import Elements.Book13.Prop10
import Elements.Book13.Prop11
import Elements.Book13.Prop13

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book3

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The straight line `gh` at right angles to `ab` at its middle `h` does not separate `b`
from `c`, when the angle `abc`, with `ab` equal to `bc`, is greater than a right angle:
else it would cut `bc` at `x`, `xa` equal to `xb` [Prop. 1.4], and the triangle `abx`
would have two angles equal to `abc` [Prop. 1.5], against Prop. 1.17. Missed by
Euclid. -/
theorem bisector_side : ∀ (a b c g h : Point) (AB BC GH : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧ ¬ c.onLine AB ∧
    between a h b ∧ |(a─h)| = |(h─b)| ∧ distinctPointsOnLine g h GH ∧ ∠ a:h:g = ∟ ∧
    c.sameSide g AB ∧ ∟ < ∠ a:b:c → c.sameSide b GH := by
  euclid_intros
  by_contra hn
  -- `gh` cuts `bc` at `x`, `b` excepted
  have hbGH : ¬ b.onLine GH := by euclid_finish
  have : ∃ x, x.onLine GH ∧ x.onLine BC ∧ (between b x c ∨ x = c) := by
    by_cases hc : c.onLine GH
    · exact ⟨c, hc, by euclid_finish, Or.inr rfl⟩
    · euclid_apply intersection_lines_opposing b c GH BC
      euclid_apply intersection_lines GH BC as x
      exact ⟨x, by euclid_finish, by euclid_finish, Or.inl (by euclid_finish)⟩
  obtain ⟨x, xGH, xBC, hx⟩ := this
  euclid_apply line_from_points a x as AX
  euclid_apply line_from_points h x as HX
  have hxh : x ≠ h := by euclid_finish
  -- `xa` is equal to `xb` [Prop. 1.4]
  euclid_apply right_angle_on_lines a h g a x AB GH
  euclid_apply right_angle_on_lines a h g b x AB GH
  have r₁ : ∠ a:h:x = ∠ b:h:x := by euclid_finish
  euclid_apply Elements.Book1.proposition_4 h a x h b x AB AX HX AB BC HX
  -- the angles at `a`, `b` of `abx` are equal [Prop. 1.5], each equal to `abc`
  have r₂ : ∠ a:b:x = ∠ a:b:c := by euclid_finish
  euclid_apply Elements.Book1.proposition_17 x a b AX AB BC
  have : ∠ x:a:b = ∠ a:b:x := by euclid_finish
  have : ∠ a:b:x = ∠ x:b:a := by euclid_finish
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The middles `m₁`, `m₂` of equal circumferences `ab`, `bc` about `g`, found by the
perpendiculars `gh₁`, `gh₂` drawn across: the circumference `m₁m₂` is equal to `ab`
[C.N. 2], and so the chord [Prop. 3.29]. `gb` separates `a` from `c`, and `gh₁` does not
separate `b` from `c` (`diagonal_foot`, `bisector_side`). -/
theorem mid_chord : ∀ (a b c g h₁ h₂ m₁ m₂ : Point) (AB BC GB GM : Line) (α : Circle),
    g.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ m₁.onCircle α ∧
    m₂.onCircle α ∧ distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧
    distinctPointsOnLine g b GB ∧ distinctPointsOnLine g m₁ GM ∧ h₁.onLine GM ∧
    between a h₁ b ∧ between g h₁ m₁ ∧ between b h₂ c ∧ between g h₂ m₂ ∧
    ∠ a:g:b = ∠ a:g:m₁ + ∠ m₁:g:b ∧ ∠ b:g:c = ∠ b:g:m₂ + ∠ m₂:g:c ∧
    a.opposingSides c GB ∧ c.sameSide b GM ∧
    α.arc a m₁ g = α.arc m₁ b g ∧ α.arc b m₂ g = α.arc m₂ c g ∧
    α.arc a b g = α.arc a m₁ g + α.arc m₁ b g ∧
    α.arc b c g = α.arc b m₂ g + α.arc m₂ c g ∧ α.arc a b g = α.arc b c g →
    |(m₁─m₂)| = |(a─b)| := by
  euclid_intros
  euclid_apply line_from_points g a as GA
  euclid_apply line_from_points g c as GC
  euclid_apply sum_angles_if g a b m₁ GA GB
  euclid_apply sum_angles_if g b c m₂ GB GC
  euclid_apply line_from_points m₁ m₂ as MM
  euclid_apply center_add g m₁ b m₂ GM GB α
  euclid_apply proposition_29 m₁ m₂ a b g g MM AB α α
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- `mid_chord` in a regular pentagon about `g`: the middles of the circumferences `ab`,
`bc` are a side apart. -/
theorem mid_chord_step : ∀ (a b c d e g h₁ h₂ m₁ m₂ : Point) (AB BC CD DE EA : Line)
    (α : Circle),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e ∧ g.isCentre α ∧ inscribedPentagon a b c d e α ∧
    g.sameSide c AB ∧ g.sameSide a BC ∧ g.sameSide d EA ∧ m₁.onCircle α ∧
    m₂.onCircle α ∧ between a h₁ b ∧ |(a─h₁)| = |(h₁─b)| ∧ ∠ a:h₁:g = ∟ ∧
    between g h₁ m₁ ∧ between b h₂ c ∧ between g h₂ m₂ ∧
    ∠ a:g:b = ∠ a:g:m₁ + ∠ m₁:g:b ∧ ∠ b:g:c = ∠ b:g:m₂ + ∠ m₂:g:c ∧
    α.arc a m₁ g = α.arc m₁ b g ∧ α.arc b m₂ g = α.arc m₂ c g ∧
    α.arc a b g = α.arc a m₁ g + α.arc m₁ b g ∧
    α.arc b c g = α.arc b m₂ g + α.arc m₂ c g ∧ α.arc a b g = α.arc b c g →
    |(m₁─m₂)| = |(a─b)| := by
  rintro a b c d e g h₁ h₂ m₁ m₂ AB BC CD DE EA α ⟨hP, hE, hQ, hg, hI, s₁, s₂, s₅, hm₁,
    hm₂,     b₁, e₁, r₁, b₂, b₃, b₄, a₁, a₂, c₁, c₂, c₃, c₄, c₅⟩
  have hθ := pentagon_angles a b c d e AB BC CD DE EA hP
  obtain ⟨m, k₁, k₂, -, -, -⟩ := diagonal_foot a b c d e g AB BC CD DE EA
    ⟨hP, hE, hQ, by euclid_finish, by euclid_finish, by euclid_finish, s₁, s₂, s₅⟩
  have hR : (0 : ℝ) < ∟ := by
    have : 0 < ∠ a:b:c := by euclid_finish
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hQ
    linarith
  have hθ' : ∟ < ∠ a:b:c := by
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hQ
    linarith
  euclid_apply line_from_points g b as GB
  euclid_apply line_from_points g m₁ as GM
  have hab := bisector_side a b c g h₁ AB BC GM ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, b₁, e₁, by euclid_finish, r₁, by euclid_finish, hθ'⟩
  exact mid_chord a b c g h₁ h₂ m₁ m₂ AB BC GB GM α ⟨hg, by euclid_finish,
    by euclid_finish, by euclid_finish, hm₁, hm₂, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, b₁, b₂, b₃, b₄, a₁, a₂,
    by euclid_finish, hab, c₁, c₂, c₃, c₄, c₅⟩

/-- `z` on the ray from `m` beyond which `w` lies, `m` between `a`, `w`: `m` is between
`a` and `z`. -/
theorem between_on_ray : ∀ (a m w z : Point) (L : Line),
    between a m w ∧ a.onLine L ∧ m.onLine L ∧ z.onLine L ∧ z ≠ m ∧ ¬ between z m w →
    between a m z := by
  euclid_intros
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- The circle `EFGHK` of 13.16, about `g` with the radius `gy`: the equilateral and
equiangular pentagon `abcde` in it [Prop. 4.11], and the middles `m₁`, …, `m₅` of its
circumferences [Props. 1.12, 3.26]. The halves `am₁`, `m₁b`, … are the decagon's side,
the chords `m₁m₂`, … the pentagon's [Prop. 3.29]; the square on the pentagon's side is
those on the hexagon's and the decagon's [Prop. 13.10], and the decagon's side added to
the hexagon's is cut in extreme and mean ratio [Prop. 13.9]. -/
theorem icosa_base : ∀ (g y : Point), g ≠ y →
    ∃ (a b c d e m₁ m₂ m₃ m₄ m₅ z w : Point) (AB BC CD DE EA AM : Line) (α : Circle),
      g.isCentre α ∧ pentagon a b c d e AB BC CD DE EA ∧ inscribedPentagon a b c d e α ∧
      equilateralPentagon a b c d e ∧ |(g─a)| = |(g─y)| ∧ m₁.onCircle α ∧
      m₂.onCircle α ∧ m₃.onCircle α ∧ m₄.onCircle α ∧ m₅.onCircle α ∧
      |(m₁─b)| = |(a─m₁)| ∧ |(b─m₂)| = |(a─m₁)| ∧ |(m₂─c)| = |(a─m₁)| ∧
      |(c─m₃)| = |(a─m₁)| ∧ |(m₃─d)| = |(a─m₁)| ∧ |(d─m₄)| = |(a─m₁)| ∧
      |(m₄─e)| = |(a─m₁)| ∧ |(e─m₅)| = |(a─m₁)| ∧ |(m₅─a)| = |(a─m₁)| ∧
      |(m₁─m₂)| = |(a─b)| ∧ |(m₂─m₃)| = |(a─b)| ∧ |(m₃─m₄)| = |(a─b)| ∧
      |(m₄─m₅)| = |(a─b)| ∧ |(m₅─m₁)| = |(a─b)| ∧ DecagonSide α g a m₁ AM ∧
      |(a─b)| * |(a─b)| = |(g─a)| * |(g─a)| + |(a─m₁)| * |(a─m₁)| ∧
      |(g─a)| * |(g─a)| = |(a─m₁)| * (|(g─a)| + |(a─m₁)|) ∧
      |(a─z)| = |(g─a)| + |(a─m₁)| ∧ |(g─w)| + |(g─w)| = |(g─a)| := by
  intro g y hgy
  obtain ⟨α, hg, hy⟩ := circle_from_points g y hgy
  obtain ⟨a, b, c, d, e, AB, BC, CD, DE, EA, hP, hI, hE, hQ⟩ :=
    Elements.Book4.proposition_11 g α hg
  obtain ⟨f', α', hf', hI', s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀⟩ :=
    pentagon_circle a b c d e AB BC CD DE EA ⟨hP, hE, hQ⟩
  have : f'.isCentre α := proposition_9' a b c f' g α (by euclid_finish)
  obtain rfl : g = f' := centre_unique g f' α ⟨hg, this⟩
  -- the middles of the circumferences
  obtain ⟨h₁, m₁, x₁, x₂, x₃, -, x₅, x₆, -, x₈, x₉, x₁₀, x₁₁⟩ := bisect_arc a b g AB α
    ⟨hg, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨h₂, m₂, y₁, y₂, y₃, -, y₅, y₆, -, y₈, y₉, y₁₀, y₁₁⟩ := bisect_arc b c g BC α
    ⟨hg, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨h₃, m₃, z₁, z₂, z₃, -, z₅, z₆, -, z₈, z₉, z₁₀, z₁₁⟩ := bisect_arc c d g CD α
    ⟨hg, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨h₄, m₄, w₁, w₂, w₃, -, w₅, w₆, -, w₈, w₉, w₁₀, w₁₁⟩ := bisect_arc d e g DE α
    ⟨hg, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨h₅, m₅, v₁, v₂, v₃, -, v₅, v₆, -, v₈, v₉, v₁₀, v₁₁⟩ := bisect_arc e a g EA α
    ⟨hg, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  -- the circumferences of the sides are equal [Prop. 3.28]
  have u₁ := proposition_28 a b b c g g AB BC α α (by euclid_finish)
  have u₂ := proposition_28 b c c d g g BC CD α α (by euclid_finish)
  have u₃ := proposition_28 c d d e g g CD DE α α (by euclid_finish)
  have u₄ := proposition_28 d e e a g g DE EA α α (by euclid_finish)
  have u₅ := proposition_28 e a a b g g EA AB α α (by euclid_finish)
  -- the chords between the middles
  have k₁ := mid_chord_step a b c d e g h₁ h₂ m₁ m₂ AB BC CD DE EA α ⟨hP, hE, hQ, hg, hI,
    s₁, s₂, s₅, x₅, y₅, x₁, x₂, x₃, x₆, y₁, y₆, x₈, y₈, x₉, y₉, x₁₀, y₁₀, u₁⟩
  have k₂ := mid_chord_step b c d e a g h₂ h₃ m₂ m₃ BC CD DE EA AB α ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hg, by euclid_finish, by euclid_finish, s₃,
    by euclid_finish, y₅, z₅, y₁, y₂, y₃, y₆, z₁, z₆, y₈, z₈, y₉, z₉, y₁₀, z₁₀, u₂⟩
  have k₃ := mid_chord_step c d e a b g h₃ h₄ m₃ m₄ CD DE EA AB BC α ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hg, by euclid_finish, by euclid_finish, s₄,
    by euclid_finish, z₅, w₅, z₁, z₂, z₃, z₆, w₁, w₆, z₈, w₈, z₉, w₉, z₁₀, w₁₀, u₃⟩
  have k₄ := mid_chord_step d e a b c g h₄ h₅ m₄ m₅ DE EA AB BC CD α ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hg, by euclid_finish, by euclid_finish, s₅,
    by euclid_finish, w₅, v₅, w₁, w₂, w₃, w₆, v₁, v₆, w₈, v₈, w₉, v₉, w₁₀, v₁₀, u₄⟩
  have k₅ := mid_chord_step e a b c d g h₅ h₁ m₅ m₁ EA AB BC CD DE α ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hg, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, v₅, x₅, v₁, v₂, v₃, v₆, x₁, x₆, v₈, x₈, v₉, x₉,
    v₁₀, x₁₀, u₅⟩
  -- the five circumferences make the circle: each half is a tenth
  have pa := pentagon_arcs a b c d e g AB BC CD DE EA α
    ⟨hP, hI, s₁, s₂, s₈, by euclid_finish, s₅⟩
  -- the halves are equal [Prop. 3.29]
  obtain ⟨AM, aAM, mAM⟩ := line_from_points a m₁ (by euclid_finish)
  obtain ⟨BM, bBM, mBM⟩ := line_from_points b m₂ (by euclid_finish)
  obtain ⟨CM, cCM, mCM⟩ := line_from_points c m₃ (by euclid_finish)
  obtain ⟨DM, dDM, mDM⟩ := line_from_points d m₄ (by euclid_finish)
  obtain ⟨EM, eEM, mEM⟩ := line_from_points e m₅ (by euclid_finish)
  have hAM : ¬ g.onLine AM := by euclid_finish
  have q₂ := proposition_29 b m₂ a m₁ g g BM AM α α ⟨hg, hg, by euclid_finish, y₅,
    by euclid_finish, x₅, by euclid_finish, ⟨bBM, mBM, by euclid_finish⟩,
    ⟨aAM, mAM, by euclid_finish⟩, by euclid_finish, hAM, by linarith⟩
  have q₃ := proposition_29 c m₃ a m₁ g g CM AM α α ⟨hg, hg, by euclid_finish, z₅,
    by euclid_finish, x₅, by euclid_finish, ⟨cCM, mCM, by euclid_finish⟩,
    ⟨aAM, mAM, by euclid_finish⟩, by euclid_finish, hAM, by linarith⟩
  have q₄ := proposition_29 d m₄ a m₁ g g DM AM α α ⟨hg, hg, by euclid_finish, w₅,
    by euclid_finish, x₅, by euclid_finish, ⟨dDM, mDM, by euclid_finish⟩,
    ⟨aAM, mAM, by euclid_finish⟩, by euclid_finish, hAM, by linarith⟩
  have q₅ := proposition_29 e m₅ a m₁ g g EM AM α α ⟨hg, hg, by euclid_finish, v₅,
    by euclid_finish, x₅, by euclid_finish, ⟨eEM, mEM, by euclid_finish⟩,
    ⟨aAM, mAM, by euclid_finish⟩, by euclid_finish, hAM, by linarith⟩
  have hD : DecagonSide α g a m₁ AM :=
    ⟨by euclid_finish, x₅, ⟨aAM, mAM, by euclid_finish⟩, hAM, by linarith⟩
  -- the square on the pentagon's side is those on the hexagon's and the decagon's
  -- [Prop. 13.10]
  have h10 := proposition_10 a b c d e g a m₁ AB BC CD DE EA AM α ⟨hg, hP, hI, hE, hD⟩
  -- the hexagon's side `m₁z` laid down straight on with the decagon's `am₁`: the whole
  -- is cut in extreme and mean ratio [Prop. 13.9]
  obtain ⟨w, wAM, hw⟩ := extend_point AM a m₁ ⟨aAM, mAM, by euclid_finish⟩
  obtain ⟨z, zAM, hzm, hz₁, hz₂⟩ := Elements.Book6.lay_on_ray m₁ w g a AM
    ⟨⟨mAM, wAM, by euclid_finish⟩, by euclid_finish⟩
  have hamz := between_on_ray a m₁ w z AM ⟨hw, aAM, mAM, zAM, hzm, hz₁⟩
  have h9 := proposition_9 a m₁ z g AM α ⟨hg, hD, hz₂, hamz⟩
  obtain ⟨⟨hb9, hp9⟩, -⟩ := h9
  have h17 := Elements.Book6.proposition_17 z a z m₁ m₁ a hp9
  obtain ⟨GA, gGA, aGA⟩ := line_from_points g a (by euclid_finish)
  obtain ⟨w', hw', hw''⟩ :=
    Elements.Book1.proposition_10 g a GA ⟨gGA, aGA, by euclid_finish⟩
  have hza : |(a─z)| = |(g─a)| + |(a─m₁)| := by
    have := between_if a m₁ z hamz
    rw [hz₂] at this
    linarith
  have hwg : |(g─w')| + |(g─w')| = |(g─a)| := by
    have := between_if g w' a hw'
    linarith
  refine ⟨a, b, c, d, e, m₁, m₂, m₃, m₄, m₅, z, w', AB, BC, CD, DE, EA, AM, α, hg, hP, hI,
    hE,
    by euclid_finish, x₅, y₅, z₅, w₅, v₅, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, hD, h10, ?_,
    hza, hwg⟩
  have := between_if z m₁ a hb9
  have q : |(z─m₁)| = |(m₁─z)| := segment_symmetric z m₁
  have q' : |(m₁─a)| = |(a─m₁)| := segment_symmetric m₁ a
  rw [q, hz₂, q'] at this
  rw [q, hz₂, q', ← this] at h17
  linarith

open Elements.Book11 Elements.Book12

/-- Two points raised to equal heights over `e`, `e'` of the plane, on one side, are as
far apart as `e`, `e'` [Props. 11.6, 1.33]. -/
theorem edge_level {π : Space.Plane} {e e' q q' : Space.Point} {t s : ℝ}
    (R : RightToPlane q e π) (R' : RightToPlane q' e' π) (hs : q.sameSide q' π)
    (hee : e ≠ e') (h₁ : Space.dist e q = t) (h₂ : Space.dist e' q' = t)
    (h : Space.dist e e' = s) : Space.dist q q' = s := by
  have := above_sq R R' hs hee
  rw [Space.dist_symm q e, Space.dist_symm q' e', h₁, h₂, h] at this
  have := Space.dist_nonneg q q'
  have : 0 ≤ s := h ▸ Space.dist_nonneg e e'
  nlinarith

/-- A point raised to the height `t` over `e`, and `m` of the plane at `d` from `e`: as
far apart as the sides of the hexagon and decagon make the pentagon's `s` [Prop. 1.47]. -/
theorem edge_slant {π : Space.Plane} {e m q : Space.Point} {t d s : ℝ}
    (R : RightToPlane q e π) (hm : m.onPlane π) (hme : m ≠ e)
    (h₁ : Space.dist m e = d) (h₂ : Space.dist e q = t) (hs : s * s = t * t + d * d)
    (hs₀ : 0 ≤ s) : Space.dist m q = s := by
  have := above_dist R hm hme
  rw [h₁, h₂] at this
  have := Space.dist_nonneg m q
  nlinarith

/-- A point raised to the height `h'` over `v`, and one to `t` over `e` on the same side:
`s` when the plane distance is `t`, and the excess of the heights `d`. -/
theorem edge_apex {π : Space.Plane} {v e z q : Space.Point} {t d s : ℝ}
    (Rz : RightToPlane z v π) (Rq : RightToPlane q e π) (hs : z.sameSide q π)
    (hve : v ≠ e) (h₁ : Space.dist v z = t + d) (h₂ : Space.dist e q = t)
    (h₃ : Space.dist v e = t) (hss : s * s = t * t + d * d) (hs₀ : 0 ≤ s) :
    Space.dist z q = s := by
  have := above_sq Rz Rq hs hve
  rw [Space.dist_symm z v, Space.dist_symm q e, h₁, h₂, h₃] at this
  have := Space.dist_nonneg z q
  nlinarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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

/-- Radii of one circle are equal (Def. 1.15). -/
theorem radius_eq : ∀ (g x y : Point) (α : Circle),
    g.isCentre α ∧ x.onCircle α ∧ y.onCircle α → |(g─x)| = |(g─y)| := by
  euclid_intros
  euclid_finish

set_option maxHeartbeats 16000000 in
/-- The icosahedron of 13.16 in a sphere with the diameter `ab`, as lengths: `t` the
radius of the circle `EFGHK` (`ab` cut at `c`, `ac` four times `cb`, `bd` at right angles
on the semicircle [Props. 6.9, 6.8]), `d` the decagon's side in it, `s` the pentagon's.
The pentagon `QRSTU` raised to the height `t` over `EFGHK`, `LMNOP` the middles of its
circumferences, `Z` raised over the centre `V` to the hexagon's and decagon's sides
together, `X` below it to the decagon's [Props. 11.12, 1.3]. -/
theorem icosa_figure : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ) (V : Space.Point) (t d : ℝ)
      (g p₁ p₂ p₃ p₄ p₅ m : Point) (L₁ L₂ L₃ L₄ L₅ M : Line) (α : Circle),
      Icosahedron v s ∧ Enclosed 12 v o r ∧ r + r = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 5 * (t * t) ∧ Space.dist a b = t + d + d ∧
      (∀ i, 6 ≤ i → i ≤ 10 → Space.dist V (v i) = t) ∧
      g.isCentre α ∧ pentagon p₁ p₂ p₃ p₄ p₅ L₁ L₂ L₃ L₄ L₅ ∧
      inscribedPentagon p₁ p₂ p₃ p₄ p₅ α ∧ equilateralPentagon p₁ p₂ p₃ p₄ p₅ ∧
      |(g─p₁)| = t ∧ |(p₁─p₂)| = s ∧ DecagonSide α g p₁ m M ∧ |(p₁─m)| = d := by
  intro a b hab
  obtain ⟨π, ha, hb, -⟩ := Space.plane_from_points a b a
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hab' : a' ≠ b' := fun h => hab (Space.over_unique π a' a b ⟨oa, h ▸ ob⟩)
  obtain ⟨AB, aAB, bAB⟩ := line_from_points a' b' hab'
  -- `ac` four times `cb`, the semicircle, `bd` [Props. 6.9, 6.8]
  obtain ⟨c', hc', h5⟩ := cut_part 5 (by decide) a' b' AB ⟨aAB, bAB, hab'⟩
  obtain ⟨d', -, -, -, hbd, -, -⟩ := semicircle_mean a' b' c' AB ⟨⟨aAB, bAB, hab'⟩, hc'⟩
  have hcb : 0 < |(c'─b')| := length_pos_of_ne c' b' (by euclid_finish)
  have hbd' : b' ≠ d' := fun h => by
    push_cast at h5
    rw [zero_segment_onlyif b' d' h, segment_symmetric b' c', ← h5] at hbd
    nlinarith
  -- the circle `EFGHK` about `b` with the radius `bd`, its pentagon and decagon
  obtain ⟨p₁, p₂, p₃, p₄, p₅, m₁, m₂, m₃, m₄, m₅, z, w, L₁, L₂, L₃, L₄, L₅, AM, α, hg, hP,
    hI, hE, hr, o₁, o₂, o₃, o₄, o₅, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, c₁, c₂, c₃, c₄,
    c₅,     hD, h10, h9, hz, hw⟩ := icosa_base b' d' hbd'
  obtain ⟨-, om₁, ⟨-, -, hpm⟩, -, -⟩ := id hD
  have hI' := hI
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := hI'
  have hE' := hE
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hE'
  -- the lengths `t`, `d`, `s`
  set t := |(b'─p₁)| with ht
  set dd := |(p₁─m₁)| with hdd
  set sp := |(p₁─p₂)| with hsp
  have rad : ∀ {x}, x.onCircle α → |(b'─x)| = t :=
    fun {x} hx => radius_eq b' x p₁ α ⟨hg, hx, i₁⟩
  have ht₀ : 0 < t := by rw [hr]; exact length_pos_of_ne b' d' hbd'
  have hd₀ : 0 < dd := length_pos_of_ne p₁ m₁ hpm
  have hs₀ : 0 < sp := by
    have : 0 ≤ sp := segment_gte_zero (p₁─p₂)
    nlinarith
  have hss : sp * sp = t * t + dd * dd := h10
  -- in space: the points of the plane, `b` the centre `V`
  have pd : ∀ {x y : Point} {X Y : Space.Point}, π.over x X → π.over y Y →
      Space.dist X Y = |(x─y)| := fun hx hy => Space.over_dist π _ _ _ _ ⟨hx, hy⟩
  have push : ∀ x : Point, ∃ X : Space.Point, π.over x X ∧ X.onPlane π := fun x => by
    obtain ⟨X, hX⟩ := Space.push_point x π
    exact ⟨X, hX, Space.over_on_plane π x X hX⟩
  obtain ⟨E₁, oE₁, pE₁⟩ := push p₁
  obtain ⟨E₂, oE₂, pE₂⟩ := push p₂
  obtain ⟨E₃, oE₃, pE₃⟩ := push p₃
  obtain ⟨E₄, oE₄, pE₄⟩ := push p₄
  obtain ⟨E₅, oE₅, pE₅⟩ := push p₅
  obtain ⟨N₁, oN₁, pN₁⟩ := push m₁
  obtain ⟨N₂, oN₂, pN₂⟩ := push m₂
  obtain ⟨N₃, oN₃, pN₃⟩ := push m₃
  obtain ⟨N₄, oN₄, pN₄⟩ := push m₄
  obtain ⟨N₅, oN₅, pN₅⟩ := push m₅
  obtain ⟨Zp, oZp, -⟩ := push z
  obtain ⟨Wp, oWp, -⟩ := push w
  have sy := segment_symmetric
  -- the sides of `EFGHK`, the halves, the chords of `LMNOP`, the radii
  have dE₁₂ : Space.dist E₁ E₂ = sp := pd oE₁ oE₂
  have dE₂₃ : Space.dist E₂ E₃ = sp := by rw [pd oE₂ oE₃, ← e₁]
  have dE₃₄ : Space.dist E₃ E₄ = sp := by rw [pd oE₃ oE₄, ← e₂, ← e₁]
  have dE₄₅ : Space.dist E₄ E₅ = sp := by rw [pd oE₄ oE₅, ← e₃, ← e₂, ← e₁]
  have dE₅₁ : Space.dist E₅ E₁ = sp := by rw [pd oE₅ oE₁, ← e₄, ← e₃, ← e₂, ← e₁]
  have n₁₁ : Space.dist N₁ E₁ = dd := by rw [pd oN₁ oE₁, sy]
  have n₁₂ : Space.dist N₁ E₂ = dd := by rw [pd oN₁ oE₂, k₁]
  have n₂₂ : Space.dist N₂ E₂ = dd := by rw [pd oN₂ oE₂, sy, k₂]
  have n₂₃ : Space.dist N₂ E₃ = dd := by rw [pd oN₂ oE₃, k₃]
  have n₃₃ : Space.dist N₃ E₃ = dd := by rw [pd oN₃ oE₃, sy, k₄]
  have n₃₄ : Space.dist N₃ E₄ = dd := by rw [pd oN₃ oE₄, k₅]
  have n₄₄ : Space.dist N₄ E₄ = dd := by rw [pd oN₄ oE₄, sy, k₆]
  have n₄₅ : Space.dist N₄ E₅ = dd := by rw [pd oN₄ oE₅, k₇]
  have n₅₅ : Space.dist N₅ E₅ = dd := by rw [pd oN₅ oE₅, sy, k₈]
  have n₅₁ : Space.dist N₅ E₁ = dd := by rw [pd oN₅ oE₁, k₉]
  have dN₁₂ : Space.dist N₁ N₂ = sp := by rw [pd oN₁ oN₂, c₁]
  have dN₂₃ : Space.dist N₂ N₃ = sp := by rw [pd oN₂ oN₃, c₂]
  have dN₃₄ : Space.dist N₃ N₄ = sp := by rw [pd oN₃ oN₄, c₃]
  have dN₄₅ : Space.dist N₄ N₅ = sp := by rw [pd oN₄ oN₅, c₄]
  have dN₅₁ : Space.dist N₅ N₁ = sp := by rw [pd oN₅ oN₁, c₅]
  have rE₁ : Space.dist b E₁ = t := by rw [pd ob oE₁]
  have rE₂ : Space.dist b E₂ = t := by rw [pd ob oE₂, rad i₂]
  have rE₃ : Space.dist b E₃ = t := by rw [pd ob oE₃, rad i₃]
  have rE₄ : Space.dist b E₄ = t := by rw [pd ob oE₄, rad i₄]
  have rE₅ : Space.dist b E₅ = t := by rw [pd ob oE₅, rad i₅]
  have rN₁ : Space.dist N₁ b = t := by rw [pd oN₁ ob, sy, rad o₁]
  have rN₂ : Space.dist N₂ b = t := by rw [pd oN₂ ob, sy, rad o₂]
  have rN₃ : Space.dist N₃ b = t := by rw [pd oN₃ ob, sy, rad o₃]
  have rN₄ : Space.dist N₄ b = t := by rw [pd oN₄ ob, sy, rad o₄]
  have rN₅ : Space.dist N₅ b = t := by rw [pd oN₅ ob, sy, rad o₅]
  -- `QRSTU` raised over `EFGHK` to the radius, on the side of `p` [Props. 11.12, 1.3]
  obtain ⟨pp, hpp⟩ := Space.point_off_plane π
  have nb₁ : b ≠ E₁ := ne_of_dist rE₁ ht₀
  obtain ⟨Q₁, R₁, S₁, q₁⟩ := raise E₁ b E₁ pp π ⟨pE₁, hpp, nb₁⟩
  obtain ⟨Q₂, R₂, S₂, q₂⟩ := raise E₂ b E₁ pp π ⟨pE₂, hpp, nb₁⟩
  obtain ⟨Q₃, R₃, S₃, q₃⟩ := raise E₃ b E₁ pp π ⟨pE₃, hpp, nb₁⟩
  obtain ⟨Q₄, R₄, S₄, q₄⟩ := raise E₄ b E₁ pp π ⟨pE₄, hpp, nb₁⟩
  obtain ⟨Q₅, R₅, S₅, q₅⟩ := raise E₅ b E₁ pp π ⟨pE₅, hpp, nb₁⟩
  rw [rE₁] at q₁ q₂ q₃ q₄ q₅
  -- `Z` over the centre at the hexagon's and decagon's sides together
  have hzt : |(p₁─z)| = t + dd := hz
  have nE₁Z : E₁ ≠ Zp := ne_of_dist (by rw [pd oE₁ oZp, hzt]) (by linarith)
  obtain ⟨Z, RZ, SZ, hZ⟩ := raise b E₁ Zp pp π ⟨hb, hpp, nE₁Z⟩
  rw [pd oE₁ oZp, hzt] at hZ
  have hZb : Z ≠ b := fun h => RZ.2.1 (h ▸ hb)
  obtain ⟨BZ, bBZ, ZBZ⟩ := Space.line_from_points b Z (Ne.symm hZb)
  -- the centre `o` of the sphere, at half the radius over `V`
  have hbw : b ≠ Wp := ne_of_dist (by rw [pd ob oWp]) (by
    show 0 < |(b'─w)|
    linarith)
  obtain ⟨o, oBZ, hob, hno, hdo⟩ := lay_space b Z b Wp BZ ⟨bBZ, ZBZ, Ne.symm hZb, hbw⟩
  rw [pd ob oWp] at hdo
  have Ro := RightToPlane.of_on_line Z b o BZ π ⟨RZ, ZBZ, bBZ, oBZ, hob⟩
  have So : o.sameSide pp π := Space.same_side_trans o Z pp π
    ⟨same_side_on_ray o b Z BZ π ⟨hb, RZ.2.1, bBZ, ZBZ, oBZ, hob, hno⟩, SZ⟩
  -- `X` below `V` at the decagon's side
  obtain ⟨y, yBZ, hy⟩ := extend_space Z b BZ ⟨ZBZ, bBZ, hZb⟩
  have hyb : y ≠ b := (Space.between_symm _ _ _ hy).2.2.2.1.symm
  have nE₁N₁ : E₁ ≠ N₁ := ne_of_dist (by rw [pd oE₁ oN₁]) hd₀
  obtain ⟨X, XBZ, hXb, hnX, hdX⟩ := lay_space b y E₁ N₁ BZ ⟨bBZ, yBZ, Ne.symm hyb, nE₁N₁⟩
  rw [pd oE₁ oN₁] at hdX
  have RX := RightToPlane.of_on_line Z b X BZ π ⟨RZ, ZBZ, bBZ, XBZ, hXb⟩
  have hoX := between_rays Z b y o X BZ ⟨ZBZ, bBZ, yBZ, oBZ, XBZ, hy, hob, hXb, hno, hnX⟩
  have hoZ := between_of_lt b o Z BZ ⟨bBZ, oBZ, ZBZ, hob, hZb, hno, by
    rw [hdo, hZ]; linarith⟩
  have doZ : Space.dist o Z = t / 2 + dd := by
    have := Elements.Book12.dist_between b o Z hoZ
    linarith
  have doX : Space.dist o X = t / 2 + dd := by
    have := Elements.Book12.dist_between o b X hoX
    rw [Space.dist_symm o b] at this
    linarith
  -- the sides of the twenty triangles [Props. 11.6, 1.33, 1.47, 13.10]
  have hs₀' : 0 ≤ sp := le_of_lt hs₀
  have ss : ∀ {x y : Space.Point}, x.sameSide pp π → y.sameSide pp π → x.sameSide y π :=
    fun hx hy => Space.same_side_trans _ pp _ π ⟨hx, Space.same_side_symm _ _ π hy⟩
  have ne : ∀ {x y : Space.Point} {l : ℝ}, Space.dist x y = l → 0 < l → x ≠ y :=
    fun h hl => ne_of_dist h hl
  have L₁₂ := edge_level R₁ R₂ (ss S₁ S₂) (ne dE₁₂ hs₀) q₁ q₂ dE₁₂
  have L₂₃ := edge_level R₂ R₃ (ss S₂ S₃) (ne dE₂₃ hs₀) q₂ q₃ dE₂₃
  have L₃₄ := edge_level R₃ R₄ (ss S₃ S₄) (ne dE₃₄ hs₀) q₃ q₄ dE₃₄
  have L₄₅ := edge_level R₄ R₅ (ss S₄ S₅) (ne dE₄₅ hs₀) q₄ q₅ dE₄₅
  have L₅₁ := edge_level R₅ R₁ (ss S₅ S₁) (ne dE₅₁ hs₀) q₅ q₁ dE₅₁
  have sl : ∀ {N E Q : Space.Point}, RightToPlane Q E π → N.onPlane π →
      Space.dist N E = dd → Space.dist E Q = t → Space.dist N Q = sp :=
    fun R hN hd hq => edge_slant R hN (ne hd hd₀) hd hq hss hs₀'
  have A₁ := edge_apex RZ R₁ (ss SZ S₁) (ne rE₁ ht₀) hZ q₁ rE₁ hss hs₀'
  have A₂ := edge_apex RZ R₂ (ss SZ S₂) (ne rE₂ ht₀) hZ q₂ rE₂ hss hs₀'
  have A₃ := edge_apex RZ R₃ (ss SZ S₃) (ne rE₃ ht₀) hZ q₃ rE₃ hss hs₀'
  have A₄ := edge_apex RZ R₄ (ss SZ S₄) (ne rE₄ ht₀) hZ q₄ rE₄ hss hs₀'
  have A₅ := edge_apex RZ R₅ (ss SZ S₅) (ne rE₅ ht₀) hZ q₅ rE₅ hss hs₀'
  have hss' : sp * sp = dd * dd + t * t := by linarith
  have xn : ∀ {N : Space.Point}, N.onPlane π → Space.dist N b = t → Space.dist N X = sp :=
    fun hN hr => edge_slant RX hN (ne hr ht₀) hr hdX hss' hs₀'
  have ds := Space.dist_symm
  let v : ℕ → Space.Point := fun n => match n with
    | 0 => Z | 1 => Q₁ | 2 => Q₂ | 3 => Q₃ | 4 => Q₄ | 5 => Q₅
    | 6 => N₁ | 7 => N₂ | 8 => N₃ | 9 => N₄ | 10 => N₅ | _ => X
  have pl : ∀ x y z : Space.Point, ∃ σ : Space.Plane, x.onPlane σ ∧ y.onPlane σ ∧
      z.onPlane σ := Space.plane_from_points
  have hIco : Icosahedron v sp := by
    refine ⟨hs₀, fun F hF => ?_⟩
    simp only [icosahedronFaces, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pl _ _ _, A₁, L₁₂, by rw [ds]; exact A₂⟩
    · exact ⟨pl _ _ _, A₂, L₂₃, by rw [ds]; exact A₃⟩
    · exact ⟨pl _ _ _, A₃, L₃₄, by rw [ds]; exact A₄⟩
    · exact ⟨pl _ _ _, A₄, L₄₅, by rw [ds]; exact A₅⟩
    · exact ⟨pl _ _ _, A₅, L₅₁, by rw [ds]; exact A₁⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₁ pN₁ n₁₁ q₁, sl R₂ pN₁ n₁₂ q₂,
        by rw [ds]; exact L₁₂⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₂ pN₂ n₂₂ q₂, sl R₃ pN₂ n₂₃ q₃,
        by rw [ds]; exact L₂₃⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₃ pN₃ n₃₃ q₃, sl R₄ pN₃ n₃₄ q₄,
        by rw [ds]; exact L₃₄⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₄ pN₄ n₄₄ q₄, sl R₅ pN₄ n₄₅ q₅,
        by rw [ds]; exact L₄₅⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₅ pN₅ n₅₅ q₅, sl R₁ pN₅ n₅₁ q₁,
        by rw [ds]; exact L₅₁⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact sl R₁ pN₁ n₁₁ q₁, by rw [ds]; exact dN₅₁,
        sl R₁ pN₅ n₅₁ q₁⟩
    · exact ⟨pl _ _ _, sl R₂ pN₁ n₁₂ q₂, by rw [ds]; exact sl R₂ pN₂ n₂₂ q₂,
        by rw [ds]; exact dN₁₂⟩
    · exact ⟨pl _ _ _, sl R₃ pN₂ n₂₃ q₃, by rw [ds]; exact sl R₃ pN₃ n₃₃ q₃,
        by rw [ds]; exact dN₂₃⟩
    · exact ⟨pl _ _ _, sl R₄ pN₃ n₃₄ q₄, by rw [ds]; exact sl R₄ pN₄ n₄₄ q₄,
        by rw [ds]; exact dN₃₄⟩
    · exact ⟨pl _ _ _, sl R₅ pN₄ n₄₅ q₅, by rw [ds]; exact sl R₅ pN₅ n₅₅ q₅,
        by rw [ds]; exact dN₄₅⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact xn pN₁ rN₁, dN₁₂, xn pN₂ rN₂⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact xn pN₂ rN₂, dN₂₃, xn pN₃ rN₃⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact xn pN₃ rN₃, dN₃₄, xn pN₄ rN₄⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact xn pN₄ rN₄, dN₄₅, xn pN₅ rN₅⟩
    · exact ⟨pl _ _ _, by rw [ds]; exact xn pN₅ rN₅, dN₅₁, xn pN₁ rN₁⟩
  -- every corner is at `t / 2 + d` from `o`: the square on it is those on the radius and
  -- its half, by 13.9's ratio [Props. 13.3, 1.47]
  set r := t / 2 + dd with hrr
  have hr₀ : 0 ≤ r := by rw [hrr]; linarith
  have rsq : r * r = t * t + (t / 2) * (t / 2) := by
    rw [hrr]; linear_combination (-1 : ℝ) * h9
  have toR : ∀ {x : ℝ}, 0 ≤ x → x * x = t * t + (t / 2) * (t / 2) → x = r :=
    fun {x} hx h => by
      rcases mul_self_eq_mul_self_iff.mp (h.trans rsq.symm) with h' | h'
      · exact h'
      · linarith
  have hw2 : |(b'─w)| = t / 2 := by linarith
  rw [hw2] at hdo
  have oQ : ∀ {E Q : Space.Point}, RightToPlane Q E π → Q.sameSide pp π →
      Space.dist b E = t → Space.dist E Q = t → Space.dist o Q = r :=
    fun {E Q} R S hE hQ => by
    have := above_sq Ro R (ss So S) (ne hE ht₀)
    rw [ds o b, ds Q E, hdo, hQ, hE] at this
    exact toR (Space.dist_nonneg _ _) (by rw [this]; ring)
  have oN : ∀ {N : Space.Point}, N.onPlane π → Space.dist N b = t → Space.dist o N = r :=
    fun {N} hN hr => by
      have := above_dist Ro hN (ne hr ht₀)
      rw [hr, hdo] at this
      rw [ds]
      exact toR (Space.dist_nonneg _ _) this
  have hEnc : Enclosed 12 v o r := fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact doZ
    · exact oQ R₁ S₁ rE₁ q₁
    · exact oQ R₂ S₂ rE₂ q₂
    · exact oQ R₃ S₃ rE₃ q₃
    · exact oQ R₄ S₄ rE₄ q₄
    · exact oQ R₅ S₅ rE₅ q₅
    · exact oN pN₁ rN₁
    · exact oN pN₂ rN₂
    · exact oN pN₃ rN₃
    · exact oN pN₄ rN₄
    · exact oN pN₅ rN₅
    · exact doX
  -- the diameter: the square on `ab` is five times that on `bd` [Props. 6.8, Def. 5.9],
  -- and so is the square on `zx`, the hexagon's side and two decagon's [Prop. 13.3]
  have hab5 : Space.dist a b * Space.dist a b = 5 * (t * t) := by
    rw [pd oa ob, hr, hbd, sy b' c']
    push_cast at h5
    rw [← h5]
    ring
  have habd : Space.dist a b = t + dd + dd := by
    have h' : Space.dist a b * Space.dist a b = (t + dd + dd) * (t + dd + dd) := by
      rw [hab5]; linear_combination (4 : ℝ) * h9
    rcases mul_self_eq_mul_self_iff.mp h' with h'' | h''
    · exact h''
    · have := Space.dist_nonneg a b
      linarith
  refine ⟨v, sp, o, r, b, t, dd, b', p₁, p₂, p₃, p₄, p₅, m₁, L₁, L₂, L₃, L₄, L₅, AM, α,
    hIco, hEnc, by rw [habd, hrr]; ring, hab5, habd, fun i h₁ h₂ => ?_, hg, hP, hI, hE,
    rfl, rfl, hD, rfl⟩
  rcases (by omega : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl
  · rw [ds]; exact rN₁
  · rw [ds]; exact rN₂
  · rw [ds]; exact rN₃
  · rw [ds]; exact rN₄
  · rw [ds]; exact rN₅

end Elements.Book13

namespace Elements.Book13

open Elements.Book5 Elements.Book10

set_option maxHeartbeats 4000000 in
/-- To construct an icosahedron, enclose it in a sphere with the given rational diameter
`ab`, and show that its side is minor (`icosa_figure`). The square on the diameter is five
times that on the radius of the circle `EFGHK`: the radius is rational [Prop. 10.6, Def.
10.4], and so its diameter; the side of the pentagon in it is minor [Prop. 13.11], and
that is the side of the icosahedron. -/
theorem proposition_16 : ∀ (ρ : Length) (a b : Space.Point) (hab : 0 < Space.dist a b),
    Rational ρ ⟨_, hab⟩ →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (hs : 0 < s) (o : Space.Point) (r : ℝ),
      Icosahedron v s ∧ Enclosed 12 v o r ∧ r + r = Space.dist a b ∧ Minor ρ ⟨s, hs⟩ := by
  intro ρ a b hab hρ
  have hab' : a ≠ b := fun h => by rw [h, Space.dist_self] at hab; exact lt_irrefl _ hab
  obtain ⟨v, s, o, r, V, t, d, g, p₁, p₂, p₃, p₄, p₅, m, L₁, L₂, L₃, L₄, L₅, M, α, hI, hE,
    hr, h5, -, -, hg, hP, hIn, hEq, ht, hs, -, -⟩ := icosa_figure a b hab'
  have hs₀ : 0 < s := hI.1
  have ht₀ : 0 < t := by
    rw [← ht]
    exact length_pos_of_ne g p₁ (by euclid_finish)
  -- the radius is rational: its square is the fifth part of the diameter's
  set D : Length := ⟨_, hab⟩
  set T : Length := ⟨t, ht₀⟩
  have hsq : sq D = (5 : ℕ+) • sq T := Model.ext (by
    rw [Model.val_mult]
    show Space.dist a b * Space.dist a b = _ * (t * t)
    rw [h5]; push_cast; ring)
  have hT : Rational ρ T := Rational.of_sq (RationalArea.of_comm hρ.sq_rational
    (Commensurable.of_measures ⟨5, hsq⟩))
  -- and its diameter
  have hd : 0 < |(g─p₁)| + |(g─p₁)| := by rw [ht]; linarith
  set D₂ : Length := ⟨|(g─p₁)| + |(g─p₁)|, hd⟩ with hD₂
  have h2 : D₂ = (2 : ℕ+) • T := Model.ext (by
    rw [Model.val_mult]
    show |(g─p₁)| + |(g─p₁)| = _ * t
    rw [ht]; push_cast; ring)
  have hD : Rational ρ D₂ :=
    Rational.of_comm hT (Commensurable.of_measures ⟨2, h2⟩).symm
  -- the side of the pentagon is minor [Prop. 13.11]
  have hp₁₂ : p₁ ≠ p₂ := by euclid_finish
  have hm := proposition_11 ρ p₁ p₂ p₃ p₄ p₅ g L₁ L₂ L₃ L₄ L₅ α hp₁₂ hd
    ⟨hg, hP, hIn, hEq⟩ hD
  have : Length.of p₁ p₂ hp₁₂ = ⟨s, hs₀⟩ := Subtype.ext hs
  exact ⟨v, s, hs₀, o, r, hI, hE, hr, this ▸ hm⟩

/-- The corollary of 13.16: the square on the diameter of the sphere is five times the
square on the radius `t` of the circle from which the icosahedron is described (the
pentagon `LMNOP`, at `t` from the centre `V`), and the diameter is the hexagon's side and
two decagon's sides `pq` in that circle. -/
theorem proposition_16_corollary : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ) (V : Space.Point) (t : ℝ)
      (g p q : Point) (PQ : Line) (α : Circle),
      Icosahedron v s ∧ Enclosed 12 v o r ∧ r + r = Space.dist a b ∧
      (∀ i, 6 ≤ i → i ≤ 10 → Space.dist V (v i) = t) ∧ g.isCentre α ∧ |(g─p)| = t ∧
      DecagonSide α g p q PQ ∧ Space.dist a b * Space.dist a b = 5 * (t * t) ∧
      Space.dist a b = t + |(p─q)| + |(p─q)| := by
  intro a b hab
  obtain ⟨v, s, o, r, V, t, d, g, p₁, -, -, -, -, m, -, -, -, -, -, M, α, hI, hE, hr, h5,
    hd, hV, hg, -, -, -, ht, -, hD, hpm⟩ := icosa_figure a b hab
  exact ⟨v, s, o, r, V, t, g, p₁, m, M, α, hI, hE, hr, hV, hg, ht, hD, h5,
    by rw [hpm]; exact hd⟩

end Elements.Book13
