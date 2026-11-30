import Elements.Book13.Prop12
import Elements.Book13.Prop15

namespace Elements.Book13

open Elements.Book1 Elements.Book11 Elements.Book12

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- An equilateral triangle inscribed in a circle [Prop. 4.2]: equiangular to the
equilateral triangle of 1.1, so equilateral [Props. 1.5, 1.6]. -/
theorem inscribed_equilateral : ∀ (o d : Point) (α : Circle), o.isCentre α ∧
    d.onCircle α → ∃ e f g : Point, inscribedTriangle e f g α ∧ e ≠ f ∧
      |(e─f)| = |(f─g)| ∧ |(f─g)| = |(g─e)| := by
  euclid_intros
  euclid_apply line_from_points o d as OD
  euclid_apply proposition_1 o d OD as z
  euclid_apply line_from_points z o as ZO
  euclid_apply line_from_points z d as ZD
  euclid_apply proposition_5' z o d ZO OD ZD
  euclid_apply proposition_5' o d z OD ZD ZO
  euclid_apply Elements.Book4.proposition_2 o d z o OD ZD ZO α as (e, f, g, EF, FG, GE)
  euclid_apply proposition_6 e f g EF FG GE
  euclid_apply proposition_6 f g e FG GE EF
  use e, f, g
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 8000000 in
/-- To construct a pyramid, enclose it in a sphere with the given diameter `ab`, and show
that the square on the diameter is one and a half times the square on the side. `ab` cut
at `c`, `ac` double `cb` [Prop. 6.9], the semicircle on `ab`, `cd` at right angles
(`semicircle_mean`); the equilateral triangle `efg` in the circle with the radius `dc`
[Prop. 4.2], here about `c` itself, and `ck` equal to `ac` at right angles to its plane
[Prop. 11.12]. The sides `ke`, `kf`, `kg` are `da`, and so is `ef` [Props. 1.4, 13.12].
Euclid's `hl`, equal to `cb`, makes the semicircle on `kl` pass through `e`, `f`, `g`
[Props. 6.8, 3.31]; here its centre `o`, on `ck` at half of `cb` from `c`, is at `kl`'s
half from each corner [Prop. 1.47]. -/
theorem proposition_13 : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ), RegularPyramid v s ∧
      Enclosed 4 v o r ∧ r + r = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 3 / 2 * (s * s) := by
  intro a b hab
  obtain ⟨π, ha, hb, -⟩ := Space.plane_from_points a b a
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hab' : a' ≠ b' := fun h => hab (Space.over_unique π a' a b ⟨oa, h ▸ ob⟩)
  obtain ⟨AB, aAB, bAB⟩ := line_from_points a' b' hab'
  -- `ac` double `cb`, the semicircle, `cd` at right angles
  obtain ⟨c', hc', h3⟩ := cut_part 3 (by decide) a' b' AB ⟨aAB, bAB, hab'⟩
  obtain ⟨d', -, -, -, -, -, hcd⟩ := semicircle_mean a' b' c' AB ⟨⟨aAB, bAB, hab'⟩, hc'⟩
  -- the equilateral triangle `efg` in the circle about `c` with the radius `cd`
  -- [Prop. 4.2], and the square on `ef` three times that on `ce` [Prop. 13.12]
  have hcd' : c' ≠ d' := fun h => by
    rw [zero_segment_onlyif c' d' h] at hcd
    have := mul_pos (length_pos_of_ne a' c' (by euclid_finish))
      (length_pos_of_ne c' b' (by euclid_finish))
    linarith
  obtain ⟨γ, hγc, hγd⟩ := circle_from_points c' d' hcd'
  obtain ⟨e', f', g', hI, hef, h₁, h₂⟩ := inscribed_equilateral c' d' γ ⟨hγc, hγd⟩
  have h12 := proposition_12 e' f' g' c' γ ⟨hγc, hI, hef, h₁, h₂⟩
  have te : |(c'─e')| = |(c'─d')| := by euclid_finish
  have tf : |(c'─f')| = |(c'─d')| := by euclid_finish
  have tg : |(c'─g')| = |(c'─d')| := by euclid_finish
  -- the half `cm` of `cb` [Prop. 1.10]
  obtain ⟨m', hm', hm''⟩ := proposition_10 c' b' AB (by euclid_finish)
  -- in space: `ck` equal to `ac` at right angles to the plane [Props. 11.12, 1.3], and
  -- `co` on it equal to `cm`
  obtain ⟨c, oc⟩ := Space.push_point c' π
  obtain ⟨e, oe⟩ := Space.push_point e' π
  obtain ⟨f, of⟩ := Space.push_point f' π
  obtain ⟨g, og⟩ := Space.push_point g' π
  obtain ⟨m, om⟩ := Space.push_point m' π
  have hc := Space.over_on_plane π c' c oc
  have he := Space.over_on_plane π e' e oe
  have hf := Space.over_on_plane π f' f of
  have hg := Space.over_on_plane π g' g og
  -- the lengths in the plane, `cb` taken as `u`
  have hu : 0 < |(c'─b')| := length_pos_of_ne c' b' (by euclid_finish)
  have hA : |(a'─c')| = 2 * |(c'─b')| := by
    have := between_if a' c' b' hc'
    push_cast at h3
    linarith
  have hT : |(c'─d')| * |(c'─d')| = 2 * (|(c'─b')| * |(c'─b')|) := by rw [hcd, hA]; ring
  have hM : |(c'─m')| + |(c'─m')| = |(c'─b')| := by
    have := between_if c' m' b' hm'
    linarith
  have hT₀ : 0 < |(c'─d')| := length_pos_of_ne c' d' hcd'
  obtain ⟨p, hp⟩ := Space.point_off_plane π
  obtain ⟨x, R, -⟩ := perp_on_side c p π ⟨hc, hp⟩
  have hxc : x ≠ c := fun e => R.2.1 (e ▸ hc)
  obtain ⟨CX, cX, xX⟩ := Space.line_from_points c x (Ne.symm hxc)
  have hac : a ≠ c := fun h => by
    have : a' = c' := Space.over_inj π a' c' a ⟨oa, h ▸ oc⟩
    rw [this, zero_segment_onlyif c' c' rfl] at hA
    linarith
  obtain ⟨k, kX, hkc, -, hk⟩ := lay_space c x a c CX ⟨cX, xX, Ne.symm hxc, hac⟩
  have hcm : c ≠ m := fun h => by
    have : c' = m' := Space.over_inj π c' m' c ⟨oc, h ▸ om⟩
    rw [zero_segment_onlyif c' m' this] at hM
    linarith
  obtain ⟨o, oX, hoc, hno, ho⟩ := lay_space c k c m CX ⟨cX, kX, Ne.symm hkc, hcm⟩
  have Rk := RightToPlane.of_on_line x c k CX π ⟨R, xX, cX, kX, hkc⟩
  have Ro := RightToPlane.of_on_line x c o CX π ⟨R, xX, cX, oX, hoc⟩
  -- the distances in space
  have dk : Space.dist c k = 2 * |(c'─b')| := by
    rw [hk, Space.over_dist π a' c' a c ⟨oa, oc⟩, hA]
  have do' : Space.dist c o + Space.dist c o = |(c'─b')| := by
    rw [ho, Space.over_dist π c' m' c m ⟨oc, om⟩, hM]
  have de : Space.dist c e = |(c'─d')| := by rw [Space.over_dist π c' e' c e ⟨oc, oe⟩, te]
  have df : Space.dist c f = |(c'─d')| := by rw [Space.over_dist π c' f' c f ⟨oc, of⟩, tf]
  have dg : Space.dist c g = |(c'─d')| := by rw [Space.over_dist π c' g' c g ⟨oc, og⟩, tg]
  have nec : e ≠ c := fun h => by rw [h, Space.dist_self] at de; linarith
  have nfc : f ≠ c := fun h => by rw [h, Space.dist_self] at df; linarith
  have ngc : g ≠ c := fun h => by rw [h, Space.dist_self] at dg; linarith
  set sd := Space.dist e f with hsd
  have hs : sd * sd = 6 * (|(c'─b')| * |(c'─b')|) := by
    rw [hsd, Space.over_dist π e' f' e f ⟨oe, of⟩, h12, te]
    linarith
  have hs₀ : 0 ≤ sd := Space.dist_nonneg e f
  have fg : Space.dist f g = sd := by
    rw [hsd, Space.over_dist π f' g' f g ⟨of, og⟩, Space.over_dist π e' f' e f ⟨oe, of⟩,
      h₁]
  have ge : Space.dist g e = sd := by
    rw [hsd, Space.over_dist π g' e' g e ⟨og, oe⟩, Space.over_dist π e' f' e f ⟨oe, of⟩,
      h₁, h₂]
  -- `ke`, `kf`, `kg` are equal to `ef` [Prop. 1.47]
  have toK : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.dist c q = |(c'─d')| →
      Space.dist k q = sd := fun {q} hq hqc hd => by
    have := right_sq c k q ⟨hkc, hqc, Rk.2.2 _ hq hqc⟩
    rw [Space.dist_symm k c, dk, hd] at this
    exact sq_inj (Space.dist_nonneg k q) hs₀ (by linarith)
  -- the centre `o`, between `c` and `k`, at half of `kl` from each corner
  have hbo : Space.between c o k := between_of_lt c o k CX ⟨cX, oX, kX, hoc, hkc, hno,
    by rw [dk]; linarith⟩
  have dok : Space.dist o k = 3 / 2 * |(c'─b')| := by
    have := Elements.Book12.dist_between c o k hbo
    linarith
  have toO : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.dist c q = |(c'─d')| →
      Space.dist o q = 3 / 2 * |(c'─b')| := fun {q} hq hqc hd => by
    have := right_sq c o q ⟨hoc, hqc, Ro.2.2 _ hq hqc⟩
    rw [Space.dist_symm o c, hd, (by linarith : Space.dist c o = |(c'─b')| / 2)] at this
    exact sq_inj (Space.dist_nonneg o q) (by linarith) (by linarith)
  let v : ℕ → Space.Point := fun n => match n with | 0 => e | 1 => f | 2 => g | _ => k
  have pl : ∀ x y z : Space.Point, ∃ σ : Space.Plane, x.onPlane σ ∧ y.onPlane σ ∧
      z.onPlane σ := Space.plane_from_points
  have hkv : ∀ {q}, Space.dist k q = sd → Space.dist q k = sd := fun h => by
    rw [Space.dist_symm]; exact h
  refine ⟨v, sd, o, 3 / 2 * |(c'─b')|, ⟨pos_of_sq hs₀ hs (by linarith [mul_pos hu hu]), fun F hF => ?_⟩, fun i hi => ?_, ?_,
    ?_⟩
  · simp only [pyramidFaces, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · exact ⟨pl _ _ _, rfl, fg, ge⟩
    · exact ⟨pl _ _ _, rfl, hkv (toK hf nfc df), toK he nec de⟩
    · exact ⟨pl _ _ _, fg, hkv (toK hg ngc dg), toK hf nfc df⟩
    · exact ⟨pl _ _ _, ge, hkv (toK he nec de), toK hg ngc dg⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact toO he nec de
    · exact toO hf nfc df
    · exact toO hg ngc dg
    · exact dok
  · rw [Space.over_dist π a' b' a b ⟨oa, ob⟩]
    push_cast at h3
    linarith
  · rw [Space.over_dist π a' b' a b ⟨oa, ob⟩, hs]
    push_cast at h3
    rw [← h3]
    ring

end Elements.Book13
