import Elements.Book13.Prop15

namespace Elements.Book13

open Elements.Book1 Elements.Book11 Elements.Book12

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The middle `c` of `ab` [Prop. 1.10], and `f`, `h` on the straight line at right angles
to `ab` at `c` [Prop. 1.11], on either side, each equal to `cb` [Prop. 1.3]: `f` is
Euclid's `D` on the semicircle on `ab`. -/
theorem cross : ∀ (a b : Point) (AB : Line), distinctPointsOnLine a b AB →
    ∃ c f h : Point, between a c b ∧ |(a─c)| = |(c─b)| ∧ between f c h ∧
      |(c─f)| = |(c─b)| ∧ |(c─h)| = |(c─b)| ∧ ∠ a:c:f = ∟ ∧ ∠ f:c:b = ∟ ∧
      ∠ b:c:h = ∟ ∧ ∠ h:c:a = ∟ := by
  euclid_intros
  euclid_apply proposition_10 a b AB as c
  euclid_apply proposition_11 a b c AB as x
  euclid_apply line_from_points c x as CX
  euclid_apply Elements.Book6.lay_on_ray c x c b CX as f
  euclid_apply extend_point CX f c as y
  euclid_apply Elements.Book6.lay_on_ray c y c b CX as h
  euclid_apply proposition_13 x c a b CX AB
  euclid_apply proposition_13 a c f h AB CX
  euclid_apply proposition_13 b c f h AB CX
  use c, f, h
  euclid_finish

/-- Two sides `cp`, `cq` equal to `t` at right angles make the base `pq`, whose square is
twice that on `t`, equal to any other such base `s` [Prop. 1.47]. -/
theorem base_eq {c p q : Space.Point} {t s : ℝ} (hp : p ≠ c) (hq : q ≠ c)
    (hR : Space.angle p c q = ∟) (h₁ : Space.dist c p = t) (h₂ : Space.dist c q = t)
    (hs : s * s = t * t + t * t) (hs' : 0 ≤ s) : Space.dist p q = s := by
  have h := right_sq c p q ⟨hp, hq, hR⟩
  rw [Space.dist_symm p c, h₁, h₂, ← hs] at h
  exact sq_inj (Space.dist_nonneg p q) hs' h

set_option maxHeartbeats 4000000 in
/-- To construct an octahedron, enclose it in a sphere with the given diameter `ab`, and
show that the square on the diameter is double the square on the side. Euclid lays out
the square `efgh` with the side `db`, and `kl`, `km` at right angles to its plane at its
centre `k`, each equal to `ke`; here the square is `adbd'` itself, its centre the middle
`c` of `ab`, `d`, `d'` on the perpendicular at `c` with `cd`, `cd'` equal to `cb`
(`cross`), and `cl`, `cm` at right angles to the plane [Prop. 11.12]. Each side subtends
a right angle at `c` between lines equal to `cb`, so the sides are equal [Prop. 1.47],
and the six corners are at `cb` from `c`, the sphere's centre. -/
theorem proposition_14 : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ), Octahedron v s ∧
      Enclosed 6 v o r ∧ r + r = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 2 * (s * s) := by
  intro a b hab
  obtain ⟨π, ha, hb, -⟩ := Space.plane_from_points a b a
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hab' : a' ≠ b' := fun h => hab (Space.over_unique π a' a b ⟨oa, h ▸ ob⟩)
  obtain ⟨AB, aAB, bAB⟩ := line_from_points a' b' hab'
  obtain ⟨c', f', h', w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉⟩ :=
    cross a' b' AB ⟨aAB, bAB, hab'⟩
  obtain ⟨c, oc⟩ := Space.push_point c' π
  obtain ⟨f, of⟩ := Space.push_point f' π
  obtain ⟨h, oh⟩ := Space.push_point h' π
  have hc := Space.over_on_plane π c' c oc
  have hf := Space.over_on_plane π f' f of
  have hh := Space.over_on_plane π h' h oh
  -- the lines from `c` are equal to `cb`, and at right angles in the plane
  set t := Space.dist c b with ht
  have tb : Space.dist c b = |(c'─b')| := Space.over_dist π c' b' c b ⟨oc, ob⟩
  have ta : Space.dist c a = t := by
    rw [ht, tb, Space.over_dist π c' a' c a ⟨oc, oa⟩, segment_symmetric c' a', w₂]
  have tf : Space.dist c f = t := by rw [ht, tb, Space.over_dist π c' f' c f ⟨oc, of⟩, w₄]
  have th : Space.dist c h = t := by rw [ht, tb, Space.over_dist π c' h' c h ⟨oc, oh⟩, w₅]
  have tpos : 0 < t := by
    rw [ht, tb]; exact length_pos_of_ne c' b' (by euclid_finish)
  have nca : a ≠ c := fun e => by rw [e, Space.dist_self] at ta; linarith
  have ncb : b ≠ c := fun e => by rw [e, Space.dist_symm, Space.dist_self] at ht; linarith
  have ncf : f ≠ c := fun e => by rw [e, Space.dist_self] at tf; linarith
  have nch : h ≠ c := fun e => by rw [e, Space.dist_self] at th; linarith
  have r₁ : Space.angle a c f = ∟ := by
    rw [Space.over_angle π a' c' f' a c f ⟨oa, oc, of⟩]; exact w₆
  have r₂ : Space.angle f c b = ∟ := by
    rw [Space.over_angle π f' c' b' f c b ⟨of, oc, ob⟩]; exact w₇
  have r₃ : Space.angle b c h = ∟ := by
    rw [Space.over_angle π b' c' h' b c h ⟨ob, oc, oh⟩]; exact w₈
  have r₄ : Space.angle h c a = ∟ := by
    rw [Space.over_angle π h' c' a' h c a ⟨oh, oc, oa⟩]; exact w₉
  -- `cl`, `cm` at right angles to the plane, on either side, each equal to `cb`
  -- [Props. 11.12, 1.3]
  obtain ⟨p, hp⟩ := Space.point_off_plane π
  obtain ⟨x, R, -⟩ := perp_on_side c p π ⟨hc, hp⟩
  have hxc : x ≠ c := fun e => R.2.1 (e ▸ hc)
  obtain ⟨CX, cX, xX⟩ := Space.line_from_points c x (Ne.symm hxc)
  obtain ⟨l, lX, hlc, -, hl⟩ := lay_space c x c b CX ⟨cX, xX, Ne.symm hxc, Ne.symm ncb⟩
  obtain ⟨y, yX, hy⟩ := extend_space x c CX ⟨xX, cX, hxc⟩
  have hyc : y ≠ c := (Space.between_symm _ _ _ hy).2.2.2.1.symm
  obtain ⟨m, mX, hmc, -, hm⟩ := lay_space c y c b CX ⟨cX, yX, Ne.symm hyc, Ne.symm ncb⟩
  have Rl := RightToPlane.of_on_line x c l CX π ⟨R, xX, cX, lX, hlc⟩
  have Rm := RightToPlane.of_on_line x c m CX π ⟨R, xX, cX, mX, hmc⟩
  -- the side, and its square twice that on `cb` [Prop. 1.47]
  set s := Space.dist a f with hs
  have hss : s * s = t * t + t * t := by
    have := right_sq c a f ⟨nca, ncf, r₁⟩
    rw [Space.dist_symm a c, ta, tf] at this
    exact this
  have hs₀ : 0 ≤ s := Space.dist_nonneg a f
  have side : ∀ {p q : Space.Point}, p ≠ c → q ≠ c → Space.angle p c q = ∟ →
      Space.dist c p = t → Space.dist c q = t → Space.dist p q = s :=
    fun hp hq hR h₁ h₂ => base_eq hp hq hR h₁ h₂ hss hs₀
  have sy := Space.angle_symm
  have rl : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.angle l c q = ∟ :=
    fun hq hqc => Rl.2.2 _ hq hqc
  have rm : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.angle m c q = ∟ :=
    fun hq hqc => Rm.2.2 _ hq hqc
  have rl' : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.angle q c l = ∟ :=
    fun hq hqc => by rw [sy _ _ _ ⟨hqc, hlc⟩]; exact rl hq hqc
  have rm' : ∀ {q : Space.Point}, q.onPlane π → q ≠ c → Space.angle q c m = ∟ :=
    fun hq hqc => by rw [sy _ _ _ ⟨hqc, hmc⟩]; exact rm hq hqc
  have tl : Space.dist c l = t := hl
  have tm : Space.dist c m = t := hm
  let v : ℕ → Space.Point := fun n => match n with
    | 0 => a | 1 => f | 2 => b | 3 => h | 4 => l | _ => m
  have pl : ∀ x y z : Space.Point, ∃ σ : Space.Plane, x.onPlane σ ∧ y.onPlane σ ∧
      z.onPlane σ := Space.plane_from_points
  refine ⟨v, s, c, t, ⟨pos_of_sq hs₀ hss (by linarith [mul_pos tpos tpos]), fun F hF => ?_⟩, fun i hi => ?_, ?_, ?_⟩
  · simp only [octahedronFaces, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pl _ _ _, rfl, side ncf hlc (rl' hf ncf) tf tl,
        side hlc nca (rl ha nca) tl ta⟩
    · exact ⟨pl _ _ _, side ncf ncb r₂ tf ht.symm, side ncb hlc (rl' hb ncb) ht.symm tl,
        side hlc ncf (rl hf ncf) tl tf⟩
    · exact ⟨pl _ _ _, side ncb nch r₃ ht.symm th, side nch hlc (rl' hh nch) th tl,
        side hlc ncb (rl hb ncb) tl ht.symm⟩
    · exact ⟨pl _ _ _, side nch nca r₄ th ta, side nca hlc (rl' ha nca) ta tl,
        side hlc nch (rl hh nch) tl th⟩
    · exact ⟨pl _ _ _, rfl, side ncf hmc (rm' hf ncf) tf tm,
        side hmc nca (rm ha nca) tm ta⟩
    · exact ⟨pl _ _ _, side ncf ncb r₂ tf ht.symm, side ncb hmc (rm' hb ncb) ht.symm tm,
        side hmc ncf (rm hf ncf) tm tf⟩
    · exact ⟨pl _ _ _, side ncb nch r₃ ht.symm th, side nch hmc (rm' hh nch) th tm,
        side hmc ncb (rm hb ncb) tm ht.symm⟩
    · exact ⟨pl _ _ _, side nch nca r₄ th ta, side nca hmc (rm' ha nca) ta tm,
        side hmc nch (rm hh nch) tm th⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
      with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ta
    · exact tf
    · exact ht.symm
    · exact th
    · exact tl
    · exact tm
  · -- `ab` is double `cb`
    rw [Space.over_dist π a' b' a b ⟨oa, ob⟩, ← between_if a' c' b' w₁, w₂, ht, tb]
  · have : Space.dist a b = t + t := by
      rw [Space.over_dist π a' b' a b ⟨oa, ob⟩, ← between_if a' c' b' w₁, w₂, ht, tb]
    rw [this]
    linear_combination (-2 : ℝ) * hss

end Elements.Book13
