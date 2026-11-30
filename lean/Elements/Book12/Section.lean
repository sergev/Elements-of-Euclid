import Elements.Book11.Prop11
import Elements.Book12.Above

/-
The plane sections of a sphere that 12.17 needs: a trapezoid or an isosceles triangle in
a circle, the side greater than the side of the square in it, and the plane of such a
figure with its angles on a sphere, clear of a lesser sphere.
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The perpendicular `xh` on `ab` from a point equally distant from `a`, `b`, falling at
`h` other than `a`, falls on the middle of `ab` [Prop. 1.47]. -/
theorem foot_middle_of : ∀ (x a b h : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ x.onLine AB ∧ |(x─a)| = |(x─b)| ∧ h.onLine AB ∧
    h ≠ a ∧ ∠ a:h:x = ∟ →
    between a h b ∧ ∠ x:h:a = ∟ ∧ ∠ x:h:b = ∟ ∧ |(h─a)| = |(h─b)| := by
  euclid_intros
  have hxh : x ≠ h := by euclid_finish
  euclid_apply line_from_points x h as XH
  euclid_apply line_from_points x a as XA
  have q₁ := Elements.Book1.proposition_47 h x a XH XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have hhb : h ≠ b := by
    intro e
    subst e
    have hp : 0 < |(h─a)| := by euclid_finish
    rw [‹|(x─a)| = |(x─h)|›] at q₁
    nlinarith [mul_pos hp hp]
  euclid_apply line_from_points x b as XB
  have r := right_angle_on_lines a h x b x AB XH (by euclid_finish)
  have q₂ := Elements.Book1.proposition_47 h x b XH XB AB
    ⟨by euclid_finish, by euclid_finish⟩
  have e : |(h─a)| = |(h─b)| := by
    rw [‹|(x─a)| = |(x─b)|›] at q₁
    exact sq_inj (segment_gte_zero _) (segment_gte_zero _) (by linarith)
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, e⟩

/-- The perpendicular `xm` from a point equally distant from `a`, `b` falls on the middle
of `ab` [Props. 1.12, 1.47]. -/
theorem foot_middle : ∀ (x a b : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ x.onLine AB ∧ |(x─a)| = |(x─b)| →
    ∃ m : Point, between a m b ∧ ∠ x:m:a = ∟ ∧ ∠ x:m:b = ∟ ∧ |(m─a)| = |(m─b)| := by
  euclid_intros
  obtain ⟨h, hh, hr⟩ := Elements.Book1.proposition_12 a b x AB (by euclid_finish)
  rcases hr with ⟨hha, hr⟩ | ⟨hhb, hr⟩
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := foot_middle_of x a b h AB (by euclid_finish)
    exact ⟨h, b₁, b₂, b₃, b₄⟩
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := foot_middle_of x b a h AB (by euclid_finish)
    exact ⟨h, by euclid_finish, b₃, b₂, b₄.symm⟩

/-- A straight line `N` through `x` at right angles to `AB` at `m` meets the parallel
`DC` at `z`, at right angles [Props. 1.29, 1.30]. -/
theorem perp_cross : ∀ (x m a y : Point) (AB DC N : Line),
    m.onLine AB ∧ a.onLine AB ∧ a ≠ m ∧ ¬ x.onLine AB ∧ ∠ x:m:a = ∟ ∧ x.onLine N ∧
    m.onLine N ∧ y.onLine DC ∧ ¬ AB.intersectsLine DC ∧ ¬ m.onLine DC ∧
    ¬ x.onLine DC →
    ∃ z : Point, z.onLine DC ∧ z.onLine N ∧
      ∀ w : Point, w.onLine DC → w ≠ z → ∠ x:z:w = ∟ := by
  euclid_intros
  have hxm : x ≠ m := by euclid_finish
  have hc : N.intersectsLine DC := by
    by_contra h
    have := parallel_line_unique m DC AB N ⟨‹_›, ‹_›, ‹_›,
      fun h' => ‹¬ AB.intersectsLine DC› (intersection_symm _ _ h'),
      fun h' => h (intersection_symm _ _ h')⟩
    subst this
    contradiction
  obtain ⟨z, hzN, hzD⟩ := intersection_lines N DC hc
  have hzm : z ≠ m := by euclid_finish
  have haN : ¬ a.onLine N := by euclid_finish
  obtain ⟨y', hy'D, hy'z⟩ : ∃ y' : Point, y'.onLine DC ∧ y' ≠ z := by
    obtain ⟨p, hp⟩ := exists_distincts_points_on_line DC z
    exact ⟨p, hp.2, hp.1.symm⟩
  obtain ⟨d', hd'D, hd'⟩ : ∃ d' : Point, d'.onLine DC ∧ a.opposingSides d' N := by
    have hy'N : ¬ y'.onLine N := by euclid_finish
    by_cases hs : a.sameSide y' N
    · obtain ⟨w, hw⟩ := extend_point DC y' z ⟨hy'D, hzD, hy'z⟩
      exact ⟨w, by euclid_finish, by euclid_finish⟩
    · exact ⟨y', hy'D, haN, hy'N, hs⟩
  have hd'z : d' ≠ z := by euclid_finish
  have e := Elements.Book1.proposition_29_alternate a d' m z AB DC N
    ⟨⟨‹_›, ‹_›, ‹_›⟩, ⟨hzD, hd'D, hd'z.symm⟩, ⟨‹_›, hzN, hzm.symm⟩, hd', ‹_›⟩
  have r₁ := right_angle_on_lines a m x a z AB N (by euclid_finish)
  refine ⟨z, hzD, hzN, fun w hwD hwz => ?_⟩
  have hxz : x ≠ z := fun e => ‹¬ x.onLine DC› (e ▸ hzD)
  have hND : N ≠ DC := fun e => ‹¬ x.onLine DC› (e ▸ ‹x.onLine N›)
  exact right_angle_on_lines m z d' x w N DC
    ⟨hzN, ‹_›, ‹_›, hzD, hd'D, hwD, hzm.symm, hxz, hd'z, hwz, hND, by linarith⟩

/-- A point `a` nearer to `d` than to `c` is on the side of `d` of the straight line
`N` at right angles to `dc` at its middle `z` [Props. 1.4, 1.20]. -/
theorem nearer_side : ∀ (a d c z x : Point) (N DC : Line),
    distinctPointsOnLine d c DC ∧ between d z c ∧ |(z─d)| = |(z─c)| ∧ z.onLine N ∧
    x.onLine N ∧ ¬ x.onLine DC ∧ ∠ x:z:d = ∟ ∧ ∠ x:z:c = ∟ ∧ |(a─d)| < |(a─c)| →
    a.sameSide d N := by
  rintro a d c z x N DC ⟨⟨hd, hc, hdc⟩, hb, hzz, hzN, hxN, hxD, r₁, r₂, hlt⟩
  have hzD : z.onLine DC := by euclid_finish
  have hzd : z ≠ d := by euclid_finish
  have hzc : z ≠ c := by euclid_finish
  have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
  have hND : N ≠ DC := fun e => hxD (e ▸ hxN)
  have hdN : ¬ d.onLine N := fun h => hzd (by
    by_contra h'
    exact hND (two_points_determine_line z d N DC ⟨⟨hzN, h, h'⟩, hzD, hd⟩))
  have hcN : ¬ c.onLine N := fun h => hzc (by
    by_contra h'
    exact hND (two_points_determine_line z c N DC ⟨⟨hzN, h, h'⟩, hzD, hc⟩))
  -- a point `w` of `N` is equally distant from `d`, `c`
  have eq : ∀ w : Point, w.onLine N → |(w─d)| = |(w─c)| := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz; exact hzz
    have hwd : w ≠ d := fun e => hdN (e ▸ hw)
    have hwc : w ≠ c := fun e => hcN (e ▸ hw)
    obtain ⟨WD, hWD⟩ := line_from_points w d hwd
    obtain ⟨WC, hWC⟩ := line_from_points w c hwc
    have q₁ := right_angle_on_lines x z d w d N DC
      ⟨hzN, hxN, hw, hzD, hd, hd, hxz, hwz, hzd.symm, hzd.symm, hND, r₁⟩
    have q₂ := right_angle_on_lines x z c w c N DC
      ⟨hzN, hxN, hw, hzD, hc, hc, hxz, hwz, hzc.symm, hzc.symm, hND, r₂⟩
    have := Elements.Book1.proposition_4 z w d z w c N WD DC N WC DC (by euclid_finish)
    euclid_finish
  have haN : ¬ a.onLine N := fun h => by have := eq a h; linarith
  by_contra hs
  have hdc' : ¬ d.sameSide c N := by euclid_finish
  have hac : a.sameSide c N := by
    rcases same_side_pigeon_hole a d c N ⟨haN, hdN, hcN⟩ with h | h | h
    · exact absurd h hs
    · exact h
    · exact absurd h hdc'
  obtain ⟨AD, hAD⟩ := line_from_points a d (by euclid_finish)
  have hcr : AD.intersectsLine N := by euclid_finish
  obtain ⟨w, hwAD, hwN⟩ := intersection_lines AD N hcr
  have hw : between a w d := by euclid_finish
  have e₁ : |(a─d)| = |(a─w)| + |(w─d)| := by euclid_finish
  have e₂ := dist_le a w c
  have e₃ := eq w hwN
  linarith

/-- The square on a straight line not less than the diameter is more than double the
square on the radius. -/
theorem diam_alg {R C : ℝ} (hR : 0 ≤ R) (hC : 0 < C) (h : 2 * R ≤ C) :
    2 * (R * R) < C * C := by
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * R) h, mul_pos hC hC]

/-- The squares of 12.17's face: `a`, `b` the half bases, `p`, `q` the distances of the
centre from them, `H` the height. -/
theorem trap_alg {p q a b C R H : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (h₁ : R * R = p * p + a * a) (h₂ : R * R = q * q + b * b)
    (hC : C * C = H * H + (a - b) * (a - b)) (hH : H = p + q ∨ H = q - p ∨ H = p - q)
    (h₃ : 2 * a ≤ C) (h₄ : 2 * b < C) : 2 * (R * R) < C * C := by
  have s₃ := mul_self_le_mul_self (by linarith : 0 ≤ 2 * a) h₃
  have s₄ := mul_self_lt_mul_self (by linarith : 0 ≤ 2 * b) h₄
  -- the differences of the heights can't be `H`: say `b ≤ a`, so `p ≤ q`
  have far : ∀ {p q a b : ℝ}, 0 < p → 0 < q → 0 < a → 0 < b → R * R = p * p + a * a →
      R * R = q * q + b * b → C * C = (q - p) * (q - p) + (a - b) * (a - b) → b ≤ a →
      2 * a * (2 * a) ≤ C * C → False := by
    intro p q a b hp hq ha hb h₁ h₂ hC h s
    have hpq : p ≤ q := (mul_self_le_mul_self_iff hp.le hq.le).mpr
      (by linarith [mul_self_le_mul_self hb.le h])
    linarith [mul_le_mul_of_nonneg_left (by linarith : q - p ≤ q + p) (by linarith : 0 ≤ q - p),
      mul_self_le_mul_self (by linarith : 0 ≤ a - b) (by linarith : a - b ≤ a),
      mul_pos ha ha, mul_pos hb hb]
  rcases hH with rfl | rfl | rfl
  · by_contra hc
    have e₃ : a ≤ p := (mul_self_le_mul_self_iff ha.le hp.le).mpr (by linarith)
    have e₄ : b < q := (mul_self_lt_mul_self_iff hb.le hq.le).mpr (by linarith)
    linarith [mul_lt_mul' e₃ e₄ hb.le hp]
  · rcases le_total b a with h | h
    · exact (far hp hq ha hb h₁ h₂ hC h s₃).elim
    · exact (far hq hp hb ha h₂ h₁ (by rw [hC]; ring) h s₄.le).elim
  · rcases le_total b a with h | h
    · exact (far hp hq ha hb h₁ h₂ (by rw [hC]; ring) h s₃).elim
    · exact (far hq hp hb ha h₂ h₁ (by rw [hC]; ring) h s₄.le).elim

/-- A trapezoid `abcd` in a circle about `x`, the sides `ab`, `dc` parallel, the side `ad`
not less than `ab` and greater than `dc`, and less than the diagonal `ac`: the square on
`ad` is greater than double the square on the radius. Euclid: the circumferences on the
greater sides are each greater than a quarter of the circle. The perpendicular from `x`
falls on the middles of `ab`, `dc` [Props. 1.12, 1.29], and the rest is the squares of
the right-angled triangles [Prop. 1.47]. -/
theorem trapezoid_circle : ∀ (a b c d x : Point) (AB DC : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine d c DC ∧ ¬ AB.intersectsLine DC ∧
    ¬ d.onLine AB ∧ |(a─b)| ≤ |(a─d)| ∧ |(d─c)| < |(a─d)| ∧ |(a─d)| < |(a─c)| ∧
    |(x─a)| = |(x─b)| ∧ |(x─a)| = |(x─c)| ∧ |(x─a)| = |(x─d)| →
    2 * (|(x─a)| * |(x─a)|) < |(a─d)| * |(a─d)| := by
  rintro a b c d x AB DC ⟨⟨ha, hb, hab⟩, ⟨hd, hc, hdc⟩, par, hdA, l₁, l₂, l₃, e₁, e₂, e₃⟩
  have hC : 0 < |(a─d)| := by
    have : 0 ≤ |(d─c)| := segment_gte_zero _
    linarith
  have nR : 0 ≤ |(x─a)| := segment_gte_zero _
  by_cases hxA : x.onLine AB
  · have : between a x b := by euclid_finish
    have : |(a─b)| = |(x─a)| + |(x─b)| := by euclid_finish
    exact diam_alg nR hC (by linarith)
  by_cases hxD : x.onLine DC
  · have : between d x c := by euclid_finish
    have : |(d─c)| = |(x─d)| + |(x─c)| := by euclid_finish
    exact diam_alg nR hC (by linarith)
  obtain ⟨m, hm, rm₁, rm₂, em⟩ := foot_middle x a b AB ⟨⟨ha, hb, hab⟩, hxA, e₁⟩
  have hmA : m.onLine AB := by euclid_finish
  have hma : m ≠ a := by euclid_finish
  have hxm : x ≠ m := fun e => hxA (e ▸ hmA)
  obtain ⟨N, hxN, hmN⟩ := line_from_points x m hxm
  have hAD : AB ≠ DC := fun e => hdA (e ▸ hd)
  have hmD : ¬ m.onLine DC := fun h => par (intersection_lines_common_point m AB DC
    ⟨hmA, h, hAD⟩)
  obtain ⟨z, hzD, hzN, rz⟩ := perp_cross x m a d AB DC N
    ⟨hmA, ha, hma.symm, hxA, rm₁, hxN, hmN, hd, par, hmD, hxD⟩
  have hzd : z ≠ d := by
    intro e
    subst e
    have r := rz c hc hdc.symm
    obtain ⟨XZ, hXZ⟩ := line_from_points x z (fun e => hxD (e ▸ hzD))
    obtain ⟨XC, hXC⟩ := line_from_points x c (fun e => hxD (e ▸ hc))
    have q := Elements.Book1.proposition_47 z x c XZ XC DC ⟨by euclid_finish, r⟩
    have : 0 < |(z─c)| := by euclid_finish
    have : |(x─z)| = |(x─a)| := by rw [e₃]
    nlinarith
  obtain ⟨hz, rz₁, rz₂, ez⟩ := foot_middle_of x d c z DC
    ⟨⟨hd, hc, hdc⟩, hxD, by rw [← e₃, ← e₂], hzD, hzd, by
      have := rz d hd hzd.symm
      have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
      euclid_finish⟩
  have hside := nearer_side a d c z x N DC
    ⟨⟨hd, hc, hdc⟩, hz, ez, hzN, hxN, hxD, rz₁, rz₂, l₃⟩
  have hmz : m ≠ z := fun e => hmD (e ▸ hzD)
  have hxz : x ≠ z := fun e => hxD (e ▸ hzD)
  -- the squares about `m` and `z`
  obtain ⟨XA, hXA⟩ := line_from_points x a (fun e => hxA (e ▸ ha))
  obtain ⟨XD, hXD⟩ := line_from_points x d (fun e => hxD (e ▸ hd))
  have q₁ := Elements.Book1.proposition_47 m x a N XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have q₂ := Elements.Book1.proposition_47 z x d N XD DC
    ⟨by euclid_finish, by euclid_finish⟩
  have ra := right_angle_on_lines x m a z a N AB (by euclid_finish)
  have rd := right_angle_on_lines x z d m d N DC (by euclid_finish)
  have hN : distinctPointsOnLine m z N := ⟨hmN, hzN, hmz⟩
  have hsq := perp_sq m z a d N ⟨hN, hside, by euclid_finish, by euclid_finish⟩
  have hH : |(m─z)| = |(x─m)| + |(x─z)| ∨ |(m─z)| = |(x─z)| - |(x─m)| ∨
      |(m─z)| = |(x─m)| - |(x─z)| := by
    rcases between_points x m z N ⟨hxm, hmz, hxz.symm, hxN, hmN, hzN⟩ with h | h | h
    · right; left; euclid_finish
    · left; euclid_finish
    · right; right; euclid_finish
  have hab2 : |(a─b)| = |(m─a)| + |(m─a)| := by euclid_finish
  have hdc2 : |(d─c)| = |(z─d)| + |(z─d)| := by euclid_finish
  have s₃ : |(x─a)| * |(x─a)| = |(x─m)| * |(x─m)| + |(m─a)| * |(m─a)| := q₁
  have s₄ : |(x─a)| * |(x─a)| = |(x─z)| * |(x─z)| + |(z─d)| * |(z─d)| := by
    rw [e₃]; exact q₂
  exact trap_alg (by euclid_finish) (by euclid_finish) (by euclid_finish)
    (by euclid_finish)
    s₃ s₄ hsq hH (by linarith) (by linarith)

/-- The squares of 12.17's top face: `u` the half base, `p` the distance of the centre
from it, `h` the height. -/
theorem tri_alg {u p h R C : ℝ} (hu : 0 < u) (hp : 0 < p) (hh : 0 < h) (hR : 0 < R)
    (h₁ : R * R = p * p + u * u) (h₂ : C * C = h * h + u * u)
    (hH : h = R + p ∨ p = R + h ∨ R = h + p) (h₃ : 2 * u < C) :
    2 * (R * R) < C * C := by
  rcases hH with rfl | rfl | rfl
  · nlinarith
  · nlinarith
  · exfalso
    nlinarith

/-- An isosceles triangle `pab` in a circle about `x`, the base `ab` less than the sides:
the square on a side is greater than double the square on the radius. -/
theorem isosceles_circle : ∀ (a b p x : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ ¬ p.onLine AB ∧ |(p─a)| = |(p─b)| ∧ |(a─b)| < |(p─a)| ∧
    |(x─a)| = |(x─b)| ∧ |(x─a)| = |(x─p)| →
    2 * (|(x─a)| * |(x─a)|) < |(p─a)| * |(p─a)| := by
  rintro a b p x AB ⟨⟨ha, hb, hab⟩, hpA, e₀, l₁, e₁, e₂⟩
  have hC : 0 < |(p─a)| := by
    have : 0 ≤ |(a─b)| := segment_gte_zero _
    linarith
  have nR : 0 ≤ |(x─a)| := segment_gte_zero _
  by_cases hxA : x.onLine AB
  · have : between a x b := by euclid_finish
    have : |(a─b)| = |(x─a)| + |(x─b)| := by euclid_finish
    exact diam_alg nR hC (by linarith)
  obtain ⟨m, hm, rm₁, rm₂, em⟩ := foot_middle x a b AB ⟨⟨ha, hb, hab⟩, hxA, e₁⟩
  obtain ⟨m', hm', rp₁, rp₂, em'⟩ := foot_middle p a b AB ⟨⟨ha, hb, hab⟩, hpA, e₀⟩
  have hmm : m = m' := by euclid_finish
  subst hmm
  have hmA : m.onLine AB := by euclid_finish
  have hma : m ≠ a := by euclid_finish
  have hxm : x ≠ m := fun e => hxA (e ▸ hmA)
  have hpm : p ≠ m := fun e => hpA (e ▸ hmA)
  obtain ⟨N, hxN, hmN⟩ := line_from_points x m hxm
  obtain ⟨PM, hpPM, hmPM⟩ := line_from_points p m hpm
  have hPN : PM = N := perp_unique m a p x AB PM N
    ⟨hmA, ha, hma, hpA, hxA, by euclid_finish, by euclid_finish, ⟨hpPM, hmPM, hpm⟩,
      ⟨hxN, hmN, hxm⟩⟩
  subst hPN
  have hxp : x ≠ p := by
    intro e
    have h0 : |(x─a)| = 0 := by rw [e₂]; exact zero_segment_onlyif x p e
    exact hxA (by euclid_finish)
  obtain ⟨XA, hXA⟩ := line_from_points x a (fun e => hxA (e ▸ ha))
  obtain ⟨PA, hPA⟩ := line_from_points p a (fun e => hpA (e ▸ ha))
  have q₁ := Elements.Book1.proposition_47 m x a PM XA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have q₂ := Elements.Book1.proposition_47 m p a PM PA AB
    ⟨by euclid_finish, by euclid_finish⟩
  have hab2 : |(a─b)| = |(m─a)| + |(m─a)| := by euclid_finish
  have hH : |(p─m)| = |(x─a)| + |(x─m)| ∨ |(x─m)| = |(x─a)| + |(p─m)| ∨
      |(x─a)| = |(p─m)| + |(x─m)| := by
    rcases between_points p x m PM ⟨hxp.symm, hxm, hpm.symm, hpPM, hxN, hmPM⟩
      with h | h | h
    · left; rw [e₂]; euclid_finish
    · right; left; rw [e₂]; euclid_finish
    · right; right; rw [e₂]; euclid_finish
  exact tri_alg (u := |(m─a)|) (p := |(x─m)|) (h := |(p─m)|) (by euclid_finish)
    (by euclid_finish) (by euclid_finish) (by euclid_finish) q₁ q₂ hH (by linarith)

/-- Points of `σ` at the distance `r` from `o`, in System E's plane: they are equally far
from `x'`, the foot of the perpendicular from `o` (or `o` itself, in `σ`), and the square
on `r` is those on that distance and on the perpendicular [Props. 11.11, 1.47]. So if the
square on `c` is more than double the square on that distance, the squares on the
distances of the points of `σ` from `o` are greater than that on `r` less half that on
`c`. -/
theorem sphere_section {σ : Space.Plane} {o a : Space.Point} {a' : Point} {r : ℝ}
    (oa : σ.over a' a) (ha : Space.dist o a = r) :
    ∃ x' : Point, (∀ (q : Space.Point) (q' : Point), σ.over q' q → Space.dist o q = r →
        |(x'─a')| = |(x'─q')|) ∧
      ∀ c : ℝ, 2 * (|(x'─a')| * |(x'─a')|) < c * c → ∀ p : Space.Point, p.onPlane σ →
        r * r - c * c / 2 < Space.dist o p * Space.dist o p := by
  obtain ⟨x, xσ, H⟩ : ∃ x : Space.Point, x.onPlane σ ∧
      (∀ p : Space.Point, p.onPlane σ →
        Space.dist o p * Space.dist o p =
          Space.dist o x * Space.dist o x + Space.dist x p * Space.dist x p) := by
    by_cases ho : o.onPlane σ
    · refine ⟨o, ho, fun p _ => ?_⟩
      rw [Space.dist_self]; ring
    · obtain ⟨x, R⟩ := Elements.Book11.proposition_11 o σ ho
      refine ⟨x, R.1, fun p hp => ?_⟩
      by_cases hpx : p = x
      · subst hpx; rw [Space.dist_self]; ring
      have := above_dist R hp hpx
      rw [Space.dist_symm o p, this, Space.dist_symm x o, Space.dist_symm p x]
      ring
  obtain ⟨x', ox⟩ := Space.pull_point x σ xσ
  have Ha := H a (Space.over_on_plane σ a' a oa)
  rw [ha, ox.dist oa] at Ha
  refine ⟨x', fun q q' oq hq => ?_, fun c hc p hp => ?_⟩
  · have Hq := H q (Space.over_on_plane σ q' q oq)
    rw [hq, ox.dist oq] at Hq
    exact sq_inj (segment_gte_zero _) (segment_gte_zero _) (by linarith)
  · have Hp := H p hp
    nlinarith [Space.dist_nonneg x p]

/-- A face `abcd` of 12.17's polyhedron in its plane `σ`, the vertices on the sphere about
`o` with the radius `r`: `ab`, `dc` parallel, the side `ad` not less than `ab`, greater
than `dc`, less than the diagonal `ac`. The square on the distance of any point of `σ`
from `o` is greater than the square on the radius less half the square on `ad`
(`trapezoid_circle`). -/
theorem face_clear {σ : Space.Plane} {o a b c d : Space.Point} {r : ℝ}
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (hc : Space.dist o c = r)
    (hd : Space.dist o d = r) (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ)
    (dσ : d.onPlane σ) (AB DC : Space.Line) (aAB : a.onLine AB) (bAB : b.onLine AB)
    (dDC : d.onLine DC) (cDC : c.onLine DC) (hABσ : AB.inPlane σ) (hDCσ : DC.inPlane σ)
    (hab : a ≠ b) (hdc : d ≠ c) (par : ∀ p : Space.Point, p.onLine AB → ¬ p.onLine DC)
    (hdAB : ¬ d.onLine AB) (l₁ : Space.dist a b ≤ Space.dist a d)
    (l₂ : Space.dist d c < Space.dist a d) (l₃ : Space.dist a d < Space.dist a c) :
    ∀ p : Space.Point, p.onPlane σ →
      r * r - Space.dist a d * Space.dist a d / 2 < Space.dist o p * Space.dist o p := by
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨c', oc⟩ := Space.pull_point c σ cσ
  obtain ⟨d', od⟩ := Space.pull_point d σ dσ
  obtain ⟨AB', oAB⟩ := Space.pull_line AB σ hABσ
  obtain ⟨DC', oDC⟩ := Space.pull_line DC σ hDCσ
  obtain ⟨x', E, K⟩ := sphere_section oa ha
  rw [oa.dist ob, oa.dist od] at l₁
  rw [od.dist oc, oa.dist od] at l₂
  rw [oa.dist od, oa.dist oc] at l₃
  rw [oa.dist od]
  exact K _ (trapezoid_circle a' b' c' d' x' AB' DC'
    ⟨⟨oa.pull_on oAB aAB, ob.pull_on oAB bAB, oa.pull_ne ob hab⟩,
      ⟨od.pull_on oDC dDC, oc.pull_on oDC cDC, od.pull_ne oc hdc⟩,
      pull_parallel AB DC AB' DC' σ ⟨oAB, oDC, par⟩, od.pull_off oAB hdAB, l₁, l₂, l₃,
      E b b' ob hb, E c c' oc hc, E d d' od hd⟩)

/-- The same for a triangle `pab`, the base `ab` less than the equal sides
(`isosceles_circle`). -/
theorem face_clear_tri {σ : Space.Plane} {o a b t : Space.Point} {r : ℝ}
    (ha : Space.dist o a = r) (hb : Space.dist o b = r) (ht : Space.dist o t = r)
    (aσ : a.onPlane σ) (bσ : b.onPlane σ) (tσ : t.onPlane σ) (AB : Space.Line)
    (aAB : a.onLine AB) (bAB : b.onLine AB) (hABσ : AB.inPlane σ) (hab : a ≠ b)
    (htAB : ¬ t.onLine AB) (e : Space.dist t a = Space.dist t b)
    (l : Space.dist a b < Space.dist t a) :
    ∀ p : Space.Point, p.onPlane σ →
      r * r - Space.dist t a * Space.dist t a / 2 < Space.dist o p * Space.dist o p := by
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨t', ot⟩ := Space.pull_point t σ tσ
  obtain ⟨AB', oAB⟩ := Space.pull_line AB σ hABσ
  obtain ⟨x', E, K⟩ := sphere_section oa ha
  rw [ot.dist oa, ot.dist ob] at e
  rw [oa.dist ob, ot.dist oa] at l
  rw [ot.dist oa]
  exact K _ (isosceles_circle a' b' t' x' AB'
    ⟨⟨oa.pull_on oAB aAB, ob.pull_on oAB bAB, oa.pull_ne ob hab⟩, ot.pull_off oAB htAB,
      e, l, E b b' ob hb, E t t' ot ht⟩)

end Elements.Book12
