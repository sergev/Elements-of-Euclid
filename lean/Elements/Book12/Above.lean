import Elements.Book11.Prop06
import Elements.Book12.Lemmas

/-
Straight lines at right angles to a straight line or a plane, and the distances between
their ends [Props. 1.47, 11.6].
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- Prop. 1.20 for any three points: `ac` is not greater than `ab`, `bc` together. -/
theorem dist_le : ∀ (a b c : Point), |(a─c)| ≤ |(a─b)| + |(b─c)| := by
  intro a b c
  have n₁ := segment_gte_zero (a─b)
  have n₂ := segment_gte_zero (b─c)
  by_cases hab : a = b
  · subst hab; linarith
  by_cases hbc : b = c
  · subst hbc; linarith
  by_cases hac : a = c
  · subst hac
    have := zero_segment_onlyif a a rfl
    linarith
  obtain ⟨AB, hAB⟩ := line_from_points a b hab
  by_cases hc : c.onLine AB
  · rcases between_points a b c AB ⟨hab, hbc, fun h => hac h.symm, hAB.1, hAB.2, hc⟩
      with h | h | h <;> euclid_finish
  · obtain ⟨BC, hBC⟩ := line_from_points b c hbc
    obtain ⟨AC, hAC⟩ := line_from_points a c hac
    have := Elements.Book1.proposition_20 b a c AB AC BC (by euclid_finish)
    euclid_finish

/-- Straight lines `fc`, `pq` at right angles to a straight line `M` do not meet
[Prop. 1.28], and `p` is on the side of `q` of `fc`. -/
theorem perp_parallel : ∀ (c q f p : Point) (M FC PQ : Line),
    c.onLine M ∧ q.onLine M ∧ c ≠ q ∧ ¬ f.onLine M ∧ ¬ p.onLine M ∧ ∠ f:c:q = ∟ ∧
    ∠ p:q:c = ∟ ∧
    distinctPointsOnLine f c FC ∧ distinctPointsOnLine p q PQ →
    ¬ PQ.intersectsLine FC ∧ p.sameSide q FC := by
  rintro c q f p M FC PQ ⟨hc, hq, hcq, hf, hp, a₁, a₂, hFC, hPQ⟩
  have par : ¬ PQ.intersectsLine FC := fun h => parallel_of_right c q f p M FC PQ
    ⟨⟨hc, hq, hcq⟩, by euclid_finish, by euclid_finish, a₁, a₂⟩ (intersection_symm _ _ h)
  exact ⟨par, by euclid_finish⟩

/-- Two straight lines at right angles to `M` at one point `z` are one [Prop. 1.11]. -/
theorem perp_unique : ∀ (z c p w : Point) (M ZP ZW : Line),
    z.onLine M ∧ c.onLine M ∧ z ≠ c ∧ ¬ p.onLine M ∧ ¬ w.onLine M ∧ ∠ p:z:c = ∟ ∧
    ∠ w:z:c = ∟ ∧ distinctPointsOnLine p z ZP ∧ distinctPointsOnLine w z ZW →
    ZP = ZW := by
  rintro z c p w M ZP ZW ⟨hz, hc, hzc, hp, hw, a₁, a₂, hZP, hZW⟩
  obtain ⟨f, hf, a₃⟩ := Elements.Book1.proposition_11_end c z M ⟨hc, hz, hzc.symm⟩
  have hfc : f ≠ c := by euclid_finish
  obtain ⟨FC, hFC⟩ := line_from_points f c hfc
  have hFC : distinctPointsOnLine f c FC := ⟨hFC.1, hFC.2, hfc⟩
  obtain ⟨par₁, -⟩ := perp_parallel c z f p M FC ZP
    ⟨hc, hz, hzc.symm, hf, hp, a₃, a₁, hFC, hZP⟩
  obtain ⟨par₂, -⟩ := perp_parallel c z f w M FC ZW
    ⟨hc, hz, hzc.symm, hf, hw, a₃, a₂, hFC, hZW⟩
  exact parallel_line_unique z FC ZP ZW (by euclid_finish)

theorem sq_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem lt_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x * x < y * y) : x < y :=
  lt_of_not_ge fun hn => absurd (mul_self_le_mul_self hy hn) (not_le.mpr h)

theorem pos_of_sq {s c : ℝ} (hs : 0 ≤ s) (h : s * s = c) (hc : 0 < c) : 0 < s :=
  hs.lt_of_ne fun e => by subst e; linarith

/-- Perpendiculars `fp`, `f'p'` of equal length on the same side of `ff'` make a
rectangle: `pp'` is `ff'` [Props. 1.28, 1.33]. -/
theorem perp_equal : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ ∧
    |(f─p)| = |(f'─p')| → |(p─p')| = |(f─f')| := by
  euclid_intros
  euclid_apply line_from_points p f as PF
  euclid_apply line_from_points p' f' as PF'
  obtain ⟨par, -⟩ := perp_parallel f f' p p' L PF PF' (by euclid_finish)
  have hpp : p ≠ p' := by
    intro h
    subst h
    have hne : PF ≠ PF' := by
      intro e; subst e; euclid_finish
    exact par (intersection_symm _ _ (intersection_lines_common_point p PF PF'
      ⟨by euclid_finish, by euclid_finish, hne⟩))
  euclid_apply line_from_points p p' as PP
  have := Elements.Book1.proposition_33 p f p' f' PF PF' PP L (by euclid_finish)
  euclid_finish

/-- Perpendiculars `fp`, `f'p'` on the same side of `ff'`: the square on `pp'` is the
squares on `ff'` and on the excess of `fp` over `f'p'` [Props. 1.3, 1.33, 1.29, 1.47]. -/
theorem perp_pair : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ ∧
    |(f'─p')| < |(f─p)| →
    |(p─p')| * |(p─p')| =
      |(f─f')| * |(f─f')| + (|(f─p)| - |(f'─p')|) * (|(f─p)| - |(f'─p')|) := by
  euclid_intros
  euclid_apply line_from_points f p as FP
  euclid_apply line_from_points f' p' as FP'
  obtain ⟨q, hq, hfq⟩ := Elements.Book1.proposition_3 f p f' p' FP FP' (by euclid_finish)
  have hq₁ : ∠ q:f:f' = ∟ := by euclid_finish
  have hq₂ : q.sameSide p' L := by euclid_finish
  have e₁ := perp_equal f f' q p' L ⟨by euclid_finish, hq₂, hq₁, ‹_›, hfq⟩
  euclid_apply line_from_points q p' as QP
  have hpar : ¬ QP.intersectsLine L := by
    obtain ⟨-, h, -⟩ := Elements.Book1.proposition_33 q f p' f' FP FP' QP L
      (by
        obtain ⟨par, -⟩ := perp_parallel f f' q p' L FP FP' (by euclid_finish)
        euclid_finish)
    exact h
  obtain ⟨-, s₁⟩ := perp_parallel f f' p p' L FP FP' (by euclid_finish)
  have hqp' : q ≠ p' := by euclid_finish
  have hbq : between p q f := by euclid_finish
  have r := Elements.Book1.proposition_29_exterior p' f' p q f QP L FP
    ⟨⟨by euclid_finish, by euclid_finish, hqp'⟩, by euclid_finish, by euclid_finish, hbq,
      s₁, hpar⟩
  euclid_apply line_from_points p p' as PP
  have h47 := Elements.Book1.proposition_47 q p p' FP PP QP
    ⟨by euclid_finish, by euclid_finish⟩
  have e₂ : |(f─p)| = |(f─q)| + |(q─p)| := by euclid_finish
  have e₃ : |(p─q)| = |(q─p)| := by euclid_finish
  rw [h47, e₃, e₁, show |(q─p)| = |(f─p)| - |(f'─p')| by linarith]
  ring

/-- Perpendiculars `fp`, `f'p'` on the same side of `ff'`: the square on `pp'` is the
squares on `ff'` and on the difference of `fp`, `f'p'`. -/
theorem perp_sq : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.sameSide p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ →
    |(p─p')| * |(p─p')| =
      |(f─f')| * |(f─f')| + (|(f─p)| - |(f'─p')|) * (|(f─p)| - |(f'─p')|) := by
  rintro f f' p p' L ⟨hL, hs, r₁, r₂⟩
  rcases lt_trichotomy |(f'─p')| |(f─p)| with h | h | h
  · exact perp_pair f f' p p' L ⟨hL, hs, r₁, r₂, h⟩
  · rw [perp_equal f f' p p' L ⟨hL, hs, r₁, r₂, h.symm⟩, h]; ring
  · have := perp_pair f' f p' p L ⟨⟨hL.2.1, hL.1, hL.2.2.symm⟩, by euclid_finish, r₂, r₁, h⟩
    have e₁ : |(p'─p)| = |(p─p')| := by euclid_finish
    have e₂ : |(f'─f)| = |(f─f')| := by euclid_finish
    rw [e₁, e₂] at this
    rw [this]; ring

/-- The square on `xs` is those on `xf`, `fs`, `s` above `f` [Prop. 1.47]. -/
theorem above_dist {π : Space.Plane} {s f x : Space.Point} (Rs : RightToPlane s f π)
    (hx : x.onPlane π) (hxf : x ≠ f) :
    Space.dist x s * Space.dist x s =
      Space.dist x f * Space.dist x f + Space.dist f s * Space.dist f s := by
  have hsf : s ≠ f := Rs.ne
  have hsx : s ≠ x := fun e => Rs.2.1 (e ▸ hx)
  obtain ⟨T⟩ := (⟨tri_of_off Rs.1 hx (Ne.symm hxf) Rs.2.1⟩ :
    Nonempty (∃ AB BT TA : Space.Line, Space.formTriangle f x s AB BT TA))
  obtain ⟨AB, BT, TA, hT⟩ := T
  have := Elements.Book11.proposition_1_47 f x s AB BT TA ⟨hT, by
    rw [Space.angle_symm x f s ⟨hxf, hsf⟩]; exact Rs.2.2 x hx hxf⟩
  exact this

/-- `s`, `s'` above `f`, `f'` of `π`: the plane of the two perpendiculars [Prop. 11.6]
laid out, with `ff'` and the right angles at `f`, `f'`. -/
theorem above_pull {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hff : f ≠ f') :
    ∃ (ρ : Space.Plane) (F : Space.Line) (s₂ f₂ s₂' f₂' : Point) (F₂ : Line),
      ρ.over s₂ s ∧ ρ.over f₂ f ∧ ρ.over s₂' s' ∧ ρ.over f₂' f' ∧ ρ.overLine F₂ F ∧
      F.inPlane π ∧ f.onLine F ∧ f'.onLine F ∧ distinctPointsOnLine f₂ f₂' F₂ ∧
      ∠ s₂:f₂:f₂' = ∟ ∧ ∠ s₂':f₂':f₂ = ∟ := by
  have hsf : s ≠ f := Rs.ne
  have hsf' : s' ≠ f' := Rs'.ne
  obtain ⟨S, sS, fS⟩ := Space.line_from_points s f hsf
  obtain ⟨S', sS', fS'⟩ := Space.line_from_points s' f' hsf'
  obtain ⟨ρ, hSρ, hS'ρ, -⟩ := Elements.Book11.proposition_6 s f s' f' S S' π
    ⟨Rs, Rs', hff, sS, fS, sS', fS'⟩
  have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane ρ) =>
    Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  obtain ⟨F, fF, f'F⟩ := Space.line_from_points f f' hff
  have hFρ := Space.line_in_plane f f' F ρ
    ⟨hff, fF, f'F, on f S fS hSρ, on f' S' fS' hS'ρ⟩
  have hFπ := Space.line_in_plane f f' F π ⟨hff, fF, f'F, Rs.1, Rs'.1⟩
  obtain ⟨s₂, os⟩ := Space.pull_point s ρ (on s S sS hSρ)
  obtain ⟨f₂, of⟩ := Space.pull_point f ρ (on f S fS hSρ)
  obtain ⟨s₂', os'⟩ := Space.pull_point s' ρ (on s' S' sS' hS'ρ)
  obtain ⟨f₂', of'⟩ := Space.pull_point f' ρ (on f' S' fS' hS'ρ)
  obtain ⟨F₂, oF⟩ := Space.pull_line F ρ hFρ
  have a₁ : ∠ s₂:f₂:f₂' = ∟ := by
    rw [← os.angle of of']
    exact Rs.2.2 f' Rs'.1 hff.symm
  have a₂ : ∠ s₂':f₂':f₂ = ∟ := by
    rw [← os'.angle of' of]
    exact Rs'.2.2 f Rs.1 hff
  exact ⟨ρ, F, s₂, f₂, s₂', f₂', F₂, os, of, os', of', oF, hFπ, fF, f'F,
    ⟨of.pull_on oF fF, of'.pull_on oF f'F, of.pull_ne of' hff⟩, a₁, a₂⟩

/-- The same in space: `s`, `s'` above `f`, `f'` of `π` on one side, the higher `s`: the
square on `ss'` is the squares on `ff'` and on the excess of the heights [Prop. 11.6]. -/
theorem above_pair {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f')
    (hlt : Space.dist s' f' < Space.dist s f) :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f - Space.dist s' f') * (Space.dist s f - Space.dist s' f') := by
  obtain ⟨ρ, F, s₂, f₂, s₂', f₂', F₂, os, of, os', of', oF, hFπ, fF, f'F, hd, a₁, a₂⟩ :=
    above_pull Rs Rs' hff
  have sd := pull_same_side s s' F s₂ s₂' F₂ ρ π ⟨os, os', oF, hFπ, hss⟩
  have := perp_pair f₂ f₂' s₂ s₂' F₂ ⟨hd, sd, a₁, a₂, by
      rw [← of'.dist os', ← of.dist os, Space.dist_symm f' s', Space.dist_symm f s]
      exact hlt⟩
  rw [← os.dist os', ← of.dist of', ← of.dist os, ← of'.dist os'] at this
  rw [Space.dist_symm s f, Space.dist_symm s' f']
  exact this

/-- Perpendiculars `fp`, `f'p'` on opposite sides of `ff'`: the square on `pp'` is the
squares on `ff'` and on `fp`, `f'p'` together [Props. 1.3, 1.33, 1.29, 1.47]. -/
theorem perp_opp : ∀ (f f' p p' : Point) (L : Line),
    distinctPointsOnLine f f' L ∧ p.opposingSides p' L ∧ ∠ p:f:f' = ∟ ∧ ∠ p':f':f = ∟ →
    |(p─p')| * |(p─p')| =
      |(f─f')| * |(f─f')| + (|(f─p)| + |(f'─p')|) * (|(f─p)| + |(f'─p')|) := by
  euclid_intros
  euclid_apply line_from_points f p as FP
  euclid_apply line_from_points f' p' as FP'
  euclid_apply Elements.Book6.lay_beyond p f f' p' FP as q
  have hq₁ : ∠ q:f:f' = ∟ := right_angle_on_lines p f f' q f' FP L (by euclid_finish)
  have e₁ := perp_equal f f' q p' L (by euclid_finish)
  obtain ⟨par, s₁⟩ := perp_parallel f f' q p' L FP FP' (by euclid_finish)
  euclid_apply line_from_points q p' as QP
  have hpar : ¬ QP.intersectsLine L := by
    obtain ⟨-, h, -⟩ := Elements.Book1.proposition_33 q f p' f' FP FP' QP L
      (by euclid_finish)
    exact h
  have r := Elements.Book1.proposition_29_interior p' f' q f QP L FP (by euclid_finish)
  have hr : ∠ p:q:p' = ∟ := by euclid_finish
  euclid_apply line_from_points p p' as PP
  have h47 := Elements.Book1.proposition_47 q p p' FP PP QP
    ⟨by euclid_finish, hr⟩
  have e₂ : |(p─q)| = |(f─p)| + |(f─q)| := by euclid_finish
  have e₃ : |(f─q)| = |(f'─p')| := by euclid_finish
  have e₄ : |(q─p')| = |(f─f')| := by euclid_finish
  rw [h47, e₂, e₃, e₄]
  ring

/-- A segment through a plane `σ` joins opposite sides of the common section with any
plane `π` through it. -/
theorem pull_opposite : ∀ (p q a b : Space.Point) (L : Space.Line) (p' q' : Point)
    (L' : Line) (π σ : Space.Plane),
    π.over p' p ∧ π.over q' q ∧ π.overLine L' L ∧ L.inPlane σ ∧ a.onLine L ∧
    b.onLine L ∧ a ≠ b ∧ ¬ p.onPlane σ ∧ ¬ q.onPlane σ ∧ ¬ p.sameSide q σ →
    p'.opposingSides q' L' := by
  rintro p q a b L p' q' L' π σ ⟨op, oq, oL, hLσ, ha, hb, hab, hp, hq, hpq⟩
  obtain ⟨x, hxσ, hx⟩ := Space.cross_plane p q σ ⟨hp, hq, hpq⟩
  have hLπ := Space.over_line_in_plane π L' L oL
  have hpπ := Space.over_on_plane π p' p op
  have hqπ := Space.over_on_plane π q' q oq
  have hxπ := Space.between_on_plane p x q π ⟨hx, hpπ, hqπ⟩
  have on := fun (y : Space.Point) (M : Space.Line) (π : Space.Plane) (h : y.onLine M)
    (hM : M.inPlane π) => Space.on_plane_of_in_plane y M π ⟨h, hM⟩
  obtain ⟨x', ox⟩ := Space.pull_point x π hxπ
  have h₁ := op.pull_between ox oq hx
  euclid_finish

/-- `s`, `s'` above `f`, `f'` of `π` on opposite sides: the square on `ss'` is the squares
on `ff'` and on the heights together [Props. 11.6, 1.47]. -/
theorem above_opp {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : ¬ s.sameSide s' π) (hff : f ≠ f') :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f + Space.dist s' f') * (Space.dist s f + Space.dist s' f') := by
  obtain ⟨ρ, F, s₂, f₂, s₂', f₂', F₂, os, of, os', of', oF, hFπ, fF, f'F, hd, a₁, a₂⟩ :=
    above_pull Rs Rs' hff
  have sd := pull_opposite s s' f f' F s₂ s₂' F₂ ρ π
    ⟨os, os', oF, hFπ, fF, f'F, hff, Rs.2.1, Rs'.2.1, hss⟩
  have := perp_opp f₂ f₂' s₂ s₂' F₂ ⟨hd, sd, a₁, a₂⟩
  rw [← os.dist os', ← of.dist of', ← of.dist os, ← of'.dist os'] at this
  rw [Space.dist_symm s f, Space.dist_symm s' f']
  exact this

/-- Two points above distinct points of a plane are distinct [Prop. 1.47]. -/
theorem above_ne {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hff : f ≠ f') : s ≠ s' := by
  rintro rfl
  have d₁ := above_dist Rs Rs'.1 hff.symm
  have d₂ := above_dist Rs' Rs.1 hff
  have : Space.dist f' f = Space.dist f f' := Space.dist_symm _ _
  exact hff (Space.dist_zero f f' (by nlinarith [Space.dist_nonneg f f']))

/-- `s`, `s'` above `f`, `f'` of `π` on one side at equal heights: `ss'` is equal and
parallel to `ff'` [Props. 11.6, 1.33]. -/
theorem above_parallel {π : Space.Plane} {f f' s s' : Space.Point}
    (Rs : RightToPlane s f π) (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π)
    (hff : f ≠ f')
    (he : Space.dist s' f' = Space.dist s f) (SS FF : Space.Line) (sS : s.onLine SS)
    (s'S : s'.onLine SS) (fF : f.onLine FF) (f'F : f'.onLine FF) :
    Parallel SS FF ∧ Space.dist s s' = Space.dist f f' := by
  obtain ⟨S, sS₁, fS⟩ := Space.line_from_points s f Rs.ne
  obtain ⟨S', sS', fS'⟩ := Space.line_from_points s' f' Rs'.ne
  obtain ⟨ρ, hSρ, hS'ρ, ap⟩ := Elements.Book11.proposition_6 s f s' f' S S' π
    ⟨Rs, Rs', hff, sS₁, fS, sS', fS'⟩
  have on := fun (x : Space.Point) (X : Space.Line) (hx : x.onLine X)
      (hX : X.inPlane ρ) => Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  obtain ⟨ap', e⟩ := Elements.Book11.proposition_1_33 s f s' f' S S' SS FF ρ π
    ⟨sS₁, fS, sS', fS', sS, s'S, fF, f'F, Rs.ne, hff, hSρ, hS'ρ,
      Space.line_in_plane f f' FF π ⟨hff, fF, f'F, Rs.1, Rs'.1⟩, hss, he.symm⟩ ap
  exact ⟨⟨ρ, Space.line_in_plane s s' SS ρ ⟨above_ne Rs Rs' hff, sS, s'S,
    on s S sS₁ hSρ, on s' S' sS' hS'ρ⟩, Space.line_in_plane f f' FF ρ
    ⟨hff, fF, f'F, on f S fS hSρ, on f' S' fS' hS'ρ⟩, ap'⟩, e⟩

/-- `s`, `s'` above `f`, `f'` of `π` on one side at equal heights: `ss'` is `ff'`. -/
theorem above_equal {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f')
    (he : Space.dist s' f' = Space.dist s f) : Space.dist s s' = Space.dist f f' := by
  obtain ⟨SS, sS, s'S⟩ := Space.line_from_points s s' (above_ne Rs Rs' hff)
  obtain ⟨FF, fF, f'F⟩ := Space.line_from_points f f' hff
  exact (above_parallel Rs Rs' hss hff he SS FF sS s'S fF f'F).2

/-- `s`, `s'` above `f`, `f'` on one side of `π`: the square on `ss'` is those on `ff'`
and the difference of the heights. -/
theorem above_sq {π : Space.Plane} {f f' s s' : Space.Point} (Rs : RightToPlane s f π)
    (Rs' : RightToPlane s' f' π) (hss : s.sameSide s' π) (hff : f ≠ f') :
    Space.dist s s' * Space.dist s s' = Space.dist f f' * Space.dist f f' +
      (Space.dist s f - Space.dist s' f') * (Space.dist s f - Space.dist s' f') := by
  rcases lt_trichotomy (Space.dist s' f') (Space.dist s f) with h | h | h
  · exact above_pair Rs Rs' hss hff h
  · rw [above_equal Rs Rs' hss hff h, h]; ring
  · have := above_pair Rs' Rs (Space.same_side_symm _ _ π hss) hff.symm h
    rw [Space.dist_symm s' s, Space.dist_symm f' f] at this
    rw [this]; ring

/-- A point has one foot on a plane [Prop. 11.13]. -/
theorem foot_unique {π : Space.Plane} {a f g : Space.Point} (R₁ : RightToPlane a f π)
    (R₂ : RightToPlane a g π) : f = g := by
  by_contra hfg
  have d₁ := above_dist R₁ R₂.1 (Ne.symm hfg)
  have d₂ := above_dist R₂ R₁.1 hfg
  have : Space.dist g f = Space.dist f g := Space.dist_symm _ _
  have : Space.dist f g = 0 := by
    rw [Space.dist_symm g a, Space.dist_symm f a] at *
    nlinarith [Space.dist_nonneg f g]
  exact hfg (Space.dist_zero f g this)

end Elements.Book12
