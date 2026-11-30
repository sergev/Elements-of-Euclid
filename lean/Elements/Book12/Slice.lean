import Elements.Book11.Prop12
import Elements.Book11.Prop13
import Elements.Book11.Prop18
import Elements.Book11.Prop25
import Elements.Book12.Lemmas

/-
A plane parallel to the base of an upright solid: the perpendiculars to the base cut by
it, and the points lower and higher than it (`Slice`); the upright solid on the whole
base is the part of space between the two planes (`slab_eq`).
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- A point of a straight line from `c`, on the side of `f`, no further than `f`, is `f`
or between `f` and `c`. -/
theorem on_ray_between : ∀ (c f p : Point) (L : Line),
    c.onLine L ∧ f.onLine L ∧ p.onLine L ∧ c ≠ f ∧ p ≠ c ∧ ¬ between p c f ∧
    |(p─c)| ≤ |(f─c)| → p = f ∨ between f p c := by
  rintro c f p L ⟨hc, hf, hp, hcf, hpc, hb, hle⟩
  by_cases hpf : p = f
  · exact Or.inl hpf
  rcases between_points p c f L ⟨hpc, hcf, fun h => hpf h.symm, hp, hc, hf⟩ with h | h | h
  · exact absurd h hb
  · euclid_finish
  · exact Or.inr (by euclid_finish)

/-- A point above `x₀` on the side of `x`, no higher than `x`, is `x` or between `x` and
`x₀` [Prop. 11.13]. -/
theorem above_le {π : Space.Plane} {x x₀ p : Space.Point} (Rx : RightToPlane x x₀ π)
    (Rp : RightToPlane p x₀ π) (hs : p.sameSide x π)
    (hle : Space.dist p x₀ ≤ Space.dist x x₀) : p = x ∨ Space.between x p x₀ := by
  have hxx : x ≠ x₀ := Rx.ne
  have hpx : p ≠ x₀ := Rp.ne
  obtain ⟨X, xX, x₀X⟩ := Space.line_from_points x x₀ hxx
  have pX := Elements.Book11.proposition_13 x₀ x p X π
    ⟨Rx, Rp, Space.same_side_symm p x π hs, x₀X, xX⟩
  obtain ⟨ψ, hX, -⟩ := Space.plane_from_line X x
  have on := fun (q : Space.Point) (hq : q.onLine X) =>
    Space.on_plane_of_in_plane q X ψ ⟨hq, hX⟩
  obtain ⟨c₁, oc⟩ := Space.pull_point x₀ ψ (on x₀ x₀X)
  obtain ⟨f₁, of₁⟩ := Space.pull_point x ψ (on x xX)
  obtain ⟨p₁, op₁⟩ := Space.pull_point p ψ (on p pX)
  obtain ⟨X₁, oX₁⟩ := Space.pull_line X ψ hX
  have hb : ¬ between p₁ c₁ f₁ := fun hb =>
    Space.between_opposite p x₀ x π ⟨op₁.push_between oc of₁ hb, Rx.1, Rp.2.1⟩ hs
  have := on_ray_between c₁ f₁ p₁ X₁ ⟨oc.pull_on oX₁ x₀X, of₁.pull_on oX₁ xX, op₁.pull_on oX₁ pX,
    (of₁.pull_ne oc hxx).symm,
    op₁.pull_ne oc hpx, hb, by
      rw [← op₁.dist oc, ← of₁.dist oc]
      exact hle⟩
  rcases this with e | h
  · exact Or.inl (Space.over_unique ψ p₁ p x ⟨op₁, e ▸ of₁⟩)
  · exact Or.inr (of₁.push_between op₁ oc h)

/-- Points of a plane parallel to `ψ` are on one side of `ψ`. -/
theorem parallel_same_side {π ψ : Space.Plane} (P : ParallelPlanes π ψ)
    {p q : Space.Point}
    (hp : p.onPlane π) (hq : q.onPlane π) : p.sameSide q ψ := by
  by_cases hpq : p = q
  · subst hpq; exact Space.same_side_refl p ψ (P p hp)
  by_contra hs
  obtain ⟨x, xψ, hx⟩ := Space.cross_plane p q ψ ⟨P p hp, P q hq, hs⟩
  exact P x (Space.between_on_plane p x q π ⟨hx, hp, hq⟩) xψ

/-- A straight line at right angles to a plane is at right angles to a parallel plane
where it meets it. -/
theorem perp_of_parallel {π ψ : Space.Plane} (P : ParallelPlanes π ψ)
    {a b c d : Space.Point} {L : Space.Line} (R : RightToPlane a b π) (aL : a.onLine L)
    (bL : b.onLine L) (cL : c.onLine L) (cψ : c.onPlane ψ) (dL : d.onLine L)
    (hdc : d ≠ c) : RightToPlane d c ψ := by
  have hbψ := P b R.1
  have hbc : b ≠ c := fun e => hbψ (e ▸ cψ)
  have off : ∀ x : Space.Point, x.onPlane ψ → x ≠ c → ¬ x.onLine L := fun x hx hxc hxL =>
    hbψ (Space.on_plane_of_in_plane b L ψ
      ⟨bL, Space.line_in_plane x c L ψ ⟨hxc, hxL, cL, hx, cψ⟩⟩)
  have hdψ : ¬ d.onPlane ψ := fun h => off d h hdc dL
  refine ⟨cψ, hdψ, fun x hx hxc => ?_⟩
  have hxL := off x hx hxc
  obtain ⟨σ, hLσ, xσ⟩ := Space.plane_from_line L x
  have bσ := Space.on_plane_of_in_plane b L σ ⟨bL, hLσ⟩
  have cσ := Space.on_plane_of_in_plane c L σ ⟨cL, hLσ⟩
  have aσ := Space.on_plane_of_in_plane a L σ ⟨aL, hLσ⟩
  have hσπ : σ ≠ π := fun e => R.2.1 (e ▸ aσ)
  have hσψ : σ ≠ ψ := fun e => hbψ (e ▸ bσ)
  obtain ⟨M, hMσ, hMπ, hM⟩ := Elements.Book11.proposition_3 b σ π ⟨hσπ, bσ, R.1⟩
  obtain ⟨N, hNσ, hNψ, hN⟩ := Elements.Book11.proposition_3 c σ ψ ⟨hσψ, cσ, cψ⟩
  have cN := hN c cσ cψ
  have xN := hN x xσ hx
  have bM := hM b bσ R.1
  have par := Elements.Book11.proposition_16 M N π ψ σ ⟨P, hMπ, hMσ, hNψ, hNσ⟩
  have hab : a ≠ b := R.ne
  have hcb : c ≠ b := Ne.symm hbc
  have Rc := RightToPlane.of_on_line a b c L π ⟨R, aL, bL, cL, hcb⟩
  have h₁ := right_of_parallel c b N M ⟨par.symm, cN, bM, fun y hy hyb =>
    Rc.2.2 y (Space.on_plane_of_in_plane y M π ⟨hy, hMπ⟩) hyb⟩ x xN hxc
  have h₂ : Space.angle x c b = ∟ := by
    rw [Space.angle_symm x c b ⟨hxc, hbc⟩]; exact h₁
  have := right_on_line x c b d L ⟨cL, bL, dL, hbc, hdc, hxL, h₂⟩
  rw [Space.angle_symm d c x ⟨hdc, hxc⟩]; exact this

/-- The opposite sides of a parallelogram `oqq₁k` are equal [Prop. 1.34]. -/
theorem pgram_sides : ∀ (o q k q₁ : Point) (OQ KQ T Q : Line),
    o.onLine OQ ∧ q.onLine OQ ∧ k.onLine KQ ∧ q₁.onLine KQ ∧ o.onLine T ∧ k.onLine T ∧
    q.onLine Q ∧ q₁.onLine Q ∧ o ≠ q ∧ q ≠ q₁ ∧ o ≠ k ∧ ¬ o.onLine Q ∧ ¬ k.onLine Q ∧
    ¬ OQ.intersectsLine KQ ∧
    ¬ T.intersectsLine Q → |(o─q)| = |(k─q₁)| ∧ |(o─k)| = |(q─q₁)| := by
  euclid_intros
  have : q ≠ k := fun e => by subst e; contradiction
  have : o.sameSide k Q := by
    by_contra h
    have : o.opposingSides k Q := ⟨‹_›, ‹_›, h⟩
    have := intersection_lines_opposing o k Q T ⟨this, ‹_›, ‹_›⟩
    have := intersection_symm Q T this
    contradiction
  euclid_apply line_from_points q k as QK
  obtain ⟨h₁, h₂, -⟩ := Elements.Book1.proposition_34 o q k q₁ OQ KQ T Q QK
    (by euclid_finish)
  exact ⟨h₁, h₂⟩

/-- A cylinder's axis `ot`, and a plane `ψ` parallel to the base `π` through `k` of the
axis. -/
structure Slice (t o k : Space.Point) (π ψ : Space.Plane) : Prop where
  R : RightToPlane t o π
  P : ParallelPlanes π ψ
  kψ : k.onPlane ψ
  hk : Space.between o k t

namespace Slice
variable {t o k : Space.Point} {π ψ : Space.Plane}

/-- `ψ` is parallel to the base. -/
theorem P' (S : Slice t o k π ψ) : ParallelPlanes ψ π := fun p h h' => S.P p h' h

/-- Above a point `q` of the base, the point `q₁` where the perpendicular meets the
parallel plane `ψ` through `k` of the axis `ot`: `qq₁` is `ok`, and `kq₁` is `oq`
[Props. 11.6, 11.16, 1.34]. -/
theorem level (S : Slice t o k π ψ) {q : Space.Point} (hq : q.onPlane π) :
    ∃ q₁ : Space.Point, q₁.onPlane ψ ∧ RightToPlane q₁ q π ∧
      Space.dist q₁ q = Space.dist k o ∧ Space.dist k q₁ = Space.dist o q := by
  have R := S.R
  have P := S.P
  have kψ := S.kψ
  have hk := S.hk
  have hko : k ≠ o := (Space.between_symm o k t hk).2.1.symm
  have hto : t ≠ o := R.ne
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨hk, oT, tT⟩
  have Rk := RightToPlane.of_on_line t o k T π ⟨R, tT, oT, kT, hko⟩
  by_cases hqo : q = o
  · subst hqo
    exact ⟨k, kψ, Rk, rfl, by rw [Space.dist_self, Space.dist_self]⟩
  obtain ⟨u, Ru⟩ := Elements.Book11.proposition_12 q π hq
  have huq : u ≠ q := fun e => Ru.2.1 (e ▸ hq)
  obtain ⟨Q, uQ, qQ⟩ := Space.line_from_points u q huq
  obtain ⟨ρ, hTρ, hQρ, hTQ⟩ := Elements.Book11.proposition_6 t o u q T Q π
    ⟨R, Ru, Ne.symm hqo, tT, oT, uQ, qQ⟩
  have hQπ : ¬ Q.inPlane π := fun h => Ru.2.1 (Space.on_plane_of_in_plane u Q π ⟨uQ, h⟩)
  have kρ := Space.on_plane_of_in_plane k T ρ ⟨kT, hTρ⟩
  have oρ := Space.on_plane_of_in_plane o T ρ ⟨oT, hTρ⟩
  have qρ := Space.on_plane_of_in_plane q Q ρ ⟨qQ, hQρ⟩
  obtain ⟨q₁, q₁Q, q₁ψ⟩ := Elements.Book11.meets_parallel_plane q k Q ρ π ψ
    ⟨hQρ, qQ, hq, hQπ, fun p h h' => P p h' h, kρ, kψ⟩
  have hq₁q : q₁ ≠ q := fun e => P q hq (e ▸ q₁ψ)
  have Rq₁ := RightToPlane.of_on_line u q q₁ Q π ⟨Ru, uQ, qQ, q₁Q, hq₁q⟩
  refine ⟨q₁, q₁ψ, Rq₁, ?_⟩
  have q₁ρ := Space.on_plane_of_in_plane q₁ Q ρ ⟨q₁Q, hQρ⟩
  have hρπ : ρ ≠ π := fun e => hQπ (e ▸ hQρ)
  have hρψ : ρ ≠ ψ := fun e => P o R.1 (e ▸ oρ)
  obtain ⟨M, hMρ, hMπ, hM⟩ := Elements.Book11.proposition_3 o ρ π ⟨hρπ, oρ, R.1⟩
  obtain ⟨N, hNρ, hNψ, hN⟩ := Elements.Book11.proposition_3 k ρ ψ ⟨hρψ, kρ, kψ⟩
  obtain ⟨-, -, -, hMN⟩ := Elements.Book11.proposition_16 M N π ψ ρ
    ⟨P, hMπ, hMρ, hNψ, hNρ⟩
  have oM' := hM o oρ R.1
  have qM := hM q qρ hq
  have kN := hN k kρ kψ
  have q₁N := hN q₁ q₁ρ q₁ψ
  obtain ⟨o', oo⟩ := Space.pull_point o ρ oρ
  obtain ⟨q', oq⟩ := Space.pull_point q ρ qρ
  obtain ⟨k', ok⟩ := Space.pull_point k ρ kρ
  obtain ⟨q₁', oq₁⟩ := Space.pull_point q₁ ρ q₁ρ
  obtain ⟨M', oM⟩ := Space.pull_line M ρ hMρ
  obtain ⟨N', oN⟩ := Space.pull_line N ρ hNρ
  obtain ⟨T', oT'⟩ := Space.pull_line T ρ hTρ
  obtain ⟨Q', oQ'⟩ := Space.pull_line Q ρ hQρ
  have p₁ := pull_parallel M N M' N' ρ ⟨oM, oN, hMN⟩
  have p₂ := pull_parallel T Q T' Q' ρ ⟨oT', oQ', hTQ⟩
  have := pgram_sides o' q' k' q₁' M' N' T' Q' ⟨ oo.pull_on oM oM', oq.pull_on oM qM,
    ok.pull_on oN kN,
    oq₁.pull_on oN q₁N,
    oo.pull_on oT' oT,
    ok.pull_on oT' kT,
    oq.pull_on oQ' qQ,
    oq₁.pull_on oQ' q₁Q,
    fun e => hqo (Space.over_unique ρ o' q o ⟨e ▸ oq, oo⟩),
    fun e => hq₁q (Space.over_unique ρ q' q₁ q ⟨e ▸ oq₁, oq⟩),
    fun e => hko (Space.over_unique ρ o' k o ⟨e ▸ ok, oo⟩),
    fun h => hTQ o oT (oo.push_on oQ' h),
    fun h => hTQ k kT (ok.push_on oQ' h), p₁, p₂⟩
  rw [← oo.dist oq, ← ok.dist oq₁, ← oo.dist ok, ← oq.dist oq₁] at this
  rw [Space.dist_symm q₁ q, Space.dist_symm k o]
  exact ⟨this.2.symm, this.1.symm⟩

/-- `k` is on the side of `t` of the base. -/
theorem k_side (S : Slice t o k π ψ) : k.sameSide t π :=
  Space.ray_same_side o k t π ⟨S.hk, S.R.1, S.R.2.1⟩

/-- `o` and `t` are off `ψ`. -/
theorem o_off (S : Slice t o k π ψ) : ¬ o.onPlane ψ := S.P o S.R.1

theorem t_off (S : Slice t o k π ψ) : ¬ t.onPlane ψ := by
  intro h
  obtain ⟨-, -, -, hkt, -⟩ := Space.between_symm o k t S.hk
  have hot : o ≠ t := (Space.between_symm o k t S.hk).2.2.1
  obtain ⟨T, oT, tT⟩ := Space.line_from_points o t hot
  have kT := Space.between_on_line_1 o k t T ⟨S.hk, oT, tT⟩
  exact S.o_off (Space.on_plane_of_in_plane o T ψ
    ⟨oT, Space.line_in_plane k t T ψ ⟨hkt, kT, tT, S.kψ, h⟩⟩)

/-- The base is on the side of `o` of `ψ`. -/
theorem base_side (S : Slice t o k π ψ) {q : Space.Point} (hq : q.onPlane π) :
    q.sameSide o ψ := parallel_same_side S.P hq S.R.1

/-- `ψ` is on the side of `t` of the base. -/
theorem plane_side (S : Slice t o k π ψ) {p : Space.Point} (hp : p.onPlane ψ) :
    p.sameSide t π :=
  Space.same_side_trans p k t π
    ⟨parallel_same_side S.P' hp S.kψ, S.k_side⟩

/-- `o` and `t` are on opposite sides of `ψ`. -/
theorem opp (S : Slice t o k π ψ) : ¬ o.sameSide t ψ :=
  Space.between_opposite o k t ψ ⟨S.hk, S.kψ, S.o_off⟩

section
variable (S : Slice t o k π ψ) {q q₁ : Space.Point} (hq : q.onPlane π)
  (q₁ψ : q₁.onPlane ψ) (Rq₁ : RightToPlane q₁ q π)
include S hq q₁ψ Rq₁

/-- The perpendicular from `q` meets `ψ` only at `q₁` [Prop. 11.13]. -/
theorem level_unique {p : Space.Point} (pψ : p.onPlane ψ) (Rp : RightToPlane p q π) :
    p = q₁ := by
  by_contra hne
  have hqq : q ≠ q₁ := fun e => S.P q hq (e ▸ q₁ψ)
  obtain ⟨X, qX, q₁X⟩ := Space.line_from_points q q₁ hqq
  have pX := Elements.Book11.proposition_13 q q₁ p X π
    ⟨Rq₁, Rp, parallel_same_side S.P' q₁ψ pψ, qX, q₁X⟩
  exact S.P q hq (Space.on_plane_of_in_plane q X ψ
    ⟨qX, Space.line_in_plane p q₁ X ψ ⟨hne, pX, q₁X, pψ, q₁ψ⟩⟩)

variable (hd : Space.dist q₁ q = Space.dist k o) {x : Space.Point}
  (Rx : RightToPlane x q π) (sx : x.sameSide t π)
include hd Rx sx

/-- A point above `q` lower than `ψ` is on the side of the base. -/
theorem below (hlt : Space.dist x q < Space.dist k o) : x.sameSide o ψ := by
  have hs : x.sameSide q₁ π :=
    Space.same_side_trans x t q₁ π ⟨sx, Space.same_side_symm q₁ t π (S.plane_side q₁ψ)⟩
  rcases above_le Rq₁ Rx hs (by linarith) with e | h
  · subst e; linarith
  · exact Space.same_side_trans x q o ψ
      ⟨Space.ray_same_side q₁ x q ψ ⟨h, q₁ψ, S.P q hq⟩, S.base_side hq⟩

omit hq in
/-- A point above `q` as high as `ψ` is `q₁`. -/
theorem at_level (he : Space.dist x q = Space.dist k o) : x = q₁ := by
  have hs : x.sameSide q₁ π :=
    Space.same_side_trans x t q₁ π ⟨sx, Space.same_side_symm q₁ t π (S.plane_side q₁ψ)⟩
  rcases above_le Rq₁ Rx hs (by linarith) with e | h
  · exact e
  · have h₁ := dist_between q₁ x q h
    have h₂ := dist_pos (Space.between_symm q₁ x q h).2.1
    linarith

/-- A point above `q` higher than `ψ` is on the side of `t`, above `q₁` for `ψ`. -/
theorem above (hgt : Space.dist k o < Space.dist x q) :
    x.sameSide t ψ ∧ RightToPlane x q₁ ψ ∧
      Space.dist x q₁ + Space.dist k o = Space.dist x q := by
  have hs : q₁.sameSide x π :=
    Space.same_side_trans q₁ t x π ⟨S.plane_side q₁ψ, Space.same_side_symm x t π sx⟩
  rcases above_le Rx Rq₁ hs (by linarith) with e | h
  · subst e; linarith
  have hxψ : ¬ x.onPlane ψ := fun h' => by
    have := S.level_unique hq q₁ψ Rq₁ h' Rx
    subst this; linarith
  have h₁ : ¬ x.sameSide q ψ := Space.between_opposite x q₁ q ψ ⟨h, q₁ψ, hxψ⟩
  have h₂ : ¬ x.sameSide o ψ := fun h' => h₁ (Space.same_side_trans x o q ψ
    ⟨h', Space.same_side_symm q o ψ (S.base_side hq)⟩)
  have hqq : q ≠ q₁ := fun e => S.P q hq (e ▸ q₁ψ)
  obtain ⟨X, qX, q₁X⟩ := Space.line_from_points q q₁ hqq
  have xX := Space.between_on_line_2 q q₁ x X ⟨(Space.between_symm x q₁ q h).1, qX, q₁X⟩
  refine ⟨Space.same_side_two x o t ψ ⟨hxψ, S.o_off, S.t_off, h₂, S.opp⟩,
    perp_of_parallel S.P Rq₁ q₁X qX q₁X q₁ψ xX (Space.between_symm x q₁ q h).2.1, ?_⟩
  have := dist_between x q₁ q h
  linarith

end

/-- Below a point `q₁` of `ψ`, its foot `q` on the base. -/
theorem foot (S : Slice t o k π ψ) {q₁ : Space.Point} (q₁ψ : q₁.onPlane ψ) :
    ∃ q, q.onPlane π ∧ RightToPlane q₁ q π ∧ Space.dist q₁ q = Space.dist k o ∧
      Space.dist k q₁ = Space.dist o q := by
  obtain ⟨q, Rq⟩ := Elements.Book11.proposition_11 q₁ π (S.P' q₁ q₁ψ)
  obtain ⟨q₂, q₂ψ, Rq₂, h₁, h₂⟩ := S.level Rq.1
  have := S.level_unique Rq.1 q₂ψ Rq₂ q₁ψ Rq
  subst this
  exact ⟨q, Rq.1, Rq, h₁, h₂⟩

/-- A point above `q₁` for `ψ`, on the side of `t`, is above `q` for the base. -/
theorem from_above (S : Slice t o k π ψ) {q q₁ x : Space.Point} (hq : q.onPlane π)
    (q₁ψ : q₁.onPlane ψ) (Rq₁ : RightToPlane q₁ q π) (Rx : RightToPlane x q₁ ψ)
    (sx : x.sameSide t ψ) :
    RightToPlane x q π ∧ x.sameSide t π ∧
      Space.dist x q = Space.dist x q₁ + Space.dist q₁ q := by
  have hqq : q ≠ q₁ := fun e => S.P q hq (e ▸ q₁ψ)
  obtain ⟨X, qX, q₁X⟩ := Space.line_from_points q q₁ hqq
  have Rq := perp_of_parallel S.P Rq₁ q₁X qX q₁X q₁ψ qX hqq
  obtain ⟨y, yX, hy, -⟩ := beyond_space q q₁ q q₁ X ⟨qX, q₁X, hqq, hqq⟩
  have hyq : y ≠ q₁ := (Space.between_symm q q₁ y hy).2.2.2.1.symm
  have Ry := RightToPlane.of_on_line q q₁ y X ψ ⟨Rq, qX, q₁X, yX, hyq⟩
  have hqt : ¬ q.sameSide t ψ := fun h' => S.opp (Space.same_side_trans o q t ψ
    ⟨Space.same_side_symm q o ψ (S.base_side hq), h'⟩)
  have h₁ : ¬ y.sameSide q ψ := fun h' =>
    Space.between_opposite q q₁ y ψ ⟨hy, q₁ψ, S.P q hq⟩ (Space.same_side_symm y q ψ h')
  have sy : y.sameSide t ψ := Space.same_side_two y q t ψ
    ⟨Ry.2.1, S.P q hq, S.t_off, h₁, hqt⟩
  have xX := Elements.Book11.proposition_13 q₁ y x X ψ
    ⟨Ry, Rx, Space.same_side_trans y t x ψ ⟨sy, Space.same_side_symm x t ψ sx⟩, q₁X, yX⟩
  have hqx : ¬ q.sameSide x ψ := fun h' => hqt (Space.same_side_trans q x t ψ ⟨h', sx⟩)
  obtain ⟨z, zψ, hz⟩ := Space.cross_plane q x ψ ⟨S.P q hq, Rx.2.1, hqx⟩
  have zX := Space.between_on_line_1 q z x X ⟨hz, qX, xX⟩
  have hzq : z = q₁ := by
    by_contra hne
    exact S.P q hq (Space.on_plane_of_in_plane q X ψ
      ⟨qX, Space.line_in_plane z q₁ X ψ ⟨hne, zX, q₁X, zψ, q₁ψ⟩⟩)
  subst hzq
  have hxq : x ≠ q := (Space.between_symm q z x hz).2.2.1.symm
  have Rxq := RightToPlane.of_on_line z q x X π ⟨Rq₁, q₁X, qX, xX, hxq⟩
  refine ⟨Rxq, Space.same_side_trans x z t π ⟨Space.same_side_symm z x π
    (Space.ray_same_side q z x π ⟨hz, hq, Rxq.2.1⟩), S.plane_side zψ⟩, ?_⟩
  have := dist_between q z x hz
  rw [Space.dist_symm x q, Space.dist_symm x z, Space.dist_symm z q]
  linarith

end Slice

/-- Two straight lines of a plane through a point of it. -/
theorem exists_two_lines {π : Space.Plane} {o : Space.Point} (ho : o.onPlane π) :
    ∃ (d e : Space.Point) (AD AE : Space.Line), o.onLine AD ∧ d.onLine AD ∧
      o.onLine AE ∧ e.onLine AE ∧ o ≠ d ∧ o ≠ e ∧ AD ≠ AE ∧ AD.inPlane π ∧
      AE.inPlane π := by
  obtain ⟨o', oo⟩ := Space.pull_point o π ho
  obtain ⟨d', hd'⟩ := distinct_points o'
  obtain ⟨L, hL⟩ := line_from_points o' d' hd'
  obtain ⟨e', -, he', -⟩ := exists_opposite L
  have hoe : o' ≠ e' := fun h => he' (h ▸ hL.1)
  obtain ⟨M, hM⟩ := line_from_points o' e' hoe
  obtain ⟨d, od⟩ := Space.push_point d' π
  obtain ⟨e, oe⟩ := Space.push_point e' π
  obtain ⟨AD, oAD⟩ := Space.push_line L π
  obtain ⟨AE, oAE⟩ := Space.push_line M π
  refine ⟨d, e, AD, AE, oo.push_on oAD hL.1, od.push_on oAD hL.2, oo.push_on oAE hM.1,
    oe.push_on oAE hM.2,
    fun h => hd' (Space.over_inj π o' d' o ⟨oo, h ▸ od⟩),
    fun h => hoe (Space.over_inj π o' e' o ⟨oo, h ▸ oe⟩),
    fun h => he' (oe.pull_on oAD (h ▸ Space.over_on_line π e' M e AE ⟨oe, oAE, hM.2⟩)),
    Space.over_line_in_plane π L AD oAD, Space.over_line_in_plane π M AE oAE⟩

/-- Through a point `k` of the axis, a plane parallel to the base [Props. 1.31, 11.15]. -/
theorem exists_slice {t o k : Space.Point} {π : Space.Plane} (R : RightToPlane t o π)
    (hk : Space.between o k t) : ∃ ψ, Slice t o k π ψ := by
  obtain ⟨d, e, AD, AE, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_two_lines R.1
  have hko : k ≠ o := (Space.between_symm o k t hk).2.1.symm
  have hto : t ≠ o := R.ne
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨hk, oT, tT⟩
  have Rk := RightToPlane.of_on_line t o k T π ⟨R, tT, oT, kT, hko⟩
  obtain ⟨ψ, kψ, P⟩ := Elements.Book11.parallel_plane k o d e AD AE π
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Rk.2.1⟩
  exact ⟨ψ, ⟨R, fun p h h' => P p h' h, kψ, hk⟩⟩

/-- The upright solid on the whole plane, as high as `k`: the points between the base and
the parallel plane through `k` (`Slice.below`, `Slice.above`). -/
theorem slab_eq {t o k : Space.Point} {π ψ : Space.Plane} (S : Slice t o k π ψ) :
    columnOver π t (Space.dist k o) Set.univ = halfSpace π t ∩ halfSpace ψ o := by
  apply Set.Subset.antisymm
  · rintro p ⟨q, ⟨q', -, oq⟩, rfl | ⟨Rp, sp, hle⟩⟩
    · have hq := Space.over_on_plane π q' p oq
      exact ⟨Or.inl hq, Or.inr (S.base_side hq)⟩
    · have hq := Space.over_on_plane π q' q oq
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level hq
      refine ⟨Or.inr sp, ?_⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr (S.below hq q₁ψ Rq₁ hd Rp sp h)
      · exact Or.inl (S.at_level q₁ψ Rq₁ hd Rp sp h ▸ q₁ψ)
  · rintro p ⟨hπ | hπ, hψ⟩
    · obtain ⟨p', op⟩ := Space.pull_point p π hπ
      exact ⟨p, ⟨p', trivial, op⟩, Or.inl rfl⟩
    · obtain ⟨q, Rq⟩ := Elements.Book11.proposition_11 p π (Space.same_side_not_on p t π hπ).1
      obtain ⟨q', oq⟩ := Space.pull_point q π Rq.1
      refine ⟨q, ⟨q', trivial, oq⟩, Or.inr ⟨Rq, hπ, ?_⟩⟩
      by_contra hlt
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level Rq.1
      obtain ⟨st, -, -⟩ := S.above Rq.1 q₁ψ Rq₁ hd Rq hπ (not_le.mp hlt)
      rcases hψ with h | h
      · exact (Space.same_side_not_on p t ψ st).1 h
      · exact S.opp (Space.same_side_trans o p t ψ ⟨Space.same_side_symm p o ψ h, st⟩)

end Elements.Book12
