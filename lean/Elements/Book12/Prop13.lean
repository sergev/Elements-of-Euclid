import Elements.Book12.Prop12

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

open Elements.Book5 Elements.Book6 Elements.Book11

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
  have hab : a ≠ b := fun e => R.2.1 (e ▸ R.1)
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

/-- The points of a circle placed on a plane are those no further from the centre than
the radius. -/
theorem mem_placed_disc {π : Space.Plane} {o' e' : Point} {α : Circle} {o : Space.Point}
    (ho : o'.isCentre α) (oo : π.over o' o) (he : e'.onCircle α) {q : Space.Point} :
    q ∈ placed π (disc α) ↔ q.onPlane π ∧ Space.dist o q ≤ |(o'─e')| := by
  constructor
  · rintro ⟨q', hq', oq⟩
    rw [Space.over_dist π o' q' o q ⟨oo, oq⟩]
    exact ⟨Space.over_on_plane π q' q oq, disc_dist o' e' q' α ⟨ho, he, hq'⟩⟩
  · rintro ⟨hq, hle⟩
    obtain ⟨q', oq⟩ := Space.pull_point q π hq
    rw [Space.over_dist π o' q' o q ⟨oo, oq⟩] at hle
    refine ⟨q', ?_, oq⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl (by euclid_finish)
    · exact Or.inr (by euclid_finish)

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
  have hto : t ≠ o := fun e => R.2.1 (e ▸ R.1)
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
  have := pgram_sides o' q' k' q₁' M' N' T' Q' ⟨
    Space.over_on_line' ρ o' M' o M ⟨oo, oM, oM'⟩,
    Space.over_on_line' ρ q' M' q M ⟨oq, oM, qM⟩,
    Space.over_on_line' ρ k' N' k N ⟨ok, oN, kN⟩,
    Space.over_on_line' ρ q₁' N' q₁ N ⟨oq₁, oN, q₁N⟩,
    Space.over_on_line' ρ o' T' o T ⟨oo, oT', oT⟩,
    Space.over_on_line' ρ k' T' k T ⟨ok, oT', kT⟩,
    Space.over_on_line' ρ q' Q' q Q ⟨oq, oQ', qQ⟩,
    Space.over_on_line' ρ q₁' Q' q₁ Q ⟨oq₁, oQ', q₁Q⟩,
    fun e => hqo (Space.over_unique ρ o' q o ⟨e ▸ oq, oo⟩),
    fun e => hq₁q (Space.over_unique ρ q' q₁ q ⟨e ▸ oq₁, oq⟩),
    fun e => hko (Space.over_unique ρ o' k o ⟨e ▸ ok, oo⟩),
    fun h => hTQ o oT (Space.over_on_line ρ o' Q' o Q ⟨oo, oQ', h⟩),
    fun h => hTQ k kT (Space.over_on_line ρ k' Q' k Q ⟨ok, oQ', h⟩), p₁, p₂⟩
  rw [← Space.over_dist ρ o' q' o q ⟨oo, oq⟩, ← Space.over_dist ρ k' q₁' k q₁ ⟨ok, oq₁⟩,
    ← Space.over_dist ρ o' k' o k ⟨oo, ok⟩,
    ← Space.over_dist ρ q' q₁' q q₁ ⟨oq, oq₁⟩] at this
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

/-- The cylinder cut by `ψ`: on the side of the base, the cylinder `ko`; on the side of
`t`, the cylinder `tk` on the circle `β` of `ψ`, equal to the base. -/
theorem cut (S : Slice t o k π ψ) {o' : Point} {α : Circle} (C : Cone t o π o' α) :
    ∃ (k' : Point) (β : Circle), Cone t k ψ k' β ∧
      (∃ e' f' : Point, e'.onCircle α ∧ f'.onCircle β ∧ |(o'─e')| = |(k'─f')|) ∧
      cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α ∧
      cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β := by
  obtain ⟨ho, oo, R⟩ := C
  obtain ⟨e', he⟩ := exists_point_on_circle α
  obtain ⟨e, oe⟩ := Space.push_point e' π
  obtain ⟨e₁, e₁ψ, -, -, he₁⟩ := S.level (Space.over_on_plane π e' e oe)
  obtain ⟨k', ok⟩ := Space.pull_point k ψ S.kψ
  obtain ⟨f', of⟩ := Space.pull_point e₁ ψ e₁ψ
  have hr : |(k'─f')| = |(o'─e')| := by
    rw [← Space.over_dist ψ k' f' k e₁ ⟨ok, of⟩, ← Space.over_dist π o' e' o e ⟨oo, oe⟩,
      he₁]
  have hoe : o' ≠ e' := by euclid_finish
  have hkf : k' ≠ f' := fun h => by
    have h₁ : |(k'─f')| = 0 := zero_segment_onlyif k' f' h
    have h₂ : 0 < size (o'─e') := size_segment_pos.mpr hoe
    rw [size_segment] at h₂
    linarith
  obtain ⟨β, hβ⟩ := circle_from_points k' f' hkf
  have hk' : k'.isCentre β := hβ.1
  have hf' : f'.onCircle β := hβ.2
  have hto : t ≠ o := fun e => R.2.1 (e ▸ R.1)
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨S.hk, oT, tT⟩
  have htk : t ≠ k := (Space.between_symm o k t S.hk).2.2.2.1.symm
  have Rt := perp_of_parallel S.P R tT oT kT S.kψ tT htk
  have dH := dist_between o k t S.hk
  have dsym₁ := Space.dist_symm o k
  have dsym₂ := Space.dist_symm k t
  have dsym₃ := Space.dist_symm o t
  have mα := fun {q : Space.Point} => mem_placed_disc (q := q) ho oo he
  have mβ := fun {q : Space.Point} => mem_placed_disc (q := q) hk' ok hf'
  refine ⟨k', β, ⟨hk', ok, Rt⟩, ⟨e', f', he, hf', hr.symm⟩, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨q, hqm, hpq⟩, hH⟩
      have hq := (mα.mp hqm).1
      refine ⟨q, hqm, ?_⟩
      rcases hpq with rfl | ⟨Rp, sp, -⟩
      · exact Or.inl rfl
      refine Or.inr ⟨Rp, Space.same_side_trans p t k π
        ⟨sp, Space.same_side_symm k t π S.k_side⟩, ?_⟩
      by_contra hgt
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level hq
      obtain ⟨sp', -, -⟩ := S.above hq q₁ψ Rq₁ hd Rp sp (lt_of_not_ge hgt)
      rcases hH with h | h
      · exact (Space.same_side_not_on p t ψ sp').1 h
      · exact S.opp (Space.same_side_trans o p t ψ ⟨Space.same_side_symm p o ψ h, sp'⟩)
    · rintro ⟨q, hqm, hpq⟩
      have hq := (mα.mp hqm).1
      rcases hpq with rfl | ⟨Rp, sp, hle⟩
      · exact ⟨⟨p, hqm, Or.inl rfl⟩, Or.inr (S.base_side hq)⟩
      have sp' := Space.same_side_trans p k t π ⟨sp, S.k_side⟩
      refine ⟨⟨q, hqm, Or.inr ⟨Rp, sp', by linarith [Space.dist_nonneg k t]⟩⟩, ?_⟩
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level hq
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr (S.below hq q₁ψ Rq₁ hd Rp sp' h)
      · rw [S.at_level q₁ψ Rq₁ hd Rp sp' h]
        exact Or.inl q₁ψ
  · ext p
    constructor
    · rintro ⟨⟨q, hqm, hpq⟩, hT⟩
      obtain ⟨hq, hoq⟩ := mα.mp hqm
      rcases hpq with rfl | ⟨Rp, sp, hle⟩
      · exfalso
        rcases hT with h | h
        · exact S.P p hq h
        · exact S.opp (Space.same_side_trans o p t ψ
            ⟨Space.same_side_symm p o ψ (S.base_side hq), h⟩)
      obtain ⟨q₁, q₁ψ, Rq₁, hd, hkq⟩ := S.level hq
      have hq₁m : q₁ ∈ placed ψ (disc β) := mβ.mpr ⟨q₁ψ, by linarith⟩
      rcases lt_trichotomy (Space.dist p q) (Space.dist k o) with h | h | h
      · exfalso
        have := S.below hq q₁ψ Rq₁ hd Rp sp h
        rcases hT with h' | h'
        · exact (Space.same_side_not_on p o ψ this).1 h'
        · exact S.opp (Space.same_side_trans o p t ψ
            ⟨Space.same_side_symm p o ψ this, h'⟩)
      · exact ⟨q₁, hq₁m, Or.inl (S.at_level q₁ψ Rq₁ hd Rp sp h)⟩
      · obtain ⟨sp', Rp', hd'⟩ := S.above hq q₁ψ Rq₁ hd Rp sp h
        exact ⟨q₁, hq₁m, Or.inr ⟨Rp', sp', by linarith⟩⟩
    · rintro ⟨q₁, hq₁m, hp⟩
      obtain ⟨q₁ψ, hkq₁⟩ := mβ.mp hq₁m
      obtain ⟨q, hq, Rq₁, hd, hkq⟩ := S.foot q₁ψ
      have hqm : q ∈ placed π (disc α) := mα.mpr ⟨hq, by linarith⟩
      rcases hp with rfl | ⟨Rp, sp, hle⟩
      · exact ⟨⟨q, hqm, Or.inr ⟨Rq₁, S.plane_side q₁ψ,
          by linarith [Space.dist_nonneg k t]⟩⟩, Or.inl q₁ψ⟩
      obtain ⟨Rpq, sp', hdp⟩ := S.from_above hq q₁ψ Rq₁ Rp sp
      exact ⟨⟨q, hqm, Or.inr ⟨Rpq, sp', by linarith⟩⟩, Or.inr sp⟩

/-- The cylinder is its parts cut by `ψ` together (`volume_cut`). -/
theorem cut_volume (S : Slice t o k π ψ) {o' : Point} {α : Circle} (C : Cone t o π o' α)
    {β : Circle}
    (h₁ : cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α)
    (h₂ : cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β) :
    volumeOf (cylinder t o π α) =
      volumeOf (cylinder k o π α) + volumeOf (cylinder t k ψ β) := by
  rw [← h₁, ← h₂]
  exact volume_cut _ ψ o t (sbounded_columnOver (bounded_disc C.1) π t _) S.o_off S.t_off
    S.opp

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
  refine ⟨d, e, AD, AE, Space.over_on_line π o' L o AD ⟨oo, oAD, hL.1⟩,
    Space.over_on_line π d' L d AD ⟨od, oAD, hL.2⟩,
    Space.over_on_line π o' M o AE ⟨oo, oAE, hM.1⟩,
    Space.over_on_line π e' M e AE ⟨oe, oAE, hM.2⟩,
    fun h => hd' (Space.over_inj π o' d' o ⟨oo, h ▸ od⟩),
    fun h => hoe (Space.over_inj π o' e' o ⟨oo, h ▸ oe⟩),
    fun h => he' (Space.over_on_line' π e' L e AD ⟨oe, oAD,
      h ▸ Space.over_on_line π e' M e AE ⟨oe, oAE, hM.2⟩⟩),
    Space.over_line_in_plane π L AD oAD, Space.over_line_in_plane π M AE oAE⟩

/-- Through a point `k` of the axis, a plane parallel to the base [Props. 1.31, 11.15]. -/
theorem exists_slice {t o k : Space.Point} {π : Space.Plane} (R : RightToPlane t o π)
    (hk : Space.between o k t) : ∃ ψ, Slice t o k π ψ := by
  obtain ⟨d, e, AD, AE, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_two_lines R.1
  have hko : k ≠ o := (Space.between_symm o k t hk).2.1.symm
  have hto : t ≠ o := fun e => R.2.1 (e ▸ R.1)
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨hk, oT, tT⟩
  have Rk := RightToPlane.of_on_line t o k T π ⟨R, tT, oT, kT, hko⟩
  obtain ⟨ψ, kψ, P⟩ := Elements.Book11.parallel_plane k o d e AD AE π
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Rk.2.1⟩
  exact ⟨ψ, ⟨R, fun p h h' => P p h' h, kψ, hk⟩⟩

/-- Squares on equal straight lines are equal [Prop. 6.20]. -/
theorem squares_equal : ∀ (b d x y f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF ∧ |(b─d)| = |(f─h)| →
    size (□b:d:x:y) = size (□f:h:z:u) := by
  rintro b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂, e⟩
  have r₁ := squares_ratio b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂⟩
  have r₂ := squares_ratio f h z u b d x y FH HZ ZU UF BD DX XY YB ⟨S₂, S₁⟩
  have e' : size (d─x) = size (h─z) := by
    show |(d─x)| = |(h─z)|
    rw [← S₁.2.1, ← S₂.2.1, e]
  rcases lt_trichotomy (size (□b:d:x:y)) (size (□f:h:z:u)) with l | l | l
  · exact absurd e' (ne_of_lt (r₂.lt l))
  · exact l
  · exact absurd e' (ne_of_gt (r₁.lt l))

/-- Circles with equal radii are equal (Def. 3.1): as the squares on the diameters
[Prop. 12.2]. -/
theorem discs_equal : ∀ (o e p f : Point) (α β : Circle),
    o.isCentre α ∧ e.onCircle α ∧ p.isCentre β ∧ f.onCircle β ∧ |(o─e)| = |(p─f)| →
    areaOf (disc α) = areaOf (disc β) := by
  rintro o e p f α β ⟨ho, he, hp, hf, hr⟩
  obtain ⟨b, d, x, y, BD, DX, XY, YB, hb, hd, hbd, S₁⟩ := exists_square_on_diameter o α ho
  obtain ⟨f', h, z, u, FH, HZ, ZU, UF, hf', hh, hfh, S₂⟩ :=
    exists_square_on_diameter p β hp
  have e₁ : |(b─d)| = |(f'─h)| := by
    have : |(b─d)| = |(o─e)| + |(o─e)| := by euclid_finish
    have : |(f'─h)| = |(p─f)| + |(p─f)| := by euclid_finish
    linarith
  have r := proposition_2 α β o b d x y p f' h z u BD DX XY YB FH HZ ZU UF
    ⟨ho, hb, hd, hbd, hp, hf', hh, hfh, S₁, S₂⟩
  have := squares_equal b d x y f' h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂, e₁⟩
  exact Proportional.eq_of_eq r.symm this

/-- Cylinders on equal bases with equal heights are equal [Prop. 12.11]. -/
theorem cylinders_equal {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point}
    {α β : Circle} (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hh : Space.dist t o = Space.dist t₁ o₁) (hb : areaOf (disc α) = areaOf (disc β)) :
    volumeOf (cylinder t o π α) = volumeOf (cylinder t₁ o₁ ρ β) :=
  Proportional.eq_of_eq (proposition_11 t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂, hh⟩).2 hb

/-- The upright solid depends only on the side of the base. -/
theorem columnOver_side {π : Space.Plane} {s s' : Space.Point} (h : s.sameSide s' π)
    (x : ℝ) (R : Set Point) : columnOver π s x R = columnOver π s' x R := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl | ⟨Rp, sp, hle⟩⟩
    · exact ⟨_, hq, Or.inl rfl⟩
    · exact ⟨q, hq, Or.inr ⟨Rp, Space.same_side_trans p s s' π ⟨sp, h⟩, hle⟩⟩
  · rintro ⟨q, hq, rfl | ⟨Rp, sp, hle⟩⟩
    · exact ⟨_, hq, Or.inl rfl⟩
    · exact ⟨q, hq, Or.inr ⟨Rp, Space.same_side_trans p s' s π
        ⟨sp, Space.same_side_symm s s' π h⟩, hle⟩⟩


section
variable {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}

/-- The volume of the upright solid on the base `α` of the height `x`, on the side of
`t`. -/
noncomputable def cylV (π : Space.Plane) (t : Space.Point) (α : Circle) (x : ℝ) : ℝ :=
  volumeOf (columnOver π t x (disc α))

/-- A cylinder on `α` with the axis `po` is the upright solid of that height. -/
theorem cylinder_eq {p : Space.Point} (hp : p.sameSide t π) :
    volumeOf (cylinder p o π α) = cylV π t α (Space.dist p o) := by
  unfold cylinder cylV
  rw [columnOver_side hp]

/-- A cylinder is a magnitude. -/
theorem cylinder_pos (C : Cone t o π o' α) : 0 < volumeOf (cylinder t o π α) := by
  obtain ⟨u, ou⟩ := exists_lift π (stages C.1 0).v
  obtain ⟨hp, -⟩ := pyramids_as_circles C C rfl 0 ou ou
  have := cylinder_stage C 0 u ou
  linarith

/-- Cylinders on the base `α` laid one on another, with the axes `oK`, `KT`: the cylinder
`oT` is the two together, and the cylinder `KT` is the cylinder `oS` of the same height
[Prop. 12.11]. -/
theorem stack (C : Cone t o π o' α) {K T S : Space.Point} (hKT : Space.between o K T)
    (RT : RightToPlane T o π) (sT : T.sameSide t π) (RS : RightToPlane S o π)
    (sS : S.sameSide t π) (hS : Space.dist S o = Space.dist T K) :
    cylV π t α (Space.dist T o) =
      cylV π t α (Space.dist K o) + cylV π t α (Space.dist S o) := by
  obtain ⟨ψ, Sl⟩ := exists_slice RT hKT
  have CT : Cone T o π o' α := ⟨C.1, C.2.1, RT⟩
  obtain ⟨k', β, CB, ⟨e', f', he, hf, hr⟩, h₁, h₂⟩ := Sl.cut CT
  have V := Sl.cut_volume CT h₁ h₂
  have E := cylinders_equal CB ⟨C.1, C.2.1, RS⟩ (by rw [hS, Space.dist_symm T K])
    (discs_equal k' f' o' e' β α ⟨CB.1, hf, C.1, he, hr.symm⟩)
  have sK : K.sameSide t π := Space.same_side_trans K T t π ⟨Sl.k_side, sT⟩
  rw [cylinder_eq sT, cylinder_eq sK, E, cylinder_eq sS] at V
  exact V

/-- The cylinders on `α` of the axes `oa` taken `m` times: the cylinder `m` times
[Prop. 12.11]. -/
theorem multiples (C : Cone t o π o' α) {a : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) : ∀ m : ℕ+, ∃ p : Space.Point, RightToPlane p o π ∧
      p.sameSide t π ∧ Space.dist p o = m * Space.dist a o ∧
      cylV π t α (Space.dist p o) = m * cylV π t α (Space.dist a o) := by
  intro m
  induction m using PNat.recOn with
  | one => exact ⟨a, Ra, sa, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨p, Rp, sp, hd, hV⟩ := ih
    have hpo : p ≠ o := fun e => Rp.2.1 (e ▸ Rp.1)
    have hao : a ≠ o := fun e => Ra.2.1 (e ▸ Ra.1)
    obtain ⟨Y, oY, pY⟩ := Space.line_from_points o p hpo.symm
    obtain ⟨z, zY, hz, hzd⟩ := beyond_space o p a o Y ⟨oY, pY, hpo.symm, hao⟩
    have hzo : z ≠ o := (Space.between_symm o p z hz).2.2.1.symm
    have Rz := RightToPlane.of_on_line p o z Y π ⟨Rp, pY, oY, zY, hzo⟩
    have sz : z.sameSide t π := Space.same_side_trans z p t π
      ⟨Space.same_side_symm p z π (Space.ray_same_side o p z π ⟨hz, Rp.1, Rz.2.1⟩), sp⟩
    have st := stack C hz Rz sz Ra sa (by rw [Space.dist_symm z p, hzd])
    have d₁ := dist_between o p z hz
    refine ⟨z, Rz, sz, ?_, ?_⟩
    · rw [Space.dist_symm z o, ← d₁, Space.dist_symm o p, hd, hzd]
      push_cast; ring
    · rw [st, hV]; push_cast; ring

/-- The higher cylinder on `α` is the greater. -/
theorem cylV_lt (C : Cone t o π o' α) {a b : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) (Rb : RightToPlane b o π) (sb : b.sameSide t π)
    (h : Space.dist a o < Space.dist b o) :
    cylV π t α (Space.dist a o) < cylV π t α (Space.dist b o) := by
  rcases above_le Rb Ra
    (Space.same_side_trans a t b π ⟨sa, Space.same_side_symm b t π sb⟩) h.le with e | hab
  · subst e; exact absurd h (lt_irrefl _)
  have hba : b ≠ a := (Space.between_symm b a o hab).2.1
  obtain ⟨S, RS, sS, hS⟩ := raise Ra.1 C.2.2.2.1 hba
  have st := stack C (Space.between_symm b a o hab).1 Rb sb RS sS
    (by rw [hS, Space.dist_symm b a])
  have := cylinder_pos (⟨C.1, C.2.1, RS⟩ : Cone S o π o' α)
  rw [cylinder_eq sS] at this
  linarith

/-- Cylinders on the same base are as their axes [Def. 5.5]: the axes and the cylinders
taken any number of times are the cylinders on the axes taken so many times
(`multiples`), and the greater axis has the greater cylinder (`cylV_lt`). -/
theorem axes_ratio (C : Cone t o π o' α) {a b : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) (Rb : RightToPlane b o π) (sb : b.sameSide t π) :
    cylinder a o π α ∶ cylinder b o π α ∷ seg a o ∶ seg b o := by
  have pa := cylinder_pos (⟨C.1, C.2.1, Ra⟩ : Cone a o π o' α)
  have pb := cylinder_pos (⟨C.1, C.2.1, Rb⟩ : Cone b o π o' α)
  have qa := dist_pos (fun e : a = o => Ra.2.1 (e ▸ Ra.1))
  have qb := dist_pos (fun e : b = o => Rb.2.1 (e ▸ Rb.1))
  have ea := cylinder_eq (o := o) (α := α) sa
  have eb := cylinder_eq (o := o) (α := α) sb
  refine Proportional.symm ⟨qa, qb, pa, pb, Elements.Book6.proportion_of_val ?_ ?_ ?_⟩
  · intro m n h
    show (n : ℝ) * volumeOf (cylinder b o π α) < m * volumeOf (cylinder a o π α)
    have h : (n : ℝ) * Space.dist b o < m * Space.dist a o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq]
    exact cylV_lt C Rq sq Rp sp (by rw [hp, hq]; exact h)
  · intro m n h
    show (m : ℝ) * volumeOf (cylinder a o π α) = n * volumeOf (cylinder b o π α)
    have h : (m : ℝ) * Space.dist a o = n * Space.dist b o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq, hp, hq, h]
  · intro m n h
    show (m : ℝ) * volumeOf (cylinder a o π α) < n * volumeOf (cylinder b o π α)
    have h : (m : ℝ) * Space.dist a o < n * Space.dist b o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq]
    exact cylV_lt C Rp sp Rq sq (by rw [hp, hq]; exact h)

end

/--
If a cylinder is cut by a plane which is parallel to the opposite planes, then as the
cylinder is to the cylinder, so the axis to the axis. The cylinder has the axis `to` on
the circle `α` of `π`, and `ψ`, parallel to `π`, meets the axis at `k`: on the side of
the base it leaves the cylinder `ko` on `α`, on the side of `t` the cylinder `tk` on a
circle `β` of `ψ` equal to `α` (`Slice.cut`). Let axes equal to `ok` be laid along the
axis any number of times, and cylinders conceived on them (`multiples`): they are equal
to one another, having the same height and equal bases [Prop. 12.11], so the cylinder on
the axis taken so many times is so many times the cylinder `ko`; and likewise for `kt`,
the cylinder `tk` being the cylinder on `α` of the same height [Prop. 12.11]. And as
axis exceeds axis, so cylinder exceeds cylinder (`cylV_lt`); so as the axis `ok` is to
`kt`, so the cylinder to the cylinder [Def. 5.5, `axes_ratio`].
-/
theorem proposition_13 : ∀ (t o k : Space.Point) (π ψ : Space.Plane) (o' : Point)
    (α : Circle), Cone t o π o' α ∧ ParallelPlanes π ψ ∧ k.onPlane ψ ∧
    Space.between o k t →
    ∃ (k' : Point) (β : Circle), Cone t k ψ k' β ∧
      cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α ∧
      cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β ∧
      cylinder k o π α ∶ cylinder t k ψ β ∷ seg o k ∶ seg k t := by
  rintro t o k π ψ o' α ⟨C, P, kψ, hk⟩
  have Sl : Slice t o k π ψ := ⟨C.2.2, P, kψ, hk⟩
  obtain ⟨k', β, CB, ⟨e', f', he, hf, hr⟩, h₁, h₂⟩ := Sl.cut C
  refine ⟨k', β, CB, h₁, h₂, ?_⟩
  have hko : k ≠ o := (Space.between_symm o k t hk).2.1.symm
  have hto : t ≠ o := fun e => C.2.2.2.1 (e ▸ C.2.2.1)
  have htk : t ≠ k := (Space.between_symm o k t hk).2.2.2.1.symm
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨hk, oT, tT⟩
  have Rk := RightToPlane.of_on_line t o k T π ⟨C.2.2, tT, oT, kT, hko⟩
  -- the cylinder `tk` is the cylinder `so` on `α` of the same height [Prop. 12.11]
  obtain ⟨s, Rs, ss, hs⟩ := raise C.2.2.1 C.2.2.2.1 htk
  have E := cylinders_equal CB ⟨C.1, C.2.1, Rs⟩ hs.symm
    (discs_equal k' f' o' e' β α ⟨CB.1, hf, C.1, he, hr.symm⟩)
  exact Proportional.of_size (axes_ratio C Rk Sl.k_side Rs ss) rfl E.symm
    (Space.dist_symm k o)
    (by show Space.dist s o = Space.dist k t; rw [hs, Space.dist_symm])

end Elements.Book12
