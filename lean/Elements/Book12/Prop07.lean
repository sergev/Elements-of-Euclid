import Elements.Book12.Prop06

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- A parallelogram `abcd` of space is in one plane, and its diagonal `ac` bisects it
[Prop. 1.34]; no three of its angles are on a straight line. -/
theorem _root_.Elements.Book11.IsPgram.half {a b c d : Space.Point}
    (P : IsPgram a b c d) :
    ∃ (π : Space.Plane) (AB AD : Space.Line), a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧
      d.onPlane π ∧ a.onLine AB ∧ b.onLine AB ∧ a.onLine AD ∧ d.onLine AD ∧ a ≠ b ∧
      a ≠ d ∧ ¬ d.onLine AB ∧ ¬ c.onLine AB ∧ ¬ b.onLine AD ∧ ¬ c.onLine AD ∧
      Space.area a b c = Space.area a c d := by
  obtain ⟨AB, DC, AD, BC, ha, hb, hd, hc, ha', hd', hb', hc', ⟨π, hAB, hDC, h₁⟩,
    ⟨σ, -, -, h₂⟩⟩ := P
  have hab : a ≠ b := fun e => h₂ a ha' (e ▸ hb')
  have had : a ≠ d := fun e => h₁ a ha (e ▸ hd)
  have hbc : b ≠ c := fun e => h₁ b hb (e ▸ hc)
  have aπ := Space.on_plane_of_in_plane a AB π ⟨ha, hAB⟩
  have bπ := Space.on_plane_of_in_plane b AB π ⟨hb, hAB⟩
  have cπ := Space.on_plane_of_in_plane c DC π ⟨hc, hDC⟩
  have dπ := Space.on_plane_of_in_plane d DC π ⟨hd, hDC⟩
  have hAD := Space.line_in_plane a d AD π ⟨had, ha', hd', aπ, dπ⟩
  have hBC := Space.line_in_plane b c BC π ⟨hbc, hb', hc', bπ, cπ⟩
  obtain ⟨-, -, h⟩ := proposition_1_34 a b c d AB DC AD BC π
    ⟨ha, hb, hd, hc, ha', hd', hb', hc', hab, had, hAB, hDC, hAD, hBC, h₁, h₂⟩
  exact ⟨π, AB, AD, aπ, bπ, cπ, dπ, ha, hb, ha', hd', hab, had, fun h => h₁ d h hd,
    fun h => h₁ c h hc, fun h => h₂ b h hb', fun h => h₂ c h hc', h⟩

section
variable {X Y Z W : Type} {K L : Type} [Magnitude K] [Kind K] [Magnitude L] [Kind L]
  [Figure X K] [Figure Y K] [Figure Z L] [Figure W L]

/-- If the first is equal to the second, the third is equal to the fourth (Def. 5.5). -/
theorem Proportional.eq_of_eq {p : X} {q : Y} {r : Z} {s : W} (h : p ∶ q ∷ r ∶ s)
    (e : size p = size q) : size r = size s := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  have := (H.eq 1 1).mp
    (by rw [Magnitude.one_mult, Magnitude.one_mult]; exact mag_congr e)
  rw [Magnitude.one_mult, Magnitude.one_mult] at this
  exact mag_inj.mp this

end

/-- The perpendicular from a point `a` to a plane `π` it is not in [Prop. 11.11]. -/
theorem exists_height {a : Space.Point} {π : Space.Plane} (h : ¬ a.onPlane π) :
    ∃ t, ApexHeight a π t := by
  obtain ⟨q, R⟩ := proposition_11 a π h
  exact ⟨_, q, R, rfl⟩

/--
Any prism having a triangular base is divided into three pyramids equal to one another,
having triangular bases. The prism `abc`-`def` (`d`, `e`, `f` over `a`, `b`, `c`) is the
pyramids `abcf`, `abef`, `adef` (Book 11's `prism`): Euclid's three, `ABDC`, `DEBC`,
`EBCD`, with the triangles `abc`, `def` exchanged. The triangles `bcf`, `bfe` are halves
of the parallelogram `bcfe` [Prop. 1.34], so the pyramids on them with the apex `a` are
equal [Prop. 12.5]; likewise those on `abe`, `aed`, halves of `abed`, with the apex `f`.
-/
theorem proposition_7 : ∀ (a b c d e f : Space.Point) (π : Space.Plane),
    IsPrism a b c d e f π →
    size (prism a b c d e f) = size (pyramid a b c f) + size (pyramid a b e f) +
      size (pyramid a d e f) ∧
    size (pyramid a b c f) = size (pyramid a b e f) ∧
    size (pyramid a b e f) = size (pyramid a d e f) := by
  rintro a b c d e f π ⟨P₁, P₂, P₃, ha, hb, hc, S⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨σ, AB, AD, aσ, bσ, eσ, dσ, aAB, bAB, aAD, dAD, hab, had, dAB, eAB, bAD, eAD,
    k₁⟩ := P₁.half
  obtain ⟨τ, BC, BE, bτ, cτ, fτ, eτ, bBC, cBC, bBE, eBE, hbc, hbe, eBC, fBC, cBE, fBE,
    k₂⟩ := P₂.half
  obtain ⟨υ, AC, AD', aυ, cυ, fυ, dυ, aAC, cAC, aAD', dAD', hac, -, dAC, fAC, cAD, fAD,
    -⟩ := P₃.half
  have dπ : ¬ d.onPlane π := fun h => S π h ha hb hc
  -- the triangle `abc`
  have aBC : ¬ a.onLine BC := fun h => by
    obtain ⟨χ, hχ, dχ⟩ := Space.plane_from_line BC d
    exact S χ dχ (Space.on_plane_of_in_plane a BC χ ⟨h, hχ⟩)
      (Space.on_plane_of_in_plane b BC χ ⟨bBC, hχ⟩)
      (Space.on_plane_of_in_plane c BC χ ⟨cBC, hχ⟩)
  have cAB : ¬ c.onLine AB := fun h => by
    obtain ⟨χ, hχ, dχ⟩ := Space.plane_from_line AB d
    exact S χ dχ (Space.on_plane_of_in_plane a AB χ ⟨aAB, hχ⟩)
      (Space.on_plane_of_in_plane b AB χ ⟨bAB, hχ⟩)
      (Space.on_plane_of_in_plane c AB χ ⟨h, hχ⟩)
  -- `e`, `f` are not in the plane of `abc`
  have eπ : ¬ e.onPlane π := fun h =>
    dπ (Space.plane_unique a b e AB σ π ⟨hab, aAB, bAB, eAB, aσ, bσ, eσ, ha, hb, h⟩ ▸ dσ)
  have fπ : ¬ f.onPlane π := fun h =>
    dπ (Space.plane_unique a c f AC υ π ⟨hac, aAC, cAC, fAC, aυ, cυ, fυ, ha, hc, h⟩ ▸ dυ)
  -- `a` is not in the plane of `bcfe`, nor `f` in the plane of `abed`
  have aτ : ¬ a.onPlane τ := fun h =>
    eπ (Space.plane_unique b c a BC τ π ⟨hbc, bBC, cBC, aBC, bτ, cτ, h, hb, hc, ha⟩ ▸ eτ)
  have fσ : ¬ f.onPlane σ := fun h => by
    have := Space.plane_unique a d f AD' σ υ
      ⟨had, aAD', dAD', fAD, aσ, dσ, h, aυ, dυ, fυ⟩
    have cσ : c.onPlane σ := this ▸ cυ
    exact dπ (Space.plane_unique a b c AB σ π
      ⟨hab, aAB, bAB, cAB, aσ, bσ, cσ, ha, hb, hc⟩ ▸ dσ)
  -- the solid angles of the three pyramids
  have A₁ : SolidAngle a b c f := fun χ aχ bχ cχ fχ =>
    fπ (Space.plane_unique b c a BC χ π ⟨hbc, bBC, cBC, aBC, bχ, cχ, aχ, hb, hc, ha⟩ ▸ fχ)
  have A₂ : SolidAngle a b f e := fun χ aχ bχ fχ eχ =>
    aτ (Space.plane_unique b e f BE χ τ ⟨hbe, bBE, eBE, fBE, bχ, eχ, fχ, bτ, eτ, fτ⟩ ▸ aχ)
  have A₃ : SolidAngle f a b e := fun χ fχ aχ bχ eχ =>
    fσ (Space.plane_unique a b e AB χ σ ⟨hab, aAB, bAB, eAB, aχ, bχ, eχ, aσ, bσ, eσ⟩ ▸ fχ)
  have A₄ : SolidAngle f a e d := fun χ fχ aχ eχ dχ =>
    fσ (Space.plane_unique a d e AD χ σ ⟨had, aAD, dAD, eAD, aχ, dχ, eχ, aσ, dσ, eσ⟩ ▸ fχ)
  obtain ⟨t, H⟩ := exists_height aτ
  obtain ⟨u, H'⟩ := exists_height fσ
  -- the pyramids on the halves of `bcfe` with the apex `a` [Prop. 12.5]
  have r₁ := proposition_5 b c f a b f e a τ τ t ⟨A₁, A₂, bτ, cτ, fτ, bτ, fτ, eτ, H, H⟩
  have e₁ := Proportional.eq_of_eq r₁ k₂
  -- and those on the halves of `abed` with the apex `f`
  have r₂ := proposition_5 a b e f a e d f σ σ u ⟨A₃, A₄, aσ, bσ, eσ, aσ, eσ, dσ, H', H'⟩
  have e₂ := Proportional.eq_of_eq r₂ k₁
  simp only [size_pyramid] at e₁ e₂ ⊢
  simp only [Space.volume_symm_1, Space.volume_symm_2, Space.volume_symm_3] at *
  exact ⟨by linarith, by linarith⟩

/--
Corollary to 12.7: any pyramid is the third part of the prism having the same base as it,
and an equal height. The pyramid `abcg`, of the height of the prism `abc`-`def`, is equal
to the pyramid `abcf` [Prop. 12.5], one of the three.
-/
theorem proposition_7_corollary : ∀ (a b c d e f g : Space.Point) (π : Space.Plane)
    (t : ℝ), IsPrism a b c d e f π ∧ ApexHeight f π t ∧ ApexHeight g π t →
    size (prism a b c d e f) = 3 * size (pyramid a b c g) := by
  rintro a b c d e f g π t ⟨P, H, H'⟩
  obtain ⟨h₀, h₁, h₂⟩ := proposition_7 a b c d e f π P
  obtain ⟨-, -, -, ha, hb, hc, S⟩ := id P
  obtain ⟨q, R, -⟩ := id H
  obtain ⟨q', R', -⟩ := id H'
  -- the triangle `abc`
  have hab : a ≠ b := S.swap₀.swap₁.ne
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  have cAB : ¬ c.onLine AB := S.swap₀.swap₁.swap₂.off_line AB aAB bAB
  have A : ∀ x : Space.Point, ¬ x.onPlane π → SolidAngle x a b c :=
    fun x hx χ xχ aχ bχ cχ =>
    hx (Space.plane_unique a b c AB χ π ⟨hab, aAB, bAB, cAB, aχ, bχ, cχ, ha, hb, hc⟩ ▸ xχ)
  have r := proposition_5 a b c f a b c g π π t
    ⟨A f R.2.1, A g R'.2.1, ha, hb, hc, ha, hb, hc, H, H'⟩
  have := Proportional.eq_of_eq r rfl
  linarith

end Elements.Book12
