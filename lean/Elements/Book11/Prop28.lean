import Elements.Book11.Prop27

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The diagonals `ac`, `eg` of opposite faces are in one plane, the parallels `ae`, `cg`
being in one [Props. 11.16, 11.9], and they are equal [Prop. 1.34]. -/
theorem Parallelepiped.diag {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    (∃ ψ : Space.Plane, a.onPlane ψ ∧ c.onPlane ψ ∧ g.onPlane ψ ∧ e.onPlane ψ) ∧
    Space.dist a c = Space.dist e g ∧ Space.dist a e = Space.dist c g := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hσ a aσ
  have := hσ e eσ
  have := hπ a a₁
  have := hπ c c₁
  have := hπ d d₁
  obtain ⟨AE, hA, hE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨DH, hD, hH⟩ := Space.line_from_points d h (by euclid_finish)
  obtain ⟨CG, hC, hG⟩ := Space.line_from_points c g (by euclid_finish)
  obtain ⟨AC, hA', hC'⟩ := Space.line_from_points a c (by euclid_finish)
  obtain ⟨EG, hE', hG'⟩ := Space.line_from_points e g (by euclid_finish)
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AE DH σ₁ σ₂ τ₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 DH CG τ₁ τ₂ σ₂ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  -- `ae`, `cg` are parallel [Prop. 11.9], in a plane `ψ`
  obtain ⟨ψ, hAEψ, hCGψ, p₃⟩ := proposition_9 AE CG DH τ₁ σ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish,
    fun h' => hτ c (by euclid_finish) cτ, p₁, fun p h₁ h₂ => p₂ p h₂ h₁⟩
  have hACψ : AC.inPlane ψ := by euclid_finish
  have hEGψ : EG.inPlane ψ := by euclid_finish
  obtain ⟨_, _, _, p₄⟩ := proposition_16 AC EG π₁ π₂ ψ ⟨hπ, by euclid_finish, hACψ,
    by euclid_finish, hEGψ⟩
  have := proposition_1_34 a e g c AE CG AC EG ψ ⟨hA, hE, hC, hG, hA', hC', hE', hG',
    by euclid_finish, by euclid_finish, hAEψ, hCGψ, hACψ, hEGψ, p₃, p₄⟩
  exact ⟨⟨ψ, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩,
    this.2.1, this.1⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If a parallelepiped `abcd`-`efgh` is cut by the plane through the diagonals `ac`,
`eg` of the opposite faces `abcd`, `efgh`, the solid is cut in half: into the prisms
`abc`-`efg`, `adc`-`ehg`, which are equal (Def. 11.10), their triangles and
parallelograms being equal [Props. 1.34, 11.24]. That the two diagonals are in one plane
is missed by Euclid (Fitzpatrick's note). The prisms are mirror images (his note): each
tetrahedron of one has the edges of a tetrahedron of the other. -/
theorem proposition_28 : ∀ (a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane), Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    (∃ ψ : Space.Plane, a.onPlane ψ ∧ c.onPlane ψ ∧ g.onPlane ψ ∧ e.onPlane ψ) ∧
    size (solid a b c d e f g h) = size (prism a b c e f g) + size (prism a d c e h g) ∧
    size (prism a b c e f g) = size (prism a d c e h g) := by
  intro a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  -- the faces [Prop. 11.24] and the planes through opposite edges
  have f₁ := P.face
  have f₂ := P.turn₁.face
  have f₃ := P.turn₁.flip.face
  have f₄ := P.turn₂.turn₁.face
  have f₅ := P.turn₂.turn₁.flip.face
  -- the diagonals `ac`, `eg` are in one plane. Missed by Euclid.
  obtain ⟨hψ, d₁, d₂⟩ := P.diag
  obtain ⟨-, d₃, -⟩ := P.turn₁.diag
  obtain ⟨-, d₄, -⟩ := P.turn₂.turn₁.diag
  refine ⟨hψ, size_solid _ _ _ _ _ _ _ _, ?_⟩
  -- the tetrahedra `abcg`, `abfg`, `aefg` have the edges of `ghea`, `ghda`, `gcda`
  have S := Space.dist_symm
  have hgh := f₁.1.trans (f₃.1.trans (S h g))
  have hha := d₄.symm.trans (S a h)
  have hgd := d₃.trans (S d g)
  have hda := f₅.1.symm.trans (f₁.2.symm.trans (S a d))
  have v₁ := Space.volume_congr a b c g g h e a ⟨hgh, d₁.trans (S e g), S a g,
    f₁.2.symm.trans (f₄.1.trans (S e h)), hha, d₂.symm.trans (S a e)⟩
  have v₂ := Space.volume_congr a b f g g h d a ⟨hgh, hgd, S a g,
    f₂.2.symm.trans (f₄.2.trans (S d h)), hha, hda⟩
  have v₃ := Space.volume_congr a e f g g c d a ⟨d₂.trans (S c g), hgd, S a g,
    f₂.1.symm.trans (f₁.1.trans (S d c)), d₁.symm.trans (S a c), hda⟩
  simp only [size_prism]
  euclid_finish

end Elements.Book11
