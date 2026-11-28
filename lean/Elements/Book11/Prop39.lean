import Elements.Book11.Prop38

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The diagonal `ac` cuts the face `abcd` in half [Prop. 1.34]. -/
theorem Parallelepiped.base_half {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.area a c d = Space.area a b c := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hτ a aτ
  have := hτ d dτ
  have := hσ a aσ
  have := hσ b bσ
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AD, hA', hD'⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, hB', hC'⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have := p₁ a hA
  have := p₂ a hA'
  have := p₂ d hD'
  obtain ⟨a', oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨b', ob⟩ := Space.pull_point b π₁ b₁
  obtain ⟨c', oc⟩ := Space.pull_point c π₁ c₁
  obtain ⟨d', od⟩ := Space.pull_point d π₁ d₁
  obtain ⟨AB', oAB⟩ := Space.pull_line AB π₁ (by euclid_finish)
  obtain ⟨DC', oDC⟩ := Space.pull_line DC π₁ (by euclid_finish)
  obtain ⟨AD', oAD⟩ := Space.pull_line AD π₁ (by euclid_finish)
  obtain ⟨BC', oBC⟩ := Space.pull_line BC π₁ (by euclid_finish)
  have := pull_parallel AB DC AB' DC' π₁ ⟨oAB, oDC, p₁⟩
  have := pull_parallel AD BC AD' BC' π₁ ⟨oAD, oBC, p₂⟩
  euclid_apply line_from_points a' c' as AC'
  obtain ⟨-, -, -, -, h₁⟩ :=
    Elements.Book1.proposition_34 b' a' c' d' AB' DC' BC' AD' AC' (by euclid_finish)
  rw [Space.over_area π₁ a' c' d' a c d ⟨oa, oc, od⟩,
    Space.over_area π₁ a' b' c' a b c ⟨oa, ob, oc⟩]
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If there are two prisms of equal height, one on a parallelogram `abfe` as base and the
other on a triangle `pqr`, and the parallelogram is double the triangle, the prisms are
equal. The prisms are halves of the solids `abcd`-`efgh`, `pqrs`-`p'q'r's'` that Euclid
completes, the first cut through `ac`, `eg` with `abfe` whole in it. The parallelogram
`pqrs` is double `pqr` [Prop. 1.34], so equal to `abfe`; the solids on them are equal
[Prop. 11.31], and the prisms are their halves [Prop. 11.28]. -/
theorem proposition_39 : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane) (t : ℝ),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧ Height σ₂ σ₁ t ∧
    Height ρ₂ ρ₁ t ∧ size (pgram a b f e) = 2 * Space.area p q r →
    size (prism a b c e f g) = size (prism p q r p' q' r') := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ t
    ⟨P, Q, H₁, H₂, hA⟩
  -- `pqrs` is double `pqr` [Prop. 1.34]
  have h₁ : size (pgram a b f e) = size (pgram p q r s) := by
    rw [hA, size_pgram, Q.base_half]
    ring
  -- the solids are equal [Prop. 11.31]
  have h₂ := proposition_31 a b f e d c g h p q r s p' q' r' s' σ₁ σ₂ π₁ π₂ τ₁ τ₂ ρ₁ ρ₂ μ₁
    μ₂ ν₁ ν₂ t ⟨P.turn₁, Q, h₁, H₁, H₂⟩
  rw [size_solid_turn₁] at h₂
  -- and the prisms are their halves [Prop. 11.28]
  obtain ⟨-, k₁, k₂⟩ := proposition_28 a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  obtain ⟨-, k₃, k₄⟩ := proposition_28 p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ Q
  linarith

end Elements.Book11
