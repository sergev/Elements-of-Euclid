import Elements.Book11.Prop38

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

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
