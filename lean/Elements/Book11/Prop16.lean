import Elements.Book11.Definitions

set_option systemE.smt false

namespace Elements.Book11

/-- If two parallel planes `π`, `σ` are cut by a plane `τ`, their common sections `L`, `M`
are parallel: in `τ`, and a common point would be on both planes. -/
theorem proposition_16 : ∀ (L M : Space.Line) (π σ τ : Space.Plane),
    ParallelPlanes π σ ∧ L.inPlane π ∧ L.inPlane τ ∧ M.inPlane σ ∧ M.inPlane τ →
    Parallel L M := by
  rintro L M π σ τ ⟨hπσ, hLπ, hLτ, hMσ, hMτ⟩
  refine ⟨τ, hLτ, hMτ, fun k hkL hkM => ?_⟩
  -- `k` is on both planes [Prop. 11.1], which do not meet [Def. 11.8]
  exact hπσ k (Space.on_plane_of_in_plane k L π ⟨hkL, hLπ⟩)
    (Space.on_plane_of_in_plane k M σ ⟨hkM, hMσ⟩)

end Elements.Book11
