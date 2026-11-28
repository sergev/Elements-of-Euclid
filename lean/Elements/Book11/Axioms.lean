import Elements.Book11.Definitions

/-
Book 11's axiom of solids. The axioms of space are in `SystemE/Theory/*/Space.lean`.
-/

namespace Elements.Book11

open Elements.Book6

/-- C.N. 2 for solids: a parallelepiped `abcd`-`efgh` cut by a plane `κ` parallel to the
opposite faces `adhe`, `bcgf` is the two parallelepipeds `axwd`-`eyzh`, `xbcw`-`yfgz`
together. Euclid takes it for granted in 11.25. True in ℝ³, each of the three being six
tetrahedra of `|det|/6`; a consequence in principle of the axioms of the tetrahedron,
re-triangulating the solid, which is not done here. -/
axiom solid_cut : ∀ (a b c d e f g h x w z y : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ κ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ ParallelPlanes κ τ₁ ∧
    ParallelPlanes κ τ₂ ∧ x.onPlane κ ∧ w.onPlane κ ∧ z.onPlane κ ∧ y.onPlane κ ∧
    Space.between a x b ∧ Space.between d w c ∧ Space.between h z g ∧
    Space.between e y f →
    size (solid a b c d e f g h) = size (solid a x w d e y z h) + size
      (solid x b c w y f g z)

end Elements.Book11
