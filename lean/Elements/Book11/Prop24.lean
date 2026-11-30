import Elements.Book11.Prop23

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- 11.24 for the opposite faces `abfe`, `dcgh`: parallelograms, since the common sections
of parallel planes are parallel [Prop. 11.16]; and equal, the angles `abf`, `dcg` being
equal [Prop. 11.10], with their sides [Prop. 1.34], so the triangles `abf`, `dcg`
[Prop. 1.4], halves of the parallelograms [Prop. 1.34]. -/
theorem proposition_24_pair : ∀ (a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane), Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    IsPgram a b f e ∧ IsPgram d c g h ∧ size (pgram a b f e) = size (pgram d c g h) := by
  intro a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  -- the faces are parallelograms: the common sections are parallel [Prop. 11.16]
  obtain ⟨AB, DC, AD, BC, G₁⟩ := P.base_lines
  obtain ⟨BC', FG, BF, CG, G₂⟩ := P.turn₂.turn₁.flip.base_lines
  obtain ⟨AB', EF, AE, BF', F₁⟩ := P.turn₁.base_lines
  obtain ⟨DC', HG, DH, CG', F₂⟩ := P.turn₁.flip.base_lines
  refine ⟨F₁.isPgram, F₂.isPgram, ?_⟩
  -- `ab`, `bf` equal to `dc`, `cg`, and each triangle half of its parallelogram
  -- [Prop. 1.34]
  obtain ⟨s₁, -, -⟩ := proposition_1_34 _ _ _ _ _ _ _ _ _ G₁
  obtain ⟨-, s₂, -⟩ := proposition_1_34 _ _ _ _ _ _ _ _ _ G₂
  obtain ⟨-, -, s₃⟩ := proposition_1_34 _ _ _ _ _ _ _ _ _ F₁
  obtain ⟨-, -, s₄⟩ := proposition_1_34 _ _ _ _ _ _ _ _ _ F₂
  obtain ⟨hA, hB, hD, hC, -, hD', -, hC', hab, -, iAB, iDC, -, -, pAB, pAD⟩ := G₁
  obtain ⟨-, hC'', hF, hG, hB', hF', hC₂, hG', -, hbf, -, -, iBF, iCG, pBC, pBF⟩ := G₂
  obtain ⟨hπ, -, hτ, -, -, -, -, -, f₂, g₂, -, -, -, -, -, -, -, -, -, aτ, dτ, -, -, -, -,
    -, -⟩ := P
  have hdc : d ≠ c := fun h' => pAD d hD' (h' ▸ hC')
  have hcg : c ≠ g := fun h' => pBC c hC'' (h' ▸ hG)
  obtain ⟨-, -, -, -, hA₂, -, -, hF₂, -, -, -, -, -, -, -, pAE⟩ := F₁
  obtain ⟨-, -, -, -, hD₂, -, -, hG₂, -, -, -, -, -, -, -, pDH⟩ := F₂
  have haf : a ≠ f := fun h' => pAE a hA₂ (h' ▸ hF₂)
  have hdg : d ≠ g := fun h' => pDH d hD₂ (h' ▸ hG₂)
  have hfπ : ¬ f.onPlane π₁ := fun h' => hπ f h' f₂
  have hgπ : ¬ g.onPlane π₁ := fun h' => hπ g h' g₂
  -- the angles `abf`, `dcg` are equal [Prop. 11.10]
  have hang := proposition_10 a b f d c g AB BF DC CG π₁ τ₂ ⟨hA, hB, hB', hF', hD, hC,
    hC₂, hG', hab, hbf.symm, hdc, hcg.symm, iAB, iDC, iBF, iCG, pAB, pBF,
    same_side_of_parallel a d τ₂ τ₁ ⟨fun x h₁ h₂ => hτ x h₂ h₁, aτ, dτ⟩,
    same_side_of_parallel f g π₁ π₂ ⟨hπ, f₂, g₂⟩⟩
  -- the triangles `abf`, `dcg` are equal [Prop. 1.4]
  obtain ⟨AF, hA₁, hF₁⟩ := Space.line_from_points a f haf
  obtain ⟨DG, hD₁, hG₁⟩ := Space.line_from_points d g hdg
  have t := proposition_1_4 b a f c d g AB AF BF DC DG CG (by euclid_finish)
  rw [size_pgram, size_pgram]
  euclid_finish

/-- If a solid is contained by parallel planes, its opposite planes are equal
parallelograms: so for the faces `abfe`, `dcgh`, and similarly for the others. -/
theorem proposition_24 : ∀ (a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane), Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    IsPgram a b c d ∧ IsPgram e f g h ∧ IsPgram a b f e ∧ IsPgram d c g h ∧
    IsPgram a d h e ∧ IsPgram b c g f ∧ size (pgram a b c d) = size (pgram e f g h) ∧
    size (pgram a b f e) = size (pgram d c g h) ∧
    size (pgram a d h e) = size (pgram b c g f) := by
  intro a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  obtain ⟨h₁, h₂, h₃⟩ := proposition_24_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨h₄, h₅, h₆⟩ := proposition_24_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.turn₁
  obtain ⟨h₇, h₈, h₉⟩ := proposition_24_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.turn₂
  exact ⟨h₄, h₅, h₁, h₂, h₇, h₈, h₆, h₃, h₉⟩

end Elements.Book11
