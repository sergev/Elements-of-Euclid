import SystemE
import Elements.Book6.Lemmas

namespace Elements.Book6

open Elements.Book5

/--
Triangles `abc`, `ghk` similar to the same triangle `def` are similar to one another:
each is equiangular to it, with the sides about the equal angles proportional [Def. 6.1,
Prop. 5.11].
-/
theorem proposition_21 : ∀ (a b c d e f g h k : Point),
  similarTriangles a b c d e f ∧ similarTriangles g h k d e f →
  similarTriangles a b c g h k :=
by
  intro a b c d e f g h k ⟨⟨⟨h₁, h₂, h₃⟩, r₁, r₂, r₃⟩, ⟨k₁, k₂, k₃⟩, s₁, s₂, s₃⟩
  exact ⟨⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm⟩, r₁.trans s₁.symm,
    r₂.trans s₂.symm, r₃.trans s₃.symm⟩

/-- Prop. 6.21 for quadrilaterals `abcd`, `pqrs` similar to `efgh`. -/
theorem proposition_21' : ∀ (a b c d e f g h p q r s : Point),
  similarQuadrilaterals a b c d e f g h ∧ similarQuadrilaterals p q r s e f g h →
  similarQuadrilaterals a b c d p q r s :=
by
  intro a b c d e f g h p q r s
    ⟨⟨⟨h₁, h₂, h₃, h₄⟩, r₁, r₂, r₃, r₄⟩, ⟨k₁, k₂, k₃, k₄⟩, s₁, s₂, s₃, s₄⟩
  exact ⟨⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm, h₄.trans k₄.symm⟩,
    r₁.trans s₁.symm, r₂.trans s₂.symm, r₃.trans s₃.symm, r₄.trans s₄.symm⟩

/-- Prop. 6.21 for pentagons `abcde`, `pqrst` similar to `fghkl`. -/
theorem proposition_21'' : ∀ (a b c d e f g h k l p q r s t : Point),
  similarPentagons a b c d e f g h k l ∧ similarPentagons p q r s t f g h k l →
  similarPentagons a b c d e p q r s t :=
by
  intro a b c d e f g h k l p q r s t
    ⟨⟨⟨h₁, h₂, h₃, h₄, h₅⟩, r₁, r₂, r₃, r₄, r₅⟩, ⟨k₁, k₂, k₃, k₄, k₅⟩, s₁, s₂, s₃, s₄, s₅⟩
  exact ⟨⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm, h₄.trans k₄.symm,
    h₅.trans k₅.symm⟩, r₁.trans s₁.symm, r₂.trans s₂.symm, r₃.trans s₃.symm,
    r₄.trans s₄.symm, r₅.trans s₅.symm⟩

/-- Similarity of quadrilaterals reads the same either way (Def. 6.1). -/
theorem similarQuadrilaterals_symm {a b c d e f g h : Point}
    (s : similarQuadrilaterals a b c d e f g h) : similarQuadrilaterals e f g h a b c d :=
  let ⟨⟨h₁, h₂, h₃, h₄⟩, r₁, r₂, r₃, r₄⟩ := s
  ⟨⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm⟩, r₁.symm, r₂.symm, r₃.symm, r₄.symm⟩

/-- Similarity of quadrilaterals, with the vertices of both taken from the next. -/
theorem similarQuadrilaterals_rot {a b c d e f g h : Point}
    (s : similarQuadrilaterals a b c d e f g h) : similarQuadrilaterals b c d a f g h e :=
  let ⟨⟨h₁, h₂, h₃, h₄⟩, r₁, r₂, r₃, r₄⟩ := s
  ⟨⟨h₂, h₃, h₄, h₁⟩, r₂, r₃, r₄, r₁⟩

/-- Similarity of quadrilaterals, with the vertices of both taken from the one before. -/
theorem similarQuadrilaterals_rot' {a b c d e f g h : Point}
    (s : similarQuadrilaterals a b c d e f g h) : similarQuadrilaterals d a b c h e f g :=
  let ⟨⟨h₁, h₂, h₃, h₄⟩, r₁, r₂, r₃, r₄⟩ := s
  ⟨⟨h₄, h₁, h₂, h₃⟩, r₄, r₁, r₂, r₃⟩

/-- Similarity of triangles, with the vertices of both taken from the next. -/
theorem similarTriangles_rot {a b c d e f : Point} (s : similarTriangles a b c d e f) :
    similarTriangles b c a e f d := by
  obtain ⟨⟨h₁, h₂, h₃⟩, r₁, r₂, r₃⟩ := s
  have ⟨hab, hbc, hde, hef, _⟩ := r₁
  have ⟨_, hca, _, hfd, _⟩ := r₂
  rw [size_segment_pos] at hab hbc hde hef hca hfd
  exact ⟨by euclid_finish, r₂, r₃, r₁⟩


end Elements.Book6
