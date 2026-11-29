import Elements.Book12.Prop14

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

section
variable {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point} {α β : Circle}

/-- 12.15 for cylinders, the height `t₁o₁` the greater: let `qo₁` equal to `to` be cut
off from it, and the cylinder `qo₁` on `β` conceived. The cylinders `to` on `α` and `qo₁`
on `β` have the same height, and so are as the bases [Prop. 12.11]; and the cylinders on
`β` are as their heights [Prop. 12.14; Euclid cites 12.13, of which this is the case on
one base]. If the cylinders `to`, `t₁o₁` are equal, they have the same ratio to the
cylinder `qo₁` [Prop. 5.7], so the bases are as `t₁o₁` to `qo₁` [Prop. 5.11]. And if
the bases are as the heights, the cylinders `to`, `t₁o₁` have the same ratio to `qo₁`
[Prop. 5.11], and are equal [Prop. 5.9]. -/
theorem proposition_15_lt (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hlt : Space.dist t o < Space.dist t₁ o₁) :
    size (cylinder t o π α) = size (cylinder t₁ o₁ ρ β) ↔
      disc α ∶ disc β ∷ seg t₁ o₁ ∶ seg t o := by
  have hto : t ≠ o := fun e => C₁.2.2.2.1 (e ▸ C₁.2.2.1)
  obtain ⟨q, Rq, sq, hq⟩ := raise C₂.2.2.1 C₂.2.2.2.1 hto
  -- `qo₁` is cut off from `t₁o₁`
  have cut : Space.between t₁ q o₁ := by
    rcases above_le C₂.2.2 Rq sq (by rw [hq]; exact hlt.le) with e | h
    · subst e; rw [hq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
  have Cq : Cone q o₁ ρ p' β := ⟨C₂.1, C₂.2.1, Rq⟩
  have A := (proposition_11 t o q o₁ π ρ o' p' α β ⟨C₁, Cq, hq.symm⟩).2
  have B := (proposition_14 t₁ o₁ q o₁ ρ ρ p' p' β β ⟨C₂, Cq, rfl⟩).2
  constructor
  · intro h
    have E : cylinder t o π α ∶ cylinder q o₁ ρ β ∷
        cylinder t₁ o₁ ρ β ∶ cylinder q o₁ ρ β :=
      Proportional.of_eq (cylinder_pos C₁) (cylinder_pos Cq) h
    exact Proportional.of_size (A.trans (E.trans B)) rfl rfl rfl hq
  · intro h
    have h' : disc α ∶ disc β ∷ seg t₁ o₁ ∶ seg q o₁ :=
      Proportional.of_size h rfl rfl rfl hq.symm
    exact Proportional.eq_left ((A.symm.trans h').trans B.symm) rfl

/-- 12.15 for cylinders. -/
theorem proposition_15_cylinders (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β) :
    size (cylinder t o π α) = size (cylinder t₁ o₁ ρ β) ↔
      disc α ∶ disc β ∷ seg t₁ o₁ ∶ seg t o := by
  rcases lt_trichotomy (Space.dist t o) (Space.dist t₁ o₁) with h | h | h
  · exact proposition_15_lt C₁ C₂ h
  · -- the heights equal: the cylinders are as the bases [Prop. 12.11]
    have A := (proposition_11 t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂, h⟩).2
    have hs : size (seg t₁ o₁) = size (seg t o) := h.symm
    have p₁ : 0 < size (seg t₁ o₁) :=
      dist_pos (fun e : t₁ = o₁ => C₂.2.2.2.1 (e ▸ C₂.2.2.1))
    constructor
    · intro e
      exact Proportional.of_equals A.1 p₁ (Proportional.eq_of_eq A.symm e) hs
    · intro r
      exact Proportional.eq_of_eq A (Proportional.eq_of_eq r.symm hs)
  · rw [eq_comm, proposition_15_lt C₂ C₁ h]
    exact ⟨Proportional.inv, Proportional.inv⟩

end

/--
The bases of equal cones and cylinders are reciprocally proportional to their heights;
and cones and cylinders whose bases are reciprocally proportional to their heights are
equal. The cylinders have the axes `to`, `t₁o₁` on the circles `α`, `β`; as base `α` is to
base `β`, so the height `t₁o₁` to `to`. If the heights are equal, the cylinders are as the
bases [Prop. 12.11], and equal cylinders have equal bases, and conversely. Otherwise, let
`t₁o₁` be the greater (`proposition_15_lt`). And the cones are the thirds of the
cylinders [Prop. 12.10].
-/
theorem proposition_15 : ∀ (t o t₁ o₁ : Space.Point) (π ρ : Space.Plane) (o' p' : Point)
    (α β : Circle), Cone t o π o' α ∧ Cone t₁ o₁ ρ p' β →
    (size (cone t π α) = size (cone t₁ ρ β) ↔ disc α ∶ disc β ∷ seg t₁ o₁ ∶ seg t o) ∧
    (size (cylinder t o π α) = size (cylinder t₁ o₁ ρ β) ↔
      disc α ∶ disc β ∷ seg t₁ o₁ ∶ seg t o) := by
  rintro t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂⟩
  have h₁ := proposition_10 t o π o' α C₁
  have h₂ := proposition_10 t₁ o₁ ρ p' β C₂
  refine ⟨?_, proposition_15_cylinders C₁ C₂⟩
  rw [← proposition_15_cylinders C₁ C₂, h₁, h₂]
  constructor <;> intro h <;> linarith

end Elements.Book12
