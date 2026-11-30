import Elements.Book11.Prop34
import Elements.Book12.Prop08

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The parallelepiped completed on the pyramid `abcg`, seen from `b`: its base is double
the triangle `abc` [Prop. 1.34], it is six of the pyramid (`solid_six`), and the apex `g`
is in its upper plane. -/
theorem pyramid_solid {a b c g : Space.Point} {π : Space.Plane} (S : SolidAngle g a b c)
    (ha : a.onPlane π) (hb : b.onPlane π) (hc : c.onPlane π) :
    ∃ (x f₁ g₁ h₁ : Space.Point) (π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
      Parallelepiped b a c x f₁ g h₁ g₁ π π₂ σ₁ σ₂ τ₂ τ₁ ∧
      size (solid b a c x f₁ g h₁ g₁) = 6 * size (pyramid a b c g) ∧
      size (pgram b a c x) = size (tri a b c) + size (tri a b c) := by
  have A : SolidAngle a b c g := S.swap₀.swap₁.swap₂
  obtain ⟨x, f₁, g₁, h₁, π₁, π₂, σ₁, σ₂, τ₁, τ₂, P⟩ := complete_solid a b c g A
  -- the base is in the plane of `abc`
  have hab := A.ne
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  have cAB : ¬ c.onLine AB := A.off_line AB aAB bAB
  have e : π₁ = π := Space.plane_unique a b c AB π₁ π
    ⟨hab, aAB, bAB, cAB, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2.2.1, ha, hb, hc⟩
  subst e
  have Q := P.mirror
  obtain ⟨F, -⟩ := proposition_24 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k⟩ := F.half
  refine ⟨x, f₁, g₁, h₁, π₂, σ₁, σ₂, τ₁, τ₂, Q, ?_, ?_⟩
  · rw [← P.size_mirror]
    exact solid_six P
  · show Space.area b a c + Space.area b c x = Space.area a b c + Space.area a b c
    rw [← k, Space.area_symm_1 b a c, Space.area_symm_2 a c b]

/--
The bases of equal pyramids which also have triangular bases are reciprocally
proportional to their heights; and those pyramids having triangular bases whose bases are
reciprocally proportional to their heights are equal. The pyramids `abcg`, `defh` have the
heights `gx`, `hy`. Let the parallelepipeds be completed: each is six of its pyramid
[Props. 11.28, 12.7 corollary], on a base double the triangle [Prop. 1.34], and of the
same height. The solids are equal just when their bases are reciprocally proportional to
their heights [Prop. 11.34], and as base is to base, so triangle to triangle [Prop. 5.15].
-/
theorem proposition_9 : ∀ (a b c g d e f h x y : Space.Point) (π ρ : Space.Plane),
    SolidAngle g a b c ∧ SolidAngle h d e f ∧ a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧
    d.onPlane ρ ∧ e.onPlane ρ ∧ f.onPlane ρ ∧ RightToPlane g x π ∧ RightToPlane h y ρ →
    (size (pyramid a b c g) = size (pyramid d e f h) ↔
      tri a b c ∶ tri d e f ∷ seg h y ∶ seg g x) := by
  rintro a b c g d e f h x y π ρ ⟨S, S', ha, hb, hc, hd, he, hf, R, R'⟩
  obtain ⟨p, f₁, g₁, h₁, π₂, σ₁, σ₂, τ₁, τ₂, P, s₁, b₁⟩ := pyramid_solid S ha hb hc
  obtain ⟨q, f₂, g₂, h₂, ρ₂, μ₁, μ₂, ν₁, ν₂, Q, s₂, b₂⟩ := pyramid_solid S' hd he hf
  have key := proposition_34 b a c p f₁ g h₁ g₁ e d f q f₂ h h₂ g₂ g x h y π π₂ σ₁ σ₂ τ₂
    τ₁ ρ ρ₂ μ₁ μ₂ ν₂ ν₁ ⟨P, Q, P.2.2.2.2.2.2.2.2.1, R, Q.2.2.2.2.2.2.2.2.1, R'⟩
  -- as triangle is to triangle, so base to base
  have t₁ : 0 < size (tri a b c) := (proposition_5 a b c g a b c g π π _
    ⟨S, S, ha, hb, hc, ha, hb, hc, ⟨x, R, rfl⟩, ⟨x, R, rfl⟩⟩).1
  have t₂ : 0 < size (tri d e f) := (proposition_5 d e f h d e f h ρ ρ _
    ⟨S', S', hd, he, hf, hd, he, hf, ⟨y, R', rfl⟩, ⟨y, R', rfl⟩⟩).1
  have r : tri a b c ∶ tri d e f ∷ pgram b a c p ∶ pgram e d f q :=
    Proportional.of_double t₁ t₂ b₁ b₂
  constructor
  · intro h
    exact r.trans (key.mp (by rw [s₁, s₂, h]))
  · intro h
    have := key.mpr (r.symm.trans h)
    linarith

end Elements.Book12
