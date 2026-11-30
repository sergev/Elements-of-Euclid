import Elements.Book11.Prop35

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- Parallelepipeds `abcd`-`efgh`, `akc'l`-`ef'g'h'` at one corner `a`, with `ak`, `al` on
`ba`, `da` produced and `ab` to `ak` as `al` to `ad`: their bases are equal, being
equiangular with the sides about the equal angles reciprocally proportional [Props. 1.15,
6.14]. -/
theorem reciprocal_bases : ∀ (a b c d e f g h k c' l f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a k c' l e f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧ Space.between b a k ∧
    Space.between d a l ∧ seg a b ∶ seg a k ∷ seg a l ∶ seg a d →
    size (pgram a b c d) = size (pgram a k c' l) := by
  rintro a b c d e f g h k c' l f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁'
    τ₂' ⟨P, S, hbk, hdl, hR⟩
  have hak : a ≠ k := (Space.between_symm _ _ _ hbk).2.2.2.1
  have hal : a ≠ l := (Space.between_symm _ _ _ hdl).2.2.2.1
  obtain ⟨AB, DC, EF, HG, AD, BC, EH, FG, AE, BF, CG, DH, E, G⟩ := P.edges
  obtain ⟨aAB, bAB, aAD, dAD⟩ : a.onLine AB ∧ b.onLine AB ∧ a.onLine AD ∧ d.onLine AD := by
    euclid_finish
  have kAB : k.onLine AB := by euclid_finish
  have lAD : l.onLine AD := by euclid_finish
  have hdAB : ¬ d.onLine AB := by euclid_finish
  have hkAD : ¬ k.onLine AD := fun h => hdAB (by
    have : AD = AB := Space.line_unique a k AD AB ⟨hak, aAD, h, aAB, kAB⟩
    exact this ▸ dAD)
  -- the same base plane
  have h₁ : π₁ = π₁' := Space.plane_unique a l k AD π₁ π₁' (by euclid_finish)
  subst h₁
  obtain ⟨AK, LC, EF', HG', AL, KC, EH', FG', AE', KF, CG', LH, E', G'⟩ := S.edges
  have nAB' : Apart AB LC := apart_of_parallel S.2.1 (by euclid_finish) (by euclid_finish)
  have nAD' : Apart AD KC := apart_of_parallel S.2.2.1 (by euclid_finish) (by euclid_finish)
  -- the vertical angles at `a` [Prop. 1.15]
  have v := vertical_space a b k d l AB AD ⟨aAB, bAB, kAB, aAD, dAD, lAD, hbk, hdl, hdAB⟩
  have := Space.angle_symm b a d ⟨(Space.between_symm _ _ _ hbk).2.1,
    (Space.between_symm _ _ _ hdl).2.1⟩
  obtain ⟨a₀, b₀, c₀, d₀, AB₀, DC₀, AD₀, BC₀, oa, ob, oc, od, oAB, oDC, oAD, oBC, n₁, n₂⟩ :=
    pull_pgram _ _ _ _ _ _ _ _ _ G
  obtain ⟨k₀, ok⟩ := Space.pull_point k π₁ (by euclid_finish)
  obtain ⟨l₀, ol⟩ := Space.pull_point l π₁ (by euclid_finish)
  obtain ⟨e₀, oe⟩ := Space.pull_point c' π₁ (by euclid_finish)
  obtain ⟨KC₀, oKC⟩ := Space.pull_line KC π₁ (by euclid_finish)
  obtain ⟨LC₀, oLC⟩ := Space.pull_line LC π₁ (by euclid_finish)
  have := pull_parallel AB LC AB₀ LC₀ π₁ ⟨oAB, oLC, nAB'⟩
  have := pull_parallel AD KC AD₀ KC₀ π₁ ⟨oAD, oKC, nAD'⟩
  have := Space.over_between' π₁ b₀ a₀ k₀ b a k ⟨ob, oa, ok, hbk⟩
  have := Space.over_between' π₁ d₀ a₀ l₀ d a l ⟨od, oa, ol, hdl⟩
  have := Space.over_angle π₁ b₀ a₀ d₀ b a d ⟨ob, oa, od⟩
  have := Space.over_angle π₁ d₀ a₀ b₀ d a b ⟨od, oa, ob⟩
  have := Space.over_angle π₁ l₀ a₀ k₀ l a k ⟨ol, oa, ok⟩
  have dπ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : π₁.over x₀ x)
    (hy : π₁.over y₀ y) => Space.over_dist π₁ x₀ y₀ x y ⟨hx, hy⟩
  have aπ := fun (x y z : Space.Point) (x₀ y₀ z₀ : Point) (hx : π₁.over x₀ x)
    (hy : π₁.over y₀ y) (hz : π₁.over z₀ z) =>
    Space.over_area π₁ x₀ y₀ z₀ x y z ⟨hx, hy, hz⟩
  have hR₀ : (b₀─a₀) ∶ (a₀─k₀) ∷ (l₀─a₀) ∶ (a₀─d₀) := by
    refine Proportional.of_size hR ?_ ?_ ?_ ?_
    · rw [size_seg, size_segment, ← dπ _ _ _ _ ob oa, Space.dist_symm]
    · rw [size_seg, size_segment, ← dπ _ _ _ _ oa ok]
    · rw [size_seg, size_segment, ← dπ _ _ _ _ ol oa, Space.dist_symm]
    · rw [size_seg, size_segment, ← dπ _ _ _ _ oa od]
  have h₂ := Elements.Book6.proposition_14' c₀ a₀ e₀ b₀ k₀ d₀ l₀ DC₀ AB₀ BC₀ AD₀ KC₀ AD₀
    LC₀ ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish, hR₀⟩
  rw [size_pgram, size_pgram, aπ _ _ _ _ _ _ oa ob oc, aπ _ _ _ _ _ _ oa oc od,
    aπ _ _ _ _ _ _ oa ok oe, aπ _ _ _ _ _ _ oa oe ol]
  euclid_finish

/-- If three straight lines `ab`, `ae`, `ad` are proportional, the parallelepiped on them
is equal to the equilateral parallelepiped `pqrs`-`p'q'r's'` on the middle one,
equiangular to it. Euclid: `ak`, `al` on `ba`, `da` produced equal to `ae`, and the solid
on `ak`, `al`, `ae`; the bases of `abcd`-`efgh` and of that solid are equal [Prop. 6.14],
so `abcd` is equal to `pqrs` [`base_congr`]; the heights are equal [Prop. 11.35], so are
the solids [Prop. 11.31]. -/
theorem proposition_36 : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    Space.dist p q = Space.dist a e ∧ Space.dist p s = Space.dist a e ∧
    Space.dist p p' = Space.dist a e ∧ Space.angle b a d = Space.angle q p s ∧
    Space.angle e a b = Space.angle p' p q ∧ Space.angle e a d = Space.angle p' p s ∧
    seg a b ∶ seg a e ∷ seg a e ∶ seg a d →
    size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, hpq, hps, hpp, k₁, k₂, k₃, hR⟩
  obtain ⟨AB, DC, AD, BC, aAB, bAB, dDC, -, aAD, dAD, -, -, nab, nad, -, -, -, -, nAB, -⟩ :=
    P.base_lines
  obtain ⟨PQ, SR, PS, QR, pPQ, qPQ, sSR, -, pPS, sPS, -, -, npq, nps, -, -, -, -, nPQ, -⟩ :=
    Q.base_lines
  have ⟨hπ, _, _, a₁, b₁, _, d₁, e₂, _⟩ := P
  have ⟨hρ, _, _, p₁, q₁, _, s₁, p₂, _⟩ := Q
  have he₁ : ¬ e.onPlane π₁ := fun h => hπ e h e₂
  have hp'₁ : ¬ p'.onPlane ρ₁ := fun h => hρ p' h p₂
  have hea := P.turn₁.turn₂.ne_ab.symm
  have hp'p := Q.turn₁.turn₂.ne_ab.symm
  have hdAB : ¬ d.onLine AB := fun h => nAB d h dDC
  have hsPQ : ¬ s.onLine PQ := fun h => nPQ s h sSR
  -- `ak`, `al` on `ba`, `da` produced, equal to `ae`
  obtain ⟨k, kAB, hbk, hak⟩ := beyond_space b a p q AB ⟨bAB, aAB, nab.symm, npq⟩
  obtain ⟨l, lAD, hdl, hal⟩ := beyond_space d a p s AD ⟨dAD, aAD, nad.symm, nps⟩
  have hka : k ≠ a := (Space.between_symm _ _ _ hbk).2.2.2.1.symm
  have kπ : k.onPlane π₁ := by euclid_finish
  have lπ : l.onPlane π₁ := by euclid_finish
  have hlAB : ¬ l.onLine AB := fun h => hdAB (by
    have hla : l ≠ a := (Space.between_symm _ _ _ hdl).2.2.2.1.symm
    have : AB = AD := Space.line_unique a l AB AD ⟨hla.symm, aAB, h, aAD, lAD⟩
    exact this ▸ dAD)
  -- the solid on `ak`, `al`, `ae`
  have hS : SolidAngle a k l e := by
    intro ψ haψ hkψ hlψ heψ
    have : ψ = π₁ := Space.plane_unique a k l AB ψ π₁ ⟨hka.symm, aAB, kAB, hlAB, haψ, hkψ,
      hlψ, a₁, kπ, lπ⟩
    exact he₁ (this ▸ heψ)
  obtain ⟨c₂, f₂, g₂, h₂, π₁', π₂', σ₁', σ₂', τ₁', τ₂', S⟩ := complete_solid a k l e hS
  -- the bases are equal [Prop. 6.14]
  have hR' : seg a b ∶ seg a k ∷ seg a l ∶ seg a d := Proportional.of_size hR rfl
    (by rw [size_seg, size_seg, hak, hpq]) (by rw [size_seg, size_seg, hal, hps]) rfl
  have B₁ := reciprocal_bases a b c d e f g h k c₂ l f₂ g₂ h₂ π₁ π₂ σ₁ σ₂ τ₁
    τ₂ π₁' π₂' σ₁'
    σ₂' τ₁' τ₂' ⟨P, S, hbk, hdl, hR'⟩
  have v := vertical_space a b k d l AB AD ⟨aAB, bAB, kAB, aAD, dAD, lAD, hbk, hdl, hdAB⟩
  have := Space.angle_symm b a d ⟨nab.symm, nad.symm⟩
  have := Space.angle_symm q p s ⟨npq.symm, nps.symm⟩
  have B₂ := base_congr a k c₂ l e f₂ g₂ h₂ p q r s p' q' r' s' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ρ₁
    ρ₂ μ₁ μ₂ ν₁ ν₂ ⟨S, Q, hak, hal, by linarith⟩
  -- the heights are equal [Prop. 11.35]
  obtain ⟨x, Rx⟩ := proposition_11 e π₁ he₁
  obtain ⟨y, Ry⟩ := proposition_11 p' ρ₁ hp'₁
  have := Space.angle_symm e a b ⟨hea, nab.symm⟩
  have := Space.angle_symm e a d ⟨hea, nad.symm⟩
  have := Space.angle_symm p' p q ⟨hp'p, npq.symm⟩
  have := Space.angle_symm p' p s ⟨hp'p, nps.symm⟩
  have H := proposition_35_corollary a b d e x p q s p' y AB AD PQ PS π₁ ρ₁ ⟨a₁, b₁, d₁,
    aAB, bAB, aAD, dAD, nab, nad, hdAB, p₁, q₁, s₁, pPQ, qPQ, pPS, sPS, npq, nps, hsPQ, Rx, Ry, k₁, by linarith, by linarith,
    hpp.symm⟩
  exact proposition_31 a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂
    ρ₁ ρ₂ μ₁ μ₂ ν₁
    ν₂ (Space.dist e x) ⟨P, Q, B₁.trans B₂, ⟨e, x, e₂, Rx, rfl⟩, ⟨p', y, p₂, Ry, H.symm⟩⟩

end Elements.Book11
