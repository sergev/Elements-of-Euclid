import Elements.Book11.Prop29

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- A plane `τ` meeting a straight line `M` of a plane `σ` at `p`, not containing it,
meets every parallel `L` to `M` in `σ`: its common section with `σ` meets `M` at `p`, so
it meets `L` (Post. 5). -/
theorem meets_parallel : ∀ (p q : Space.Point) (L M : Space.Line) (σ τ : Space.Plane),
    L.inPlane σ ∧ M.inPlane σ ∧ p.onLine M ∧ p.onPlane τ ∧ q.onLine M ∧
    ¬ q.onPlane τ ∧ (∀ x : Space.Point, x.onLine L → ¬ x.onLine M) →
    ∃ x : Space.Point, x.onLine L ∧ x.onPlane τ := by
  rintro p q L M σ τ ⟨hL, hM, hp, hpτ, hq, hqτ, hLM⟩
  have hστ : σ ≠ τ := fun h => hqτ (h ▸ by euclid_finish)
  obtain ⟨K, hKσ, hKτ, hK⟩ := proposition_3 p σ τ ⟨hστ, by euclid_finish, hpτ⟩
  have hpK := hK p (by euclid_finish) hpτ
  have hKM : K ≠ M := fun h => hqτ (by
    have : q.onLine K := h ▸ hq
    euclid_finish)
  obtain ⟨p', op⟩ := Space.pull_point p σ (by euclid_finish)
  obtain ⟨L', oL⟩ := Space.pull_line L σ hL
  obtain ⟨M', oM⟩ := Space.pull_line M σ hM
  obtain ⟨K', oK⟩ := Space.pull_line K σ hKσ
  have := pull_parallel L M L' M' σ ⟨oL, oM, hLM⟩
  have : M' ≠ K' := fun h => hKM (Space.over_line_unique σ M' K M ⟨h ▸ oK, oM⟩)
  have hi := Elements.Book6.parallel_meets p' L' M' K' (by euclid_finish)
  obtain ⟨x', hx⟩ := intersection_lines L' K' hi
  obtain ⟨x, ox⟩ := Space.push_point x' σ
  exact ⟨x, by euclid_finish, by euclid_finish⟩

/-- A parallelepiped turned onto its face `adhe` is the same solid. -/
theorem size_solid_turn₂ (a b c d e f g h : Space.Point) :
    size (solid a d c b e h g f) = size (solid a b c d e f g h) := by
  simp only [size_solid, size_prism]
  ring

/-- Parallelepipeds on the same base `abcd`, with the same height (the upper faces `efgh`,
`e'f'g'h'` in one plane `π₂`), and the ends of the straight lines standing up not on the
same straight lines, are equal. Euclid: the solid with the upper face `e''f''g''h''`, on
the straight lines of `ef`, `hg` and in the planes of `ae'h'd`, `bf'g'c`, is equal to each
[Prop. 11.29]. -/
theorem proposition_30 : ∀ (a b c d e f g h e' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ σ₃ σ₄ τ₃ τ₄ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a b c d e' f' g' h' π₁ π₂ σ₃ σ₄ τ₃ τ₄ →
    size (solid a b c d e f g h) = size (solid a b c d e' f' g' h') := by
  rintro a b c d e f g h e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ σ₃ σ₄ τ₃ τ₄ ⟨P, Q⟩
  obtain ⟨AB, DC, EF, HG, AD, BC, EH, FG, AE, BF, CG, DH, E, G⟩ := P.edges
  have ⟨_, _, hτ', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aτ₃, dτ₃, _, _, bτ₄, cτ₄,
    _, _⟩ := Q
  have nAB : Apart EF AB := apart_of_parallel P.1.symm (by euclid_finish) (by euclid_finish)
  have nDC : Apart HG DC := apart_of_parallel P.1.symm (by euclid_finish) (by euclid_finish)
  have hbτ₃ : ¬ b.onPlane τ₃ := fun h => hτ' b h bτ₄
  have haτ₄ : ¬ a.onPlane τ₄ := hτ' a aτ₃
  have hcτ₃ : ¬ c.onPlane τ₃ := fun h => hτ' c h cτ₄
  have hdτ₄ : ¬ d.onPlane τ₄ := hτ' d dτ₃
  -- the upper ends on `ef`, `hg` in the planes of `ae'h'd`, `bf'g'c`
  obtain ⟨e'', he, heτ⟩ := meets_parallel a b EF AB σ₁ τ₃ (by euclid_finish)
  obtain ⟨f'', hf, hfτ⟩ := meets_parallel b a EF AB σ₁ τ₄ (by euclid_finish)
  obtain ⟨h'', hh, hhτ⟩ := meets_parallel d c HG DC σ₂ τ₃ (by euclid_finish)
  obtain ⟨g'', hg, hgτ⟩ := meets_parallel c d HG DC σ₂ τ₄ (by euclid_finish)
  have R : Parallelepiped a b c d e'' f'' g'' h'' π₁ π₂ σ₁ σ₂ τ₃ τ₄ := by euclid_finish
  -- each is equal to it [Prop. 11.29]
  have h₁ := proposition_29 a b c d e f g h e'' f'' g'' h'' π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ ⟨P, R⟩
  have h₂ := proposition_29 a d c b e'' h'' g'' f'' e' h' g' f' π₁ π₂ τ₃ τ₄ σ₁ σ₂ σ₃ σ₄
    ⟨R.turn₂, Q.turn₂⟩
  have h₃ := size_solid_turn₂ a b c d e'' f'' g'' h''
  have h₄ := size_solid_turn₂ a b c d e' f' g' h'
  linarith

end Elements.Book11
