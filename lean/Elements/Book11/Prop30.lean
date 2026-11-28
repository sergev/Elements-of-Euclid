import Elements.Book11.Prop29

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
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

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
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
  have P₀ := P
  have Q₀ := Q
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ₂,
    aτ, dτ, hτ₁, eτ, bτ, cτ, gτ, fτ⟩ := P₀
  obtain ⟨-, -, hτ', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aτ₃, dτ₃,
    -, -, bτ₄, cτ₄,
    -, -⟩ := Q₀
  have := hπ a a₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ₁
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨EF, eEF, fEF⟩ := Space.line_from_points e f (by euclid_finish)
  obtain ⟨HG, hHG, gHG⟩ := Space.line_from_points h g (by euclid_finish)
  have nAB : ∀ x : Space.Point, x.onLine EF → ¬ x.onLine AB := fun x h₁ h₂ =>
    hπ x (by euclid_finish) (by euclid_finish)
  have nDC : ∀ x : Space.Point, x.onLine HG → ¬ x.onLine DC := fun x h₁ h₂ =>
    hπ x (by euclid_finish) (by euclid_finish)
  have hbτ₃ : ¬ b.onPlane τ₃ := fun h => hτ' b h bτ₄
  have haτ₄ : ¬ a.onPlane τ₄ := hτ' a aτ₃
  have hcτ₃ : ¬ c.onPlane τ₃ := fun h => hτ' c h cτ₄
  have hdτ₄ : ¬ d.onPlane τ₄ := hτ' d dτ₃
  -- the upper ends on `ef`, `hg` in the planes of `ae'h'd`, `bf'g'c`
  obtain ⟨e'', he, heτ⟩ := meets_parallel a b EF AB σ₁ τ₃ ⟨by euclid_finish,
    by euclid_finish, aAB, aτ₃, bAB, hbτ₃, nAB⟩
  obtain ⟨f'', hf, hfτ⟩ := meets_parallel b a EF AB σ₁ τ₄ ⟨by euclid_finish,
    by euclid_finish, bAB, bτ₄, aAB, haτ₄, nAB⟩
  obtain ⟨h'', hh, hhτ⟩ := meets_parallel d c HG DC σ₂ τ₃ ⟨by euclid_finish,
    by euclid_finish, dDC, dτ₃, cDC, hcτ₃, nDC⟩
  obtain ⟨g'', hg, hgτ⟩ := meets_parallel c d HG DC σ₂ τ₄ ⟨by euclid_finish,
    by euclid_finish, cDC, cτ₄, dDC, hdτ₄, nDC⟩
  have R : Parallelepiped a b c d e'' f'' g'' h'' π₁ π₂ σ₁ σ₂ τ₃ τ₄ :=
    ⟨hπ, hσ, hτ', a₁, b₁, c₁, d₁, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish, aσ, bσ, by euclid_finish, by euclid_finish, dσ, cσ, by
        euclid_finish,
      by euclid_finish, aτ₃, dτ₃, hhτ, heτ, bτ₄, cτ₄, hgτ, hfτ⟩
  -- each is equal to it [Prop. 11.29]
  have h₁ := proposition_29 a b c d e f g h e'' f'' g'' h'' π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ ⟨P, R⟩
  have h₂ := proposition_29 a d c b e'' h'' g'' f'' e' h' g' f' π₁ π₂ τ₃ τ₄ σ₁ σ₂ σ₃ σ₄
    ⟨R.turn₂, Q.turn₂⟩
  have h₃ := size_solid_turn₂ a b c d e'' f'' g'' h''
  have h₄ := size_solid_turn₂ a b c d e' f' g' h'
  linarith

end Elements.Book11
