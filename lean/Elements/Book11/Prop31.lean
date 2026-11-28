import Elements.Book11.Prop30

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- The parallelepiped seen from its corner `b`. -/
theorem Parallelepiped.mirror {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Parallelepiped b a d c f e h g π₁ π₂ σ₁ σ₂ τ₂ τ₁ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨hπ, hσ, fun p h₁ h₂ => hτ p h₂ h₁, b₁, a₁, d₁, c₁, f₂, e₂, h₂, g₂,
    bσ, aσ, eσ, fσ,
    cσ, dσ, hσ', gσ, bτ, cτ, gτ, fτ, aτ, dτ, hτ', eτ⟩

/-- The volumes for `size_mirror`: the face `abfe` cut by either diagonal, the prisms on
its triangles along `ad` cut and turned about the centres `o`, `o'` of `abfe`, `dcgh`. -/
theorem mirror_volume : ∀ (a b c d e f g h o o' z₁ z₂ k₁ k₂ k₃ k₄ k₅ k₆ : Space.Point),
    Space.between a o f ∧ Space.between b o e ∧ Space.between d o' g ∧
    Space.between c o' h ∧ Space.between a z₁ g ∧ Space.between o z₁ o' ∧
    Space.between b z₂ h ∧ Space.between o z₂ o' ∧ Space.between a k₁ c ∧
    Space.between b k₁ d ∧ Space.between a k₂ h ∧ Space.between e k₂ d ∧
    Space.between b k₃ g ∧ Space.between f k₃ c ∧ Space.between e k₄ g ∧
    Space.between f k₄ h ∧ Space.between f k₅ o' ∧ Space.between o k₅ g ∧
    Space.between o k₆ h ∧ Space.between e k₆ o' →
    size (solid a b c d e f g h) = size (solid b a d c f e h g) := by
  rintro a b c d e f g h o o' z₁ z₂ k₁ k₂ k₃ k₄ k₅ k₆
    ⟨o₁, o₂, o₁', o₂', z₁₁, z₁₂, z₂₁, z₂₂,
    k₁₁, k₁₂, k₂₁, k₂₂, k₃₁, k₃₂, k₄₁, k₄₂, k₅₁, k₅₂, k₆₁, k₆₂⟩
  have hS : size (solid a b c d e f g h) =
      size (prism a b f d c g) + size (prism a e f d h g) := by
    simp only [size_solid, size_prism]
    ring
  have hM : size (solid b a d c f e h g) =
      size (prism b a e c d h) + size (prism b f e c g h) := by
    simp only [size_solid, size_prism]
    ring
  have s₁ := prism_split b a f o c d g o' z₁ ⟨o₁, o₁', z₁₁, z₁₂⟩
  have s₂ := prism_split e a f o h d g o' z₁ ⟨o₁, o₁', z₁₁, z₁₂⟩
  have s₃ := prism_split a b e o d c h o' z₂ ⟨o₂, o₂', z₂₁, z₂₂⟩
  have s₄ := prism_split f b e o g c h o' z₂ ⟨o₂, o₂', z₂₁, z₂₂⟩
  have t₁ := prism_swap₁ a b f d c g k₁ ⟨k₁₁, k₁₂⟩
  have t₂ := prism_swap₁ a e f d h g k₂ ⟨k₂₁, k₂₂⟩
  have t₃ := prism_swap₁ a b e d c h k₁ ⟨k₁₁, k₁₂⟩
  have t₄ := prism_swap₁ b f e c g h k₃ ⟨k₃₁, k₃₂⟩
  have m₁ := prism_swap₁ a b o d c o' k₁ ⟨k₁₁, k₁₂⟩
  have m₂ := prism_swap₂ b f o c g o' k₅ ⟨k₅₁, k₅₂⟩
  have m₃ := prism_swap₁ b f o c g o' k₃ ⟨k₃₁, k₃₂⟩
  have m₄ := prism_swap₁ a e o d h o' k₂ ⟨k₂₁, k₂₂⟩
  have m₅ := prism_swap₂ a o e d o' h k₆ ⟨k₆₁, k₆₂⟩
  have m₆ := prism_swap₁ o e f o' h g k₆ ⟨k₆₁, k₆₂⟩
  have m₇ := prism_swap₂ o e f o' h g k₄ ⟨k₄₁, k₄₂⟩
  have m₈ := prism_swap₁ f o e g o' h k₅ ⟨k₅₁, k₅₂⟩
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- A parallelepiped is the same solid seen from its corner `b`: its six tetrahedra about
the diagonal `bh` are those about `ag`, cut and turned [`mirror_volume`]. -/
theorem Parallelepiped.size_mirror {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    size (solid a b c d e f g h) = size (solid b a d c f e h g) := by
  obtain ⟨⟨ψ₃, aψ, fψ, gψ, dψ⟩, -, -⟩ := P.turn₁.diag
  obtain ⟨⟨ψ₄, bψ, eψ, hψ, cψ⟩, -, -⟩ := P.mirror.turn₁.diag
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ₂,
    aτ, dτ, hτ₁, eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hπ a a₁
  have := hπ b b₁
  have := hπ c c₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hσ e eσ
  have := hσ f fσ
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ₁
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨EF, eEF, fEF⟩ := Space.line_from_points e f (by euclid_finish)
  obtain ⟨HG, hHG, gHG⟩ := Space.line_from_points h g (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨EH, eEH, hEH⟩ := Space.line_from_points e h (by euclid_finish)
  obtain ⟨FG, fFG, gFG⟩ := Space.line_from_points f g (by euclid_finish)
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨BF, bBF, fBF⟩ := Space.line_from_points b f (by euclid_finish)
  obtain ⟨DH, dDH, hDH⟩ := Space.line_from_points d h (by euclid_finish)
  obtain ⟨CG, cCG, gCG⟩ := Space.line_from_points c g (by euclid_finish)
  obtain ⟨AF, aAF, fAF⟩ := Space.line_from_points a f (by euclid_finish)
  obtain ⟨DG, dDG, gDG⟩ := Space.line_from_points d g (by euclid_finish)
  obtain ⟨BE, bBE, eBE⟩ := Space.line_from_points b e (by euclid_finish)
  obtain ⟨CH, cCH, hCH⟩ := Space.line_from_points c h (by euclid_finish)
  have nσ : ∀ (L M : Space.Line), L.inPlane σ₁ → M.inPlane σ₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hσ p (by euclid_finish) (by euclid_finish)
  have nπ : ∀ (L M : Space.Line), L.inPlane π₁ → M.inPlane π₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hπ p (by euclid_finish) (by euclid_finish)
  have nτ : ∀ (L M : Space.Line), L.inPlane τ₁ → M.inPlane τ₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hτ p (by euclid_finish) (by euclid_finish)
  -- the centres of `abfe`, `dcgh`
  obtain ⟨o, ho₁, ho₂⟩ := pgram_space a b e f AB EF AE BF σ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAB, bAB, eEF, fEF,
      aAE, eAE, bBF,
    fBF, by euclid_finish, nπ AB EF (by euclid_finish) (by euclid_finish),
    nτ AE BF (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨o', ho₁', ho₂'⟩ := pgram_space d c h g DC HG DH CG σ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, dDC, cDC, hHG, gHG,
      dDH, hDH, cCG,
    gCG, by euclid_finish, nπ DC HG (by euclid_finish) (by euclid_finish),
    nτ DH CG (by euclid_finish) (by euclid_finish)⟩
  have oo' : o ≠ o' := fun h' => hσ o (by euclid_finish) (h' ▸ by euclid_finish)
  obtain ⟨OO, oOO, o'OO⟩ := Space.line_from_points o o' oo'
  have hOO₃ : OO.inPlane ψ₃ := by euclid_finish
  have hOO₄ : OO.inPlane ψ₄ := by euclid_finish
  -- `oo'` does not meet `fg`, `eh`: the common sections of the planes through the
  -- diagonals with the plane `efgh`
  have nFG : ∀ p : Space.Point, p.onLine FG → ¬ p.onLine OO := fun p h₁ h₂ =>
    nτ EH FG (by euclid_finish) (by euclid_finish) p (on_line_of_planes p b EH ψ₄ π₂
      ⟨by euclid_finish, by euclid_finish, bψ, by assumption, by euclid_finish,
        by euclid_finish⟩) h₁
  have nEH : ∀ p : Space.Point, p.onLine EH → ¬ p.onLine OO := fun p h₁ h₂ =>
    nτ EH FG (by euclid_finish) (by euclid_finish) p h₁ (on_line_of_planes p a FG ψ₃ π₂
      ⟨by euclid_finish, by euclid_finish, aψ, by assumption, by euclid_finish,
        by euclid_finish⟩)
  have rv : ∀ {x y z : Space.Point}, Space.between x y z → Space.between z y x :=
    fun h => (Space.between_symm _ _ _ h).1
  obtain ⟨z₁, hz₁, hz₁'⟩ := cross_space g a f o o' o DG AF OO FG ψ₃ ⟨by euclid_finish,
    by euclid_finish, hOO₃, by euclid_finish, gDG, by euclid_finish, o'OO, aAF,
    by euclid_finish, oOO,
    fun p h₁ h₂ => nσ AF DG (by euclid_finish) (by euclid_finish) p h₂ h₁,
    gFG, fFG, nFG, oOO, rv ho₁⟩
  obtain ⟨z₂, hz₂, hz₂'⟩ := cross_space h b e o o' o CH BE OO EH ψ₄ ⟨by euclid_finish,
    by euclid_finish, hOO₄, by euclid_finish, hCH, by euclid_finish, o'OO, bBE,
    by euclid_finish, oOO,
    fun p h₁ h₂ => nσ BE CH (by euclid_finish) (by euclid_finish) p h₂ h₁,
    hEH, eEH, nEH, oOO, rv ho₂⟩
  obtain ⟨k₁, hk₁, hk₁'⟩ := pgram_space a b d c AB DC AD BC π₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAB, bAB, dDC, cDC, aAD, dAD,
    bBC, cBC, by euclid_finish, nσ AB DC (by euclid_finish) (by euclid_finish),
    nτ AD BC (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₂, hk₂, hk₂'⟩ := pgram_space a e d h AE DH AD EH τ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAE, eAE, dDH, hDH, aAD, dAD,
    eEH, hEH, by euclid_finish, nσ AE DH (by euclid_finish) (by euclid_finish),
    nπ AD EH (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₃, hk₃, hk₃'⟩ := pgram_space b f c g BF CG BC FG τ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, bBF, fBF, cCG, gCG, bBC, cBC,
    fFG, gFG, by euclid_finish, nσ BF CG (by euclid_finish) (by euclid_finish),
    nπ BC FG (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₄, hk₄, hk₄'⟩ := pgram_space e f h g EF HG EH FG π₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, eEF, fEF, hHG, gHG, eEH, hEH,
    fFG, gFG, by euclid_finish, nσ EF HG (by euclid_finish) (by euclid_finish),
    nτ EH FG (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₅, hk₅, hk₅'⟩ := pgram_space f o g o' AF DG FG OO ψ₃ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hOO₃, fAF, by euclid_finish, gDG, by
      euclid_finish,
    fFG, gFG, oOO, o'OO, by euclid_finish,
    nσ AF DG (by euclid_finish) (by euclid_finish), nFG⟩
  obtain ⟨k₆, hk₆, hk₆'⟩ := pgram_space o e o' h BE CH OO EH ψ₄ ⟨by euclid_finish,
    by euclid_finish, hOO₄, by euclid_finish, by euclid_finish, eBE, by
      euclid_finish, hCH,
    oOO, o'OO, eEH, hEH, by euclid_finish,
    nσ BE CH (by euclid_finish) (by euclid_finish), fun p h₁ h₂ => nEH p h₂ h₁⟩
  exact mirror_volume a b c d e f g h o o' z₁ z₂ k₁ k₂ k₃ k₄ k₅ k₆ ⟨ho₁, ho₂, ho₁', ho₂',
    rv hz₁, rv hz₁', rv hz₂, rv hz₂', hk₁, hk₁', hk₂, hk₂', hk₃, hk₃', hk₄,
      hk₄', hk₅, hk₅',
    hk₆, hk₆'⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- From a point `x` of a plane `π₁`, the perpendicular [Prop. 11.12] meets a parallel
plane `π₂` at `x'` [`meets_parallel_plane`]. -/
theorem top_exists : ∀ (x e : Space.Point) (π₁ π₂ : Space.Plane),
    x.onPlane π₁ ∧ e.onPlane π₂ ∧ ParallelPlanes π₁ π₂ →
    ∃ x' : Space.Point, x'.onPlane π₂ ∧ RightToPlane x' x π₁ := by
  rintro x e π₁ π₂ ⟨hx, he, hπ⟩
  obtain ⟨d₀, hR⟩ := proposition_12 x π₁ hx
  have hd₀ : d₀ ≠ x := fun h => hR.2.1 (h ▸ hx)
  obtain ⟨N, hxN, hdN⟩ := Space.line_from_points x d₀ hd₀.symm
  obtain ⟨ρ, hNρ, heρ⟩ := Space.plane_from_line N e
  obtain ⟨x', hx'N, hx'⟩ := meets_parallel_plane x e N ρ π₁ π₂ ⟨hNρ, hxN, hx,
    fun h => hR.2.1 (by euclid_finish), fun p h₁ h₂ => hπ p h₂ h₁, heρ, he⟩
  have hx'x : x' ≠ x := fun h => hπ x hx (h ▸ hx')
  exact ⟨x', hx', RightToPlane.of_on_line d₀ x x' N π₁ ⟨hR, hdN, hxN, hx'N, hx'x⟩⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- A parallelogram `abcd` in a plane `π₁`, with `e`, `f`, `g`, `h` on a parallel plane
`π₂` at right angles above its vertices: a parallelepiped, its sides in the planes `σ₁`,
`σ₂`, `τ₁`, `τ₂` through `ab`, `dc`, `ad`, `bc`. The straight lines standing up are
parallel [Prop. 11.6], and the opposite sides' planes parallel [Prop. 11.15]. -/
theorem right_solid : ∀ (a b c d e f g h : Space.Point) (AB DC AD BC : Space.Line)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
    ParallelPlanes π₁ π₂ ∧ a.onLine AB ∧ b.onLine AB ∧ d.onLine DC ∧ c.onLine DC ∧
    a.onLine AD ∧ d.onLine AD ∧ b.onLine BC ∧ c.onLine BC ∧ AB.inPlane π₁ ∧
    DC.inPlane π₁ ∧ AD.inPlane π₁ ∧ BC.inPlane π₁ ∧ a ≠ b ∧ a ≠ d ∧
    (∀ p : Space.Point, p.onLine AB → ¬ p.onLine DC) ∧
    (∀ p : Space.Point, p.onLine AD → ¬ p.onLine BC) ∧
    e.onPlane π₂ ∧ f.onPlane π₂ ∧ g.onPlane π₂ ∧ h.onPlane π₂ ∧ RightToPlane e a π₁ ∧
    RightToPlane f b π₁ ∧ RightToPlane g c π₁ ∧ RightToPlane h d π₁ ∧ a.onPlane σ₁ ∧
    b.onPlane σ₁ ∧ e.onPlane σ₁ ∧ d.onPlane σ₂ ∧ c.onPlane σ₂ ∧ h.onPlane σ₂ ∧
    a.onPlane τ₁ ∧ d.onPlane τ₁ ∧ e.onPlane τ₁ ∧ b.onPlane τ₂ ∧ c.onPlane τ₂ ∧
    f.onPlane τ₂ → Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ := by
  rintro a b c d e f g h AB DC AD BC π₁ π₂ σ₁ σ₂ τ₁ τ₂ ⟨hπ, aAB, bAB, dDC, cDC, aAD, dAD,
    bBC, cBC, hAB, hDC, hAD, hBC, hab, had, nAB, nAD, e₂, f₂, g₂, h₂, Ra, Rb,
      Rc, Rd, aσ, bσ,
    eσ, dσ, cσ, hσ, aτ, dτ, eτ, bτ, cτ, fτ⟩
  have a₁ := Ra.1
  have b₁ := Rb.1
  have c₁ := Rc.1
  have d₁ := Rd.1
  have := Ra.2.1
  have := Rb.2.1
  have := Rc.2.1
  have := Rd.2.1
  have hbc : b ≠ c := fun h' => nAB b bAB (h' ▸ cDC)
  have hdc : d ≠ c := fun h' => nAD d dAD (h' ▸ cBC)
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨BF, bBF, fBF⟩ := Space.line_from_points b f (by euclid_finish)
  obtain ⟨CG, cCG, gCG⟩ := Space.line_from_points c g (by euclid_finish)
  obtain ⟨DH, dDH, hDH⟩ := Space.line_from_points d h (by euclid_finish)
  -- the straight lines standing up are parallel [Prop. 11.6]
  have pab := proposition_6 e a f b AE BF π₁ ⟨Ra, Rb, hab, eAE, aAE, fBF, bBF⟩
  have pad := proposition_6 e a h d AE DH π₁ ⟨Ra, Rd, had, eAE, aAE, hDH, dDH⟩
  have pdc := proposition_6 h d g c DH CG π₁ ⟨Rd, Rc, hdc, hDH, dDH, gCG, cCG⟩
  have pbc := proposition_6 f b g c BF CG π₁ ⟨Rb, Rc, hbc, fBF, bBF, gCG, cCG⟩
  -- so the upper ends are in the planes of the sides
  have inplane : ∀ (x y z w : Space.Point) (L X Y : Space.Line) (ρ : Space.Plane),
      x.onLine L → y.onLine L → x ≠ y → L.inPlane π₁ → z.onLine X → x.onLine X →
      w.onLine Y → y.onLine Y → Parallel X Y → x.onPlane ρ → y.onPlane ρ →
      z.onPlane ρ → ¬ z.onPlane π₁ → w.onPlane ρ := by
    rintro x y z w L X Y ρ hx hy hxy hL hz hx' hw hy' ⟨μ, hXμ, hYμ, -⟩ hxρ hyρ hzρ hzπ
    have : μ = ρ := Space.plane_unique x y z L μ ρ ⟨hxy, hx, hy,
      fun h' => hzπ (by euclid_finish), by euclid_finish, by euclid_finish, by
        euclid_finish,
      hxρ, hyρ, hzρ⟩
    subst this
    euclid_finish
  have fσ := inplane a b e f AB AE BF σ₁ aAB bAB hab hAB eAE aAE fBF bBF pab aσ bσ eσ
    Ra.2.1
  have gσ := inplane d c h g DC DH CG σ₂ dDC cDC hdc hDC hDH dDH gCG cCG pdc
    dσ cσ hσ Rd.2.1
  have hτ := inplane a d e h AD AE DH τ₁ aAD dAD had hAD eAE aAE hDH dDH pad aτ dτ eτ
    Ra.2.1
  have gτ := inplane b c f g BC BF CG τ₂ bBC cBC hbc hBC fBF bBF gCG cCG pbc bτ cτ fτ
    Rb.2.1
  -- the opposite planes are parallel [Prop. 11.15]
  have haσ : ¬ a.onPlane σ₂ := fun h' => nAB a aAB (on_line_of_planes a h DC σ₂ π₁
    ⟨by euclid_finish, hDC, hσ, Rd.2.1, h', a₁⟩)
  have haτ : ¬ a.onPlane τ₂ := fun h' => nAD a aAD (on_line_of_planes a f BC τ₂ π₁
    ⟨by euclid_finish, hBC, fτ, Rb.2.1, h', a₁⟩)
  have heAB : ¬ e.onLine AB := fun h' => Ra.2.1 (by euclid_finish)
  have heAD : ¬ e.onLine AD := fun h' => Ra.2.1 (by euclid_finish)
  have pσ := proposition_15 b a e AB AE DC DH σ₁ σ₂ ⟨bAB, aAB, aAE, eAE, hab.symm,
    fun h' => Ra.2.1 (h' ▸ a₁), fun h' => heAB (h' ▸ eAE), ⟨π₁, hAB, hDC, nAB⟩, pad,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, haσ⟩
  have pτ := proposition_15 d a e AD AE BC BF τ₁ τ₂ ⟨dAD, aAD, aAE, eAE, had.symm,
    fun h' => Ra.2.1 (h' ▸ a₁), fun h' => heAD (h' ▸ eAE), ⟨π₁, hAD, hBC, nAD⟩, pab,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, haτ⟩
  exact ⟨hπ, pσ, pτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ,
    gσ, hσ, aτ, dτ,
    hτ, eτ, bτ, cτ, gτ, fτ⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The points `x'`, `y'`, `z'` of a parallel plane at right angles above `x`, `y`, `z`
keep their order: the perpendiculars are parallels in one plane [Props. 11.6, 11.16]. -/
theorem between_tops : ∀ (x y z x' y' z' : Space.Point) (L : Space.Line)
    (π₁ π₂ : Space.Plane),
    ParallelPlanes π₁ π₂ ∧ x.onLine L ∧ y.onLine L ∧ z.onLine L ∧ L.inPlane π₁ ∧
    Space.between x y z ∧ x'.onPlane π₂ ∧ y'.onPlane π₂ ∧ z'.onPlane π₂ ∧
    RightToPlane x' x π₁ ∧ RightToPlane y' y π₁ ∧ RightToPlane z' z π₁ →
    Space.between x' y' z' := by
  rintro x y z x' y' z' L π₁ π₂ ⟨hπ, hx, hy, hz, hL, hb, x₂, y₂, z₂, Rx, Ry, Rz⟩
  have := Rx.2.1
  have := Ry.2.1
  have := Rz.2.1
  have hxy : x ≠ y := (Space.between_symm _ _ _ hb).2.1
  have hxz : x ≠ z := (Space.between_symm _ _ _ hb).2.2.1
  have hyz : y ≠ z := (Space.between_symm _ _ _ hb).2.2.2.1
  obtain ⟨X, xX, x'X⟩ := Space.line_from_points x x' (fun h => Rx.2.1 (h ▸ Rx.1))
  obtain ⟨Y, yY, y'Y⟩ := Space.line_from_points y y' (fun h => Ry.2.1 (h ▸ Ry.1))
  obtain ⟨Z, zZ, z'Z⟩ := Space.line_from_points z z' (fun h => Rz.2.1 (h ▸ Rz.1))
  obtain ⟨ρ, hXρ, hZρ, pxz⟩ := proposition_6 x' x z' z X Z π₁
    ⟨Rx, Rz, hxz, x'X, xX, z'Z, zZ⟩
  obtain ⟨μ, hXμ, hYμ, pxy⟩ := proposition_6 x' x y' y X Y π₁
    ⟨Rx, Ry, hxy, x'X, xX, y'Y, yY⟩
  obtain ⟨-, -, -, pyz⟩ := proposition_6 y' y z' z Y Z π₁ ⟨Ry, Rz, hyz, y'Y, yY, z'Z, zZ⟩
  have hLρ : L.inPlane ρ := by euclid_finish
  have : μ = ρ := Space.plane_unique x y x' L μ ρ ⟨hxy, hx, hy,
    fun h => Rx.2.1 (by euclid_finish), by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  subst this
  have hx'z' : x' ≠ z' := fun h => pxz x' x'X (h ▸ z'Z)
  obtain ⟨L', x'L', z'L'⟩ := Space.line_from_points x' z' hx'z'
  have y'L' := on_line_of_planes y' x L' μ π₂ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, hπ x Rx.1, by euclid_finish, y₂⟩
  exact between_strip x y z x' y' z' L L' X Y Z μ ⟨hLρ, by euclid_finish, hXμ, hYμ, hZρ,
    hx, hy, hz, x'L', y'L', z'L', xX, x'X, yY, y'Y, zZ, z'Z,
    fun p h₁ h₂ => hπ p (by euclid_finish) (by euclid_finish), pxy, pyz, pxz, hb⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Perpendiculars from a plane `π₂` to a parallel plane `π₁` are equal: two are parallel
[Prop. 11.6], and with the common sections they make a parallelogram [Props. 11.16,
1.34]. -/
theorem height_unique : ∀ (p q : Space.Point) (π₁ π₂ : Space.Plane) (t : ℝ),
    ParallelPlanes π₁ π₂ ∧ Height π₂ π₁ t ∧ p.onPlane π₂ ∧ RightToPlane p q π₁ →
    Space.dist p q = t := by
  rintro p q π₁ π₂ t ⟨hπ, ⟨p₀, q₀, hp₀, R₀, rfl⟩, hp, R⟩
  have := R.2.1
  have := R₀.2.1
  have hq := R.1
  have hq₀ := R₀.1
  have hpq : p ≠ q := fun h => R.2.1 (h ▸ hq)
  have hpq₀ : p₀ ≠ q₀ := fun h => R₀.2.1 (h ▸ hq₀)
  obtain ⟨PQ, pPQ, qPQ⟩ := Space.line_from_points p q hpq
  obtain ⟨PQ₀, pPQ₀, qPQ₀⟩ := Space.line_from_points p₀ q₀ hpq₀
  by_cases hqq : q = q₀
  · -- the same foot: the same perpendicular [Prop. 11.13], and the same point of `π₂`
    subst hqq
    have := proposition_13 q p₀ p PQ₀ π₁ ⟨R₀, R, same_side_of_parallel p₀ p π₁ π₂
      ⟨hπ, hp₀, hp⟩, qPQ₀, pPQ₀⟩
    have : p = p₀ := by
      by_contra hne
      exact hπ q hq (by euclid_finish)
    rw [this]
  · obtain ⟨ρ, hρ, hρ₀, hpar⟩ := proposition_6 p q p₀ q₀ PQ PQ₀ π₁
      ⟨R, R₀, hqq, pPQ, qPQ, pPQ₀, qPQ₀⟩
    have hpp : p ≠ p₀ := fun h => hpar p pPQ (h ▸ pPQ₀)
    obtain ⟨QQ, qQQ, q₀QQ⟩ := Space.line_from_points q q₀ hqq
    obtain ⟨PP, pPP, p₀PP⟩ := Space.line_from_points p p₀ hpp
    obtain ⟨_, _, _, h₂⟩ := proposition_16 QQ PP π₁ π₂ ρ ⟨hπ, by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish⟩
    have h₃ := proposition_1_34 q p p₀ q₀ PQ PQ₀ QQ PP ρ ⟨qPQ, pPQ, qPQ₀, pPQ₀, qQQ, q₀QQ,
      pPP, p₀PP, hpq.symm, hqq, hρ, hρ₀, by euclid_finish, by euclid_finish, hpar, h₂⟩
    have := Space.dist_symm p q
    have := Space.dist_symm p₀ q₀
    linarith [h₃.1]

/-- Two sides and the angle between [Prop. 1.4], in space. -/
theorem sas_dist : ∀ (x y z x' y' z' : Space.Point) (L L' : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y ∧ ¬ z.onLine L ∧ x'.onLine L' ∧ y'.onLine L' ∧
    x' ≠ y' ∧ ¬ z'.onLine L' ∧ Space.dist x y = Space.dist x' y' ∧
    Space.dist x z = Space.dist x' z' ∧ Space.angle y x z = Space.angle y' x' z' →
    Space.dist y z = Space.dist y' z' := by
  rintro x y z x' y' z' L L' ⟨hx, hy, hxy, hz, hx', hy', hxy', hz', h₁, h₂, h₃⟩
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hxz' : x' ≠ z' := fun h => hz' (h ▸ hx')
  have hyz' : y' ≠ z' := fun h => hz' (h ▸ hy')
  obtain ⟨XZ, xXZ, zXZ⟩ := Space.line_from_points x z hxz
  obtain ⟨YZ, yYZ, zYZ⟩ := Space.line_from_points y z hyz
  obtain ⟨XZ', xXZ', zXZ'⟩ := Space.line_from_points x' z' hxz'
  obtain ⟨YZ', yYZ', zYZ'⟩ := Space.line_from_points y' z' hyz'
  exact (proposition_1_4 x y z x' y' z' L YZ XZ L' YZ' XZ' ⟨by euclid_finish,
    by euclid_finish, h₁, h₂, h₃⟩).1

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- Def. 11.10 for parallelepipeds standing at right angles to their bases: with the sides
`ab`, `ad` and the angle between them equal, and the same height, they are equal and
similar. Their tetrahedra have equal edges: the base's [Props. 1.34, 1.4], and those
across faces at right angles to it [Prop. 1.4]. -/
theorem right_congr : ∀ (a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a' b' c' d' e' f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧
    RightToPlane f b π₁ ∧ RightToPlane g c π₁ ∧ RightToPlane h d π₁ ∧
    RightToPlane f' b' π₁' ∧ RightToPlane g' c' π₁' ∧ RightToPlane h' d' π₁' ∧
    Space.dist a b = Space.dist a' b' ∧ Space.dist a d = Space.dist a' d' ∧
    Space.angle d a b = Space.angle d' a' b' ∧ Space.dist a e = Space.dist a' e' →
    size (solid a b c d e f g h) = size (solid a' b' c' d' e' f' g' h') := by
  rintro a b c d e f g h a' b' c' d' e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂'
    ⟨P, Q, Rb, Rc, Rd, Rb', Rc', Rd', hab, had, hang, hae⟩
  -- the faces [Props. 1.34, 11.24]
  obtain ⟨u₁, u₂⟩ := P.face
  obtain ⟨u₃, u₄⟩ := P.turn₁.face
  obtain ⟨u₅, u₆⟩ := P.turn₂.turn₁.face
  obtain ⟨u₇, u₈⟩ := P.turn₁.flip.face
  obtain ⟨u₉, u₁₀⟩ := P.flip.face
  obtain ⟨-, u₁₁, -⟩ := P.diag
  obtain ⟨-, -, k₁⟩ := P.base_angles
  obtain ⟨v₁, v₂⟩ := Q.face
  obtain ⟨v₃, v₄⟩ := Q.turn₁.face
  obtain ⟨v₅, v₆⟩ := Q.turn₂.turn₁.face
  obtain ⟨v₇, v₈⟩ := Q.turn₁.flip.face
  obtain ⟨v₉, v₁₀⟩ := Q.flip.face
  obtain ⟨-, v₁₁, -⟩ := Q.diag
  obtain ⟨-, -, k₁'⟩ := Q.base_angles
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, -, -, -, -, aσ, bσ, -, -, dσ, cσ, -,
    -, aτ, dτ, -, -,
    bτ, cτ, -, -⟩ := P
  obtain ⟨hπ', hσ', hτ', a₁', b₁', c₁', d₁', -, -, -, -, aσ', bσ', -, -, dσ', cσ', -, -,
    aτ', dτ', -, -, bτ', cτ', -, -⟩ := Q
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hσ' a' aσ'
  have := hσ' b' bσ'
  have := hτ' a' aτ'
  have := hτ' d' dτ'
  have := Rb.2.1
  have := Rc.2.1
  have := Rd.2.1
  have := Rb'.2.1
  have := Rc'.2.1
  have := Rd'.2.1
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨CD, cCD, dCD⟩ := Space.line_from_points c d (by euclid_finish)
  obtain ⟨AB', aAB', bAB'⟩ := Space.line_from_points a' b' (by euclid_finish)
  obtain ⟨BC', bBC', cBC'⟩ := Space.line_from_points b' c' (by euclid_finish)
  obtain ⟨CD', cCD', dCD'⟩ := Space.line_from_points c' d' (by euclid_finish)
  obtain ⟨DA, dDA, aDA⟩ := Space.line_from_points d a (by euclid_finish)
  obtain ⟨DA', dDA', aDA'⟩ := Space.line_from_points d' a' (by euclid_finish)
  have r := fun (x y z : Space.Point) (π : Space.Plane) (R : RightToPlane x y π)
    (hz : z.onPlane π) (hzy : z ≠ y) => R.2.2 z hz hzy
  -- the diagonal `ac` [Prop. 1.4]
  have dac := sas_dist b a c b' a' c' AB AB'
    ⟨bAB, aAB, by euclid_finish, by euclid_finish,
    bAB', aAB', by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by linarith⟩
  -- the edges across the faces at right angles to the base [Prop. 1.4]
  have rt : ∀ (x y z x' y' z' : Space.Point), x.onPlane π₁ → y.onPlane π₁ → y ≠ x →
      RightToPlane z x π₁ → x'.onPlane π₁' → y'.onPlane π₁' → y' ≠ x' →
      RightToPlane z' x' π₁' → Space.dist x y = Space.dist x' y' →
      Space.dist x z = Space.dist x' z' → Space.dist y z = Space.dist y' z' := by
    intro x y z x' y' z' hx hy hyx R hx' hy' hyx' R' h₁ h₂
    obtain ⟨XY, xXY, yXY⟩ := Space.line_from_points x y hyx.symm
    obtain ⟨XY', xXY', yXY'⟩ := Space.line_from_points x' y' hyx'.symm
    have hzx : z ≠ x := fun h => R.2.1 (h ▸ hx)
    have hzx' : z' ≠ x' := fun h => R'.2.1 (h ▸ hx')
    have k := R.2.2 y hy hyx
    have k' := R'.2.2 y' hy' hyx'
    have := Space.angle_symm z x y ⟨hzx, hyx⟩
    have := Space.angle_symm z' x' y' ⟨hzx', hyx'⟩
    exact sas_dist x y z x' y' z' XY XY'
      ⟨xXY, yXY, hyx.symm, fun h => R.2.1 (by euclid_finish),
      xXY', yXY', hyx'.symm, fun h => R'.2.1 (by euclid_finish), h₁, h₂, by linarith⟩
  have dba : Space.dist b a = Space.dist b' a' := by euclid_finish
  have dad : Space.dist d a = Space.dist d' a' := by euclid_finish
  have dca : Space.dist c a = Space.dist c' a' := by euclid_finish
  have dbf : Space.dist b f = Space.dist b' f' := by linarith
  have dcg : Space.dist c g = Space.dist c' g' := by linarith
  have ddh : Space.dist d h = Space.dist d' h' := by linarith
  have dcb : Space.dist c b = Space.dist c' b' := by euclid_finish
  have dcd : Space.dist c d = Space.dist c' d' := by euclid_finish
  have daf := rt b a f b' a' f' b₁ a₁ (by euclid_finish) Rb b₁' a₁' (by euclid_finish) Rb'
    dba dbf
  have dag := rt c a g c' a' g' c₁ a₁ (by euclid_finish) Rc c₁' a₁' (by euclid_finish) Rc'
    dca dcg
  have dbg := rt c b g c' b' g' c₁ b₁ (by euclid_finish) Rc c₁' b₁' (by euclid_finish) Rc'
    dcb dcg
  have ddg := rt c d g c' d' g' c₁ d₁ (by euclid_finish) Rc c₁' d₁' (by euclid_finish) Rc'
    dcd dcg
  have dah := rt d a h d' a' h' d₁ a₁ (by euclid_finish) Rd d₁' a₁' (by euclid_finish) Rd'
    dad ddh
  have dfg : Space.dist f g = Space.dist f' g' := by linarith
  have def' : Space.dist e f = Space.dist e' f' := by linarith
  have deg : Space.dist e g = Space.dist e' g' := by linarith
  have dhg : Space.dist h g = Space.dist h' g' := by linarith
  have deh : Space.dist e h = Space.dist e' h' := by linarith
  have ddc : Space.dist d c = Space.dist d' c' := by linarith
  have dbc : Space.dist b c = Space.dist b' c' := by linarith
  have vc := Space.volume_congr
  have w₁ := vc a b c g a' b' c' g' ⟨hab, by linarith, dag, dbc, dbg, dcg⟩
  have w₂ := vc a b f g a' b' f' g' ⟨hab, daf, dag, dbf, dbg, dfg⟩
  have w₃ := vc a e f g a' e' f' g' ⟨hae, daf, dag, def', deg, dfg⟩
  have w₄ := vc a d c g a' d' c' g' ⟨had, by linarith, dag, ddc, ddg, dcg⟩
  have w₅ := vc a d h g a' d' h' g' ⟨had, by linarith, dag, ddh, ddg, dhg⟩
  have w₆ := vc a e h g a' e' h' g' ⟨hae, by linarith, dag, deh, deg, dhg⟩
  simp only [size_solid, size_prism]
  linarith

/-- Two sides and the angle between [Prop. 1.4], in space: the triangles are equal. -/
theorem sas_area : ∀ (x y z x' y' z' : Space.Point) (L L' : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y ∧ ¬ z.onLine L ∧ x'.onLine L' ∧ y'.onLine L' ∧
    x' ≠ y' ∧ ¬ z'.onLine L' ∧ Space.dist x y = Space.dist x' y' ∧
    Space.dist x z = Space.dist x' z' ∧ Space.angle y x z = Space.angle y' x' z' →
    Space.area x y z = Space.area x' y' z' := by
  rintro x y z x' y' z' L L' ⟨hx, hy, hxy, hz, hx', hy', hxy', hz', h₁, h₂, h₃⟩
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hxz' : x' ≠ z' := fun h => hz' (h ▸ hx')
  have hyz' : y' ≠ z' := fun h => hz' (h ▸ hy')
  obtain ⟨XZ, xXZ, zXZ⟩ := Space.line_from_points x z hxz
  obtain ⟨YZ, yYZ, zYZ⟩ := Space.line_from_points y z hyz
  obtain ⟨XZ', xXZ', zXZ'⟩ := Space.line_from_points x' z' hxz'
  obtain ⟨YZ', yYZ', zYZ'⟩ := Space.line_from_points y' z' hyz'
  exact (proposition_1_4 x y z x' y' z' L YZ XZ L' YZ' XZ' ⟨by euclid_finish,
    by euclid_finish, h₁, h₂, h₃⟩).2.2.2

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- Parallelograms with two sides and the angle between equal are equal: their triangles
are [Props. 1.34, 1.4]. -/
theorem base_congr : ∀ (a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a' b' c' d' e' f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧
    Space.dist a b = Space.dist a' b' ∧ Space.dist a d = Space.dist a' d' ∧
    Space.angle d a b = Space.angle d' a' b' →
    size (pgram a b c d) = size (pgram a' b' c' d') := by
  rintro a b c d e f g h a' b' c' d' e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂'
    ⟨P, Q, hab, had, hang⟩
  obtain ⟨u₁, u₂⟩ := P.face
  obtain ⟨-, k₂, k₁⟩ := P.base_angles
  obtain ⟨v₁, v₂⟩ := Q.face
  obtain ⟨-, k₂', k₁'⟩ := Q.base_angles
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, -, -, -, -, aσ, bσ, -, -, dσ, cσ, -,
    -, aτ, dτ, -, -,
    bτ, cτ, -, -⟩ := P
  obtain ⟨hπ', hσ', hτ', a₁', b₁', c₁', d₁', -, -, -, -, aσ', bσ', -, -, dσ', cσ', -, -,
    aτ', dτ', -, -, bτ', cτ', -, -⟩ := Q
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hσ' a' aσ'
  have := hσ' b' bσ'
  have := hτ' a' aτ'
  have := hτ' d' dτ'
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AB', aAB', bAB'⟩ := Space.line_from_points a' b' (by euclid_finish)
  obtain ⟨DC', dDC', cDC'⟩ := Space.line_from_points d' c' (by euclid_finish)
  have t₁ := sas_area b a c b' a' c' AB AB' ⟨bAB, aAB, by euclid_finish, by euclid_finish,
    bAB', aAB', by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by linarith⟩
  have t₂ := sas_area d c a d' c' a' DC DC' ⟨dDC, cDC, by euclid_finish, by euclid_finish,
    dDC', cDC', by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish⟩
  simp only [size_pgram]
  euclid_finish

/-- A parallelepiped turned onto its face `abfe` is the same solid. -/
theorem size_solid_turn₁ (a b c d e f g h : Space.Point) :
    size (solid a b f e d c g h) = size (solid a b c d e f g h) := by
  simp only [size_solid, size_prism]
  ring

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- One point of a parallel plane stands at right angles above a point [Prop. 11.13]. -/
theorem top_unique : ∀ (x x' x'' : Space.Point) (π₁ π₂ : Space.Plane),
    ParallelPlanes π₁ π₂ ∧ x'.onPlane π₂ ∧ x''.onPlane π₂ ∧ RightToPlane x' x π₁ ∧
    RightToPlane x'' x π₁ → x' = x'' := by
  rintro x x' x'' π₁ π₂ ⟨hπ, h', h'', R', R''⟩
  have hx := R'.1
  have := R'.2.1
  have hxx : x' ≠ x := fun h => R'.2.1 (h ▸ hx)
  obtain ⟨X, xX, x'X⟩ := Space.line_from_points x x' hxx.symm
  have hx'' := proposition_13 x x' x'' X π₁ ⟨R', R'', same_side_of_parallel x' x'' π₁ π₂
    ⟨hπ, h', h''⟩, xX, x'X⟩
  by_contra hne
  have hX : X.inPlane π₂ := Space.line_in_plane x' x'' X π₂ ⟨hne, x'X, hx'', h', h''⟩
  exact hπ x hx (Space.on_plane_of_in_plane x X π₂ ⟨xX, hX⟩)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A plane `μ` through a straight line `L` of `π₁` and the perpendicular `xx'` at one of
its points contains the perpendicular `yy'` at any other [Props. 11.6, 11.7]. -/
theorem top_in_plane : ∀ (x y x' y' : Space.Point) (L : Space.Line)
    (π₁ π₂ μ : Space.Plane),
    ParallelPlanes π₁ π₂ ∧ L.inPlane π₁ ∧ x.onLine L ∧ y.onLine L ∧ x'.onPlane π₂ ∧
    y'.onPlane π₂ ∧ RightToPlane x' x π₁ ∧ RightToPlane y' y π₁ ∧ L.inPlane μ ∧
    x'.onPlane μ → y'.onPlane μ := by
  rintro x y x' y' L π₁ π₂ μ ⟨hπ, hL, hx, hy, h', h'', R, R', hLμ, hx'μ⟩
  by_cases hxy : x = y
  · subst hxy
    rw [← top_unique x x' y' π₁ π₂ ⟨hπ, h', h'', R, R'⟩]
    exact hx'μ
  have := R.2.1
  have := R'.2.1
  obtain ⟨X, xX, x'X⟩ := Space.line_from_points x x' (fun h => R.2.1 (h ▸ R.1))
  obtain ⟨Y, yY, y'Y⟩ := Space.line_from_points y y' (fun h => R'.2.1 (h ▸ R'.1))
  obtain ⟨ν, hX, hY, -⟩ := proposition_6 x' x y' y X Y π₁ ⟨R, R', hxy, x'X, xX, y'Y, yY⟩
  have : ν = μ := Space.plane_unique x y x' L ν μ ⟨hxy, hx, hy,
    fun h => R.2.1 (by euclid_finish), by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hx'μ⟩
  subst this
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The figure of 11.31 in the plane of the base `pqrs`: `qt` on `pq` produced equal to
`ab`, the angle `tqu` equal to `bad` beyond `pq` from `r`, `qu` equal to `ad`, the
parallelogram `qtwu`; `y` where `qr` meets `uw`; the parallel `K` to `qr` through `t`,
meeting `sr` at `x`, `uw` at `z`. -/
theorem fig31 : ∀ (p q r s a b d : Point) (PQ SR PS QR AB AD : Line),
    p.onLine PQ ∧ q.onLine PQ ∧ s.onLine SR ∧ r.onLine SR ∧ p.onLine PS ∧ s.onLine PS ∧
    q.onLine QR ∧ r.onLine QR ∧ p ≠ q ∧ q ≠ r ∧ ¬ r.onLine PQ ∧ ¬ PQ.intersectsLine SR ∧
    ¬ PS.intersectsLine QR ∧ formRectilinearAngle b a d AB AD ∧ ¬ d.onLine AB →
    ∃ (t u w y x z : Point) (UW K QU TW : Line),
      t.onLine PQ ∧ between p q t ∧ |(q─t)| = |(a─b)| ∧ q.onLine QU ∧ u.onLine QU ∧
      |(q─u)| = |(a─d)| ∧ ∠ t:q:u = ∠ b:a:d ∧ ¬ u.onLine PQ ∧ u.onLine UW ∧ w.onLine UW ∧
      t.onLine TW ∧ w.onLine TW ∧ ¬ PQ.intersectsLine UW ∧ ¬ QU.intersectsLine TW ∧
      y.onLine QR ∧ y.onLine UW ∧ between y q r ∧ t.onLine K ∧ x.onLine K ∧ z.onLine K ∧
      x.onLine SR ∧ z.onLine UW ∧ ¬ K.intersectsLine QR ∧ ¬ K.intersectsLine PS ∧
      ¬ UW.intersectsLine SR ∧ between s r x ∧ between z t x ∧
      ▱ q:t:u:w = ▱ y:z:q:t ∧ ¬ t.onLine QU ∧ ¬ t.onLine QR ∧ ¬ t.onLine PS ∧
      ¬ u.onLine SR := by
  euclid_intros
  have hflat : ∠ d:a:b < ∟ + ∟ := by
    have := angle_range (∡ d:a:b)
    by_contra h
    have : ∠ d:a:b = ∟ + ∟ := by linarith [this.2]
    have := flat_angle_if d a b ⟨by euclid_finish, by euclid_finish, this⟩
    euclid_finish
  -- `qt` [Prop. 1.3]
  euclid_apply Elements.Book6.lay_beyond p q a b PQ as t
  -- the angle `tqu` [Prop. 1.23] on the other side of `pq` from `r`
  euclid_apply exists_point_opposite PQ r as o
  obtain ⟨v, hv, hvo | hvo, hang⟩ :=
    Elements.Book1.proposition_23' q t a d b o PQ AD AB (by euclid_finish)
  · exfalso
    euclid_apply line_from_points v q as VQ
    exact Elements.Book1.not_on_line_of_angle v q t VQ PQ
      ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩ hvo
  -- `qu` on the ray `qv` [Prop. 1.3]
  euclid_apply line_from_points q v as QV
  euclid_apply Elements.Book6.lay_on_ray q v a d QV as u
  have hu : ¬ u.onLine PQ := by euclid_finish
  have hur : ¬ u.sameSide r PQ := by euclid_finish
  have hang' : ∠ t:q:u = ∠ b:a:d := by euclid_finish
  -- the parallelogram `qtwu` [Prop. 1.31]
  euclid_apply Elements.Book1.proposition_31 u q t PQ as UW
  euclid_apply Elements.Book1.proposition_31 t q u QV as TW
  have := Elements.Book6.parallel_meets u TW QV UW (by euclid_finish)
  euclid_apply intersection_lines TW UW this as w
  -- `y` on `qr` and `uw`
  have := Elements.Book6.parallel_meets q UW PQ QR (by euclid_finish)
  euclid_apply intersection_lines UW QR this as y
  have hy : between y q r := by euclid_finish
  -- the parallel `K` through `t` to `qr`, meeting `sr` at `x`, `uw` at `z`
  euclid_apply Elements.Book1.proposition_31 t q r QR as K
  have := Elements.Book6.parallel_meets r K QR SR (by euclid_finish)
  euclid_apply intersection_lines K SR this as x
  have := Elements.Book6.parallel_meets t UW PQ K (by euclid_finish)
  euclid_apply intersection_lines UW K this as z
  have hKPS : ¬ K.intersectsLine PS :=
    Elements.Book1.proposition_30 K PS QR (by euclid_finish)
  have hUWSR : ¬ UW.intersectsLine SR :=
    Elements.Book1.proposition_30 UW SR PQ (by euclid_finish)
  obtain ⟨hsrx, -⟩ := strip p q t s r x PQ SR PS QR K (by euclid_finish)
  have hztx : between z t x := by euclid_finish
  -- the parallelograms on `qt` between the same parallels are equal [Prop. 1.35]
  have h35 := Elements.Book1.proposition_35' u q t w y z UW PQ QV TW QR K
    ⟨by euclid_finish, by euclid_finish⟩
  exact ⟨t, u, w, y, x, z, UW, K, QV, TW, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, hang', hu,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, by
      euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hy, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, by
      euclid_finish,
    hKPS, hUWSR, hsrx, hztx, h35, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish⟩


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 64000000 in
/-- 11.31 for parallelepipeds standing at right angles to their bases: `abcd`-`efgh` and
`pqrs`-`p'q'r's'`, with equal bases and the same height, are equal. Euclid: on `pq`
produced, `qtwu` equal and similar to `abcd`, and the solid on it equal to `abcd`-`efgh`
(Def. 11.10); the solid on `qtzy` is equal to it [Prop. 11.29], `qtzy` being equal to
`qtwu` [Prop. 1.35], so to `pqrs`. The solids on `pqrs`, `qtzy` have the same ratio to the
solid on `qtxr` as their bases [Prop. 11.25], the same ratio [Prop. 5.7], so are equal
[Prop. 5.9]. -/
theorem proposition_31_right : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    RightToPlane f b π₁ ∧ RightToPlane g c π₁ ∧ RightToPlane h d π₁ ∧
    RightToPlane p' p ρ₁ ∧ RightToPlane q' q ρ₁ ∧ RightToPlane r' r ρ₁ ∧
    RightToPlane s' s ρ₁ ∧ size (pgram a b c d) = size (pgram p q r s) ∧
    Space.dist a e = Space.dist p p' →
    size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, Rf, Rg, Rh, Rp, Rq, Rr, Rs, harea, hht⟩
  have P₀ := P
  have Q₀ := Q
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, -, -, -, -, aσ, bσ, -, -, dσ, cσ, -,
    -, aτ, dτ, -, -,
    bτ, cτ, -, -⟩ := P₀
  obtain ⟨hρ, hμ, hν, p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂, pμ, qμ, q'μ, p'μ, sμ, rμ, r'μ, s'μ,
    pν, sν, s'ν, p'ν, qν, rν, r'ν, q'ν⟩ := Q₀
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hμ p pμ
  have := hμ q qμ
  have := hν p pν
  have := hν s sν
  have hqν : ¬ q.onPlane ν₁ := fun h => hν q h qν
  -- the base `pqrs`, and the corner `bad`, in System E's plane
  obtain ⟨PQ, pPQ, qPQ⟩ := Space.line_from_points p q (by euclid_finish)
  obtain ⟨SR, sSR, rSR⟩ := Space.line_from_points s r (by euclid_finish)
  obtain ⟨PS, pPS, sPS⟩ := Space.line_from_points p s (by euclid_finish)
  obtain ⟨QR, qQR, rQR⟩ := Space.line_from_points q r (by euclid_finish)
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨p₀, op⟩ := Space.pull_point p ρ₁ p₁
  obtain ⟨q₀, oq⟩ := Space.pull_point q ρ₁ q₁
  obtain ⟨r₀, or⟩ := Space.pull_point r ρ₁ r₁
  obtain ⟨s₀, os⟩ := Space.pull_point s ρ₁ s₁
  obtain ⟨PQ₀, oPQ⟩ := Space.pull_line PQ ρ₁ (by euclid_finish)
  obtain ⟨SR₀, oSR⟩ := Space.pull_line SR ρ₁ (by euclid_finish)
  obtain ⟨PS₀, oPS⟩ := Space.pull_line PS ρ₁ (by euclid_finish)
  obtain ⟨QR₀, oQR⟩ := Space.pull_line QR ρ₁ (by euclid_finish)
  obtain ⟨a₀, oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨b₀, ob⟩ := Space.pull_point b π₁ b₁
  obtain ⟨d₀, od⟩ := Space.pull_point d π₁ d₁
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB π₁ (by euclid_finish)
  obtain ⟨AD₀, oAD⟩ := Space.pull_line AD π₁ (by euclid_finish)
  have := pull_parallel PQ SR PQ₀ SR₀ ρ₁ ⟨oPQ, oSR,
    fun x h₁ h₂ => hμ x (by euclid_finish) (by euclid_finish)⟩
  have := pull_parallel PS QR PS₀ QR₀ ρ₁ ⟨oPS, oQR,
    fun x h₁ h₂ => hν x (by euclid_finish) (by euclid_finish)⟩
  have ol := fun (π : Space.Plane) (x : Space.Point) (x₀ : Point) (L : Space.Line)
    (L₀ : Line) (hx : π.over x₀ x) (hL : π.overLine L₀ L) (h : x.onLine L) =>
    Space.over_on_line' π x₀ L₀ x L ⟨hx, hL, h⟩
  have nl := fun (π : Space.Plane) (x : Space.Point) (x₀ : Point) (L : Space.Line)
    (L₀ : Line) (hx : π.over x₀ x) (hL : π.overLine L₀ L) (h : ¬ x.onLine L) =>
    fun h₀ : x₀.onLine L₀ => h (Space.over_on_line π x₀ L₀ x L ⟨hx, hL, h₀⟩)
  have ne := fun (π : Space.Plane) (x y : Space.Point) (x₀ y₀ : Point) (hx : π.over x₀ x)
    (hy : π.over y₀ y) (h : x ≠ y) =>
    fun h₀ : x₀ = y₀ => h (Space.over_unique π x₀ x y ⟨hx, h₀ ▸ hy⟩)
  have hdAB : ¬ d.onLine AB := fun h => hσ d (by euclid_finish) dσ
  have hrPQ : ¬ r.onLine PQ := fun h => hμ r (by euclid_finish) rμ
  obtain ⟨t₀, u₀, w₀, y₀, x₀, z₀, UW₀, K₀, QU₀, TW₀, ht₁, ht₂, ht₃, hu₁, hu₂,
    hu₃, hu₄, hu₅,
    hu₆, hw₁, hw₂, hw₃, hp₁, hp₂, hy₁, hy₂, hy₃, hk₁, hk₂, hk₃, hx₁, hz₁, hk₄, hk₅, hp₃,
    hb₁, hb₂, h35, hn₁, hn₂, hn₃, hn₄⟩ := fig31 p₀ q₀ r₀ s₀ a₀ b₀ d₀ PQ₀ SR₀
      PS₀ QR₀ AB₀ AD₀
    ⟨ol _ _ _ _ _ op oPQ pPQ, ol _ _ _ _ _ oq oPQ qPQ, ol _ _ _ _ _ os oSR sSR,
      ol _ _ _ _ _ or oSR rSR, ol _ _ _ _ _ op oPS pPS, ol _ _ _ _ _ os oPS sPS,
      ol _ _ _ _ _ oq oQR qQR, ol _ _ _ _ _ or oQR rQR, ne _ _ _ _ _ op oq
        (by euclid_finish),
      ne _ _ _ _ _ oq or (by euclid_finish), nl _ _ _ _ _ or oPQ hrPQ, ‹_›, ‹_›,
      ⟨⟨ol _ _ _ _ _ ob oAB bAB, ol _ _ _ _ _ oa oAB aAB, ne _ _ _ _ _ ob oa
        (by euclid_finish)⟩,
        ⟨ol _ _ _ _ _ oa oAD aAD, ol _ _ _ _ _ od oAD dAD,
          ne _ _ _ _ _ oa od (by euclid_finish)⟩⟩, nl _ _ _ _ _ od oAB hdAB⟩
  -- the figure in the plane of `pqrs`
  obtain ⟨T, oT⟩ := Space.push_point t₀ ρ₁
  obtain ⟨U, oU⟩ := Space.push_point u₀ ρ₁
  obtain ⟨W, oW⟩ := Space.push_point w₀ ρ₁
  obtain ⟨Y, oY⟩ := Space.push_point y₀ ρ₁
  obtain ⟨X, oX⟩ := Space.push_point x₀ ρ₁
  obtain ⟨Z, oZ⟩ := Space.push_point z₀ ρ₁
  obtain ⟨UW, oUW⟩ := Space.push_line UW₀ ρ₁
  obtain ⟨K, oK⟩ := Space.push_line K₀ ρ₁
  obtain ⟨QU, oQU⟩ := Space.push_line QU₀ ρ₁
  obtain ⟨TW, oTW⟩ := Space.push_line TW₀ ρ₁
  have il := fun (x : Space.Point) (x₀ : Point) (L : Space.Line) (L₀ : Line)
    (hx : ρ₁.over x₀ x) (hL : ρ₁.overLine L₀ L) (h : x₀.onLine L₀) =>
    Space.over_on_line ρ₁ x₀ L₀ x L ⟨hx, hL, h⟩
  have ib := fun (x y z : Space.Point) (x₀ y₀ z₀ : Point) (hx : ρ₁.over x₀ x)
    (hy : ρ₁.over y₀ y) (hz : ρ₁.over z₀ z) (h : between x₀ y₀ z₀) =>
    Space.over_between ρ₁ x₀ y₀ z₀ x y z ⟨hx, hy, hz, h⟩
  have np := fun (L M : Space.Line) (L₀ M₀ : Line) (x : Point) (hL : ρ₁.overLine L₀ L)
    (hM : ρ₁.overLine M₀ M) (hx : x.onLine L₀) (hx' : ¬ x.onLine M₀)
    (h : ¬ L₀.intersectsLine M₀) =>
    push_parallel L M L₀ M₀ ρ₁ ⟨hL, hM, fun e => hx' (by
      have := Space.over_line_inj ρ₁ L₀ M₀ L ⟨hL, e ▸ hM⟩
      exact this ▸ hx), h⟩
  have TPQ := il _ _ _ _ oT oPQ ht₁
  have qQU := il _ _ _ _ oq oQU hu₁
  have UQU := il _ _ _ _ oU oQU hu₂
  have UUW := il _ _ _ _ oU oUW hu₆
  have WUW := il _ _ _ _ oW oUW hw₁
  have TTW := il _ _ _ _ oT oTW hw₂
  have WTW := il _ _ _ _ oW oTW hw₃
  have YQR := il _ _ _ _ oY oQR hy₁
  have YUW := il _ _ _ _ oY oUW hy₂
  have TK := il _ _ _ _ oT oK hk₁
  have XK := il _ _ _ _ oX oK hk₂
  have ZK := il _ _ _ _ oZ oK hk₃
  have XSR := il _ _ _ _ oX oSR hx₁
  have ZUW := il _ _ _ _ oZ oUW hz₁
  have bpqT := ib _ _ _ _ _ _ op oq oT ht₂
  have bYqr := ib _ _ _ _ _ _ oY oq or hy₃
  have bsrX := ib _ _ _ _ _ _ os or oX hb₁
  have bZTX := ib _ _ _ _ _ _ oZ oT oX hb₂
  have nPQUW := fun x h₁ h₂ => np _ _ _ _ u₀ oUW oPQ hu₆ hu₅ (fun h => hp₁
    (intersection_symm _ _ h)) x h₂ h₁
  have nQUTW := fun x h₁ h₂ => np _ _ _ _ t₀ oTW oQU hw₂ hn₁ (fun h => hp₂
    (intersection_symm _ _ h)) x h₂ h₁
  have nKQR := np _ _ _ _ t₀ oK oQR hk₁ hn₂ hk₄
  have nKPS := np _ _ _ _ t₀ oK oPS hk₁ hn₃ hk₅
  have nUWSR := np _ _ _ _ u₀ oUW oSR hu₆ hn₄ hp₃
  have dqT : Space.dist q T = Space.dist a b := by
    rw [Space.over_dist ρ₁ q₀ t₀ q T ⟨oq, oT⟩, Space.over_dist π₁ a₀ b₀ a b ⟨oa, ob⟩]
    exact ht₃
  have dqU : Space.dist q U = Space.dist a d := by
    rw [Space.over_dist ρ₁ q₀ u₀ q U ⟨oq, oU⟩, Space.over_dist π₁ a₀ d₀ a d ⟨oa, od⟩]
    exact hu₃
  have aTqU : Space.angle T q U = Space.angle b a d := by
    rw [Space.over_angle ρ₁ t₀ q₀ u₀ T q U ⟨oT, oq, oU⟩,
      Space.over_angle π₁ b₀ a₀ d₀ b a d ⟨ob, oa, od⟩]
    exact hu₄
  have on₁ := fun (x : Space.Point) (x₀ : Point) (h : ρ₁.over x₀ x) =>
    Space.over_on_plane ρ₁ x₀ x h
  have inρ := fun (L : Space.Line) (L₀ : Line) (h : ρ₁.overLine L₀ L) =>
    Space.over_line_in_plane ρ₁ L₀ L h
  -- the straight lines standing up at right angles at `t`, `u`, `w`, `y`, `x`, `z`
  obtain ⟨T', T₂, RT⟩ := top_exists T p' ρ₁ ρ₂ ⟨on₁ _ _ oT, p₂, hρ⟩
  obtain ⟨U', U₂, RU⟩ := top_exists U p' ρ₁ ρ₂ ⟨on₁ _ _ oU, p₂, hρ⟩
  obtain ⟨W', W₂, RW⟩ := top_exists W p' ρ₁ ρ₂ ⟨on₁ _ _ oW, p₂, hρ⟩
  obtain ⟨Y', Y₂, RY⟩ := top_exists Y p' ρ₁ ρ₂ ⟨on₁ _ _ oY, p₂, hρ⟩
  obtain ⟨X', X₂, RX⟩ := top_exists X p' ρ₁ ρ₂ ⟨on₁ _ _ oX, p₂, hρ⟩
  obtain ⟨Z', Z₂, RZ⟩ := top_exists Z p' ρ₁ ρ₂ ⟨on₁ _ _ oZ, p₂, hρ⟩
  -- the planes through `uw`, `qu`, `tw`, `K` and the straight lines standing up
  obtain ⟨μ, UWμ, U'μ⟩ := Space.plane_from_line UW U'
  obtain ⟨ν, QUν, q'ν₀⟩ := Space.plane_from_line QU q'
  obtain ⟨ν', TWν, T'ν⟩ := Space.plane_from_line TW T'
  obtain ⟨κ, Kκ, T'κ⟩ := Space.plane_from_line K T'
  have hPQμ₁ : PQ.inPlane μ₁ := by euclid_finish
  have hQRν₂ : QR.inPlane ν₂ := by euclid_finish
  have hSRμ₂ : SR.inPlane μ₂ := by euclid_finish
  have hPSν₁ : PS.inPlane ν₁ := by euclid_finish
  have T'μ₁ := top_in_plane q T q' T' PQ ρ₁ ρ₂ μ₁
    ⟨hρ, inρ _ _ oPQ, qPQ, TPQ, q₂, T₂, Rq, RT,
    hPQμ₁, q'μ⟩
  have Y'ν₂ := top_in_plane q Y q' Y' QR ρ₁ ρ₂ ν₂
    ⟨hρ, inρ _ _ oQR, qQR, YQR, q₂, Y₂, Rq, RY,
    hQRν₂, q'ν⟩
  have Y'μ := top_in_plane U Y U' Y' UW ρ₁ ρ₂ μ
    ⟨hρ, inρ _ _ oUW, UUW, YUW, U₂, Y₂, RU, RY,
    UWμ, U'μ⟩
  have Z'κ := top_in_plane T Z T' Z' K ρ₁ ρ₂ κ ⟨hρ, inρ _ _ oK, TK, ZK, T₂, Z₂, RT, RZ,
    Kκ, T'κ⟩
  have onp := fun (x : Space.Point) (L : Space.Line) (π : Space.Plane) (hx : x.onLine L)
    (hL : L.inPlane π) => Space.on_plane_of_in_plane x L π ⟨hx, hL⟩
  have nPQSR : ∀ x : Space.Point, x.onLine PQ → ¬ x.onLine SR := fun x h₁ h₂ =>
    hμ x (onp _ _ _ h₁ hPQμ₁) (onp _ _ _ h₂ hSRμ₂)
  have nQRK : ∀ x : Space.Point, x.onLine QR → ¬ x.onLine K := fun x h₁ h₂ => nKQR x h₂ h₁
  have nPSK : ∀ x : Space.Point, x.onLine PS → ¬ x.onLine K := fun x h₁ h₂ => nKPS x h₂ h₁
  have hqT : q ≠ T := (Space.between_symm _ _ _ bpqT).2.2.2.1
  have hpT : p ≠ T := (Space.between_symm _ _ _ bpqT).2.2.1
  have hYq : Y ≠ q := (Space.between_symm _ _ _ bYqr).2.1
  have hYr : Y ≠ r := (Space.between_symm _ _ _ bYqr).2.2.1
  have hUPQ : ¬ U.onLine PQ := fun h => hu₅ (ol _ _ _ _ _ oU oPQ h)
  have hqU : q ≠ U := fun h => hUPQ (h ▸ qPQ)
  have hps : p ≠ s := fun h => hμ p pμ (h ▸ sμ)
  have hYZ : Y ≠ Z := fun h => nQRK Y YQR (h ▸ ZK)
  -- the solids
  have XU := right_solid q T W U q' T' W' U' PQ UW QU TW ρ₁ ρ₂ μ₁ μ ν ν' ⟨hρ, qPQ, TPQ,
    UUW, WUW, qQU, UQU, TTW, WTW, inρ _ _ oPQ, inρ _ _ oUW, inρ _ _ oQU, inρ _ _ oTW, hqT,
    hqU, nPQUW, nQUTW, q₂, T₂, W₂, U₂, Rq, RT, RW, RU, qμ, onp _ _ _ TPQ hPQμ₁, q'μ,
    onp _ _ _ UUW UWμ, onp _ _ _ WUW UWμ, U'μ, onp _ _ _ qQU QUν, onp _ _ _ UQU QUν, q'ν₀,
    onp _ _ _ TTW TWν, onp _ _ _ WTW TWν, T'ν⟩
  have XY := right_solid q T Z Y q' T' Z' Y' PQ UW QR K ρ₁ ρ₂ μ₁ μ ν₂ κ ⟨hρ, qPQ, TPQ,
    YUW, ZUW, qQR, YQR, TK, ZK, inρ _ _ oPQ, inρ _ _ oUW, inρ _ _ oQR, inρ _ _ oK, hqT,
    hYq.symm, nPQUW, nQRK, q₂, T₂, Z₂, Y₂, Rq, RT, RZ, RY, qμ, onp _ _ _ TPQ hPQμ₁, q'μ,
    onp _ _ _ YUW UWμ, onp _ _ _ ZUW UWμ, Y'μ, qν, onp _ _ _ YQR hQRν₂, q'ν,
    onp _ _ _ TK Kκ, onp _ _ _ ZK Kκ, T'κ⟩
  have RI := right_solid q T X r q' T' X' r' PQ SR QR K ρ₁ ρ₂ μ₁ μ₂ ν₂ κ ⟨hρ, qPQ, TPQ,
    rSR, XSR, qQR, rQR, TK, XK, inρ _ _ oPQ, inρ _ _ oSR, inρ _ _ oQR, inρ _ _ oK, hqT,
    by euclid_finish, nPQSR, nQRK, q₂, T₂, X₂, r₂, Rq, RT, RX, Rr, qμ,
    onp _ _ _ TPQ hPQμ₁, q'μ, rμ, onp _ _ _ XSR hSRμ₂, r'μ, qν, rν, q'ν, onp _ _ _ TK Kκ,
    onp _ _ _ XK Kκ, T'κ⟩
  have CI := right_solid p T X s p' T' X' s' PQ SR PS K ρ₁ ρ₂ μ₁ μ₂ ν₁ κ ⟨hρ, pPQ, TPQ,
    sSR, XSR, pPS, sPS, TK, XK, inρ _ _ oPQ, inρ _ _ oSR, inρ _ _ oPS, inρ _ _ oK, hpT,
    hps, nPQSR, nPSK, p₂, T₂, X₂, s₂, Rp, RT, RX, Rs, pμ, onp _ _ _ TPQ hPQμ₁, p'μ, sμ,
    onp _ _ _ XSR hSRμ₂, s'μ, pν, sν, p'ν, onp _ _ _ TK Kκ, onp _ _ _ XK Kκ, T'κ⟩
  have YI := right_solid Y r X Z Y' r' X' Z' QR K UW SR ρ₁ ρ₂ ν₂ κ μ μ₂ ⟨hρ, YQR, rQR,
    ZK, XK, YUW, ZUW, rSR, XSR, inρ _ _ oQR, inρ _ _ oK, inρ _ _ oUW, inρ _ _ oSR, hYr,
    hYZ, nQRK, fun x h₁ h₂ => nUWSR x h₁ h₂, Y₂, r₂, X₂, Z₂, RY, Rr, RX, RZ,
    onp _ _ _ YQR hQRν₂, rν, Y'ν₂, onp _ _ _ ZK Kκ, onp _ _ _ XK Kκ, Z'κ,
    onp _ _ _ YUW UWμ, onp _ _ _ ZUW UWμ, Y'μ, rμ, onp _ _ _ XSR hSRμ₂, r'μ⟩
  -- the solid on `pqrs` and that on `qtxr`, cut from one solid, are as their bases
  -- [Prop. 11.25]
  have bt := fun (x y z x' y' z' : Space.Point) (L : Space.Line) (hx : x.onLine L)
    (hy : y.onLine L) (hz : z.onLine L) (hL : L.inPlane ρ₁) (hb : Space.between x y z)
    (h₁ : x'.onPlane ρ₂) (h₂ : y'.onPlane ρ₂) (h₃ : z'.onPlane ρ₂)
      (R₁ : RightToPlane x' x ρ₁)
    (R₂ : RightToPlane y' y ρ₁) (R₃ : RightToPlane z' z ρ₁) =>
    between_tops x y z x' y' z' L ρ₁ ρ₂ ⟨hρ, hx, hy, hz, hL, hb, h₁, h₂, h₃, R₁, R₂, R₃⟩
  have h₁ := proposition_25 p T X s p' T' X' s' q r r' q' ρ₁ ρ₂ μ₁ μ₂ ν₁ κ ν₂ ⟨CI,
    fun x h₁ h₂ => hν x h₂ h₁, RI.2.2.1, qν, rν, r'ν, q'ν, bpqT, bsrX,
    bt s r X s' r' X' SR sSR rSR XSR (inρ _ _ oSR) bsrX s₂ r₂ X₂ Rs Rr RX,
    bt p q T p' q' T' PQ pPQ qPQ TPQ (inρ _ _ oPQ) bpqT p₂ q₂ T₂ Rp Rq RT⟩
  -- and so the solid on `yqtz` and that on `qtxr`
  have h₂ := proposition_25 Y r X Z Y' r' X' Z' q T T' q' ρ₁ ρ₂ ν₂ κ μ μ₂ μ₁
    ⟨YI, XY.2.1, hμ,
    qμ, onp _ _ _ TPQ hPQμ₁, T'μ₁, q'μ, bYqr,
      (Space.between_symm _ _ _ bZTX).1 |> fun h =>
      (Space.between_symm _ _ _ h).1,
    bt Z T X Z' T' X' K ZK TK XK (inρ _ _ oK) bZTX Z₂ T₂ X₂ RZ RT RX,
    bt Y q r Y' q' r' QR YQR qQR rQR (inρ _ _ oQR) bYqr Y₂ q₂ r₂ RY Rq Rr⟩
  -- the solid on `qtzy` is equal to that on `qtwu` [Prop. 11.29], which is `abcd`-`efgh`
  -- (Def. 11.10)
  have h₃ := proposition_29 q T T' q' U W W' U' Y Z Z' Y' μ₁ μ ρ₁ ρ₂ ν ν' ν₂ κ
    ⟨XU.turn₁, XY.turn₁⟩
  have h₃' := size_solid_turn₁ q T W U q' T' W' U'
  have h₃'' := size_solid_turn₁ q T Z Y q' T' Z' Y'
  obtain ⟨-, hqq⟩ := Q.turn₁.face
  have h₄ := right_congr q T W U q' T' W' U' a b c d e f g h ρ₁ ρ₂ μ₁ μ ν ν' π₁
    π₂ σ₁ σ₂ τ₁ τ₂
    ⟨XU, P, RT, RW, RU, Rf, Rg, Rh, dqT, dqU, by
      have := Space.angle_symm U q T ⟨hqU.symm, hqT.symm⟩
      have := Space.angle_symm d a b ⟨by euclid_finish, by euclid_finish⟩
      linarith, by linarith⟩
  have h₅ := base_congr q T W U q' T' W' U' a b c d e f g h ρ₁ ρ₂ μ₁ μ ν ν' π₁
    π₂ σ₁ σ₂ τ₁ τ₂
    ⟨XU, P, dqT, dqU, by
      have := Space.angle_symm U q T ⟨hqU.symm, hqT.symm⟩
      have := Space.angle_symm d a b ⟨by euclid_finish, by euclid_finish⟩
      linarith⟩
  -- the parallelograms on `qt` between the same parallels [Prop. 1.35]
  have h₆ : size (pgram Y q T Z) = size (pgram q T W U) := by
    simp only [size_pgram]
    rw [Space.over_area ρ₁ y₀ q₀ t₀ Y q T ⟨oY, oq, oT⟩,
      Space.over_area ρ₁ y₀ t₀ z₀ Y T Z ⟨oY, oT, oZ⟩,
      Space.over_area ρ₁ q₀ t₀ w₀ q T W ⟨oq, oT, oW⟩,
      Space.over_area ρ₁ q₀ w₀ u₀ q W U ⟨oq, oW, oU⟩]
    euclid_finish
  have h₇ : size (pgram q r X T) = size (pgram q T X r) := by
    simp only [size_pgram]
    euclid_finish
  -- the same ratio to the same solid [Props. 5.7, 5.11]: equal [Prop. 5.9]
  have h₈ := XY.turn₂.size_mirror
  have h₉ := size_solid_turn₂ q T Z Y q' T' Z' Y'
  have h₁₀ := size_solid_turn₂ q T X r q' T' X' r'
  have h₂' := Proportional.of_size (p' := pgram p q r s) (q' := pgram q T X r)
    (r' := solid q T Z Y q' T' Z' Y') (s' := solid q T X r q' T' X' r') h₂
    (by rw [h₆, h₅, harea]) h₇ (by rw [← h₉, h₈]) h₁₀
  have h₁₁ := Proportional.eq_left (Proportional.trans h₁.symm h₂') rfl
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- On the base of a parallelepiped, the parallelepiped standing at right angles to it
with the same upper plane is equal to it [Prop. 11.30]. -/
theorem to_right : ∀ (a b c d e f g h : Space.Point) (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    ∃ (e' f' g' h' : Space.Point) (σ₁' σ₂' τ₁' τ₂' : Space.Plane),
      Parallelepiped a b c d e' f' g' h' π₁ π₂ σ₁' σ₂' τ₁' τ₂' ∧ RightToPlane e' a π₁ ∧
      RightToPlane f' b π₁ ∧ RightToPlane g' c π₁ ∧ RightToPlane h' d π₁ ∧
      size (solid a b c d e f g h) = size (solid a b c d e' f' g' h') := by
  intro a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  have P₀ := P
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P₀
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨e', e₂', Re⟩ := top_exists a e π₁ π₂ ⟨a₁, e₂, hπ⟩
  obtain ⟨f', f₂', Rf⟩ := top_exists b e π₁ π₂ ⟨b₁, e₂, hπ⟩
  obtain ⟨g', g₂', Rg⟩ := top_exists c e π₁ π₂ ⟨c₁, e₂, hπ⟩
  obtain ⟨h', h₂', Rh⟩ := top_exists d e π₁ π₂ ⟨d₁, e₂, hπ⟩
  obtain ⟨σ₁', aσ', bσ', eσ'⟩ := Space.plane_from_points a b e'
  obtain ⟨σ₂', dσ', cσ', hσ''⟩ := Space.plane_from_points d c h'
  obtain ⟨τ₁', aτ', dτ', eτ'⟩ := Space.plane_from_points a d e'
  obtain ⟨τ₂', bτ', cτ', fτ'⟩ := Space.plane_from_points b c f'
  have R := right_solid a b c d e' f' g' h' AB DC AD BC π₁ π₂ σ₁' σ₂' τ₁' τ₂'
    ⟨hπ, aAB, bAB,
    dDC, cDC, aAD, dAD, bBC, cBC, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish,
    fun x h₁ h₂ => hσ x (by euclid_finish) (by euclid_finish),
    fun x h₁ h₂ => hτ x (by euclid_finish) (by euclid_finish), e₂', f₂', g₂', h₂', Re, Rf,
    Rg, Rh, aσ', bσ', eσ', dσ', cσ', hσ'', aτ', dτ', eτ', bτ', cτ', fτ'⟩
  exact ⟨e', f', g', h', σ₁', σ₂', τ₁', τ₂', R, Re, Rf, Rg, Rh,
    proposition_30 a b c d e f g h e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ σ₁' σ₂' τ₁' τ₂' ⟨P, R⟩⟩

/-- Parallelepipeds on equal bases `abcd`, `pqrs`, with the same height `t`, are equal.
Those standing at right angles to their bases first [`proposition_31_right`]; then any,
being equal to those at right angles on the same bases with the same height
[Prop. 11.30]. -/
theorem proposition_31 : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane) (t : ℝ),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    size (pgram a b c d) = size (pgram p q r s) ∧ Height π₂ π₁ t ∧ Height ρ₂ ρ₁ t →
    size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ t
    ⟨P, Q, harea, hP, hQ⟩
  obtain ⟨e₀, f₀, g₀, h₀, σ₁', σ₂', τ₁', τ₂', P', Re, Rf, Rg, Rh, h₁⟩ :=
    to_right a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ P
  obtain ⟨p₀, q₀, r₀, s₀, μ₁', μ₂', ν₁', ν₂', Q', Rp, Rq, Rr, Rs, h₂⟩ :=
    to_right p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ Q
  have ha := height_unique e₀ a π₁ π₂ t ⟨P.1, hP, P'.2.2.2.2.2.2.2.1, Re⟩
  have hp := height_unique p₀ p ρ₁ ρ₂ t ⟨Q.1, hQ, Q'.2.2.2.2.2.2.2.1, Rp⟩
  have h₃ := proposition_31_right a b c d e₀ f₀ g₀ h₀ p q r s p₀ q₀ r₀ s₀ π₁
    π₂ σ₁' σ₂' τ₁'
    τ₂' ρ₁ ρ₂ μ₁' μ₂' ν₁' ν₂' ⟨P', Q', Rf, Rg, Rh, Rp, Rq, Rr, Rs, harea, by
      rw [Space.dist_symm a e₀, Space.dist_symm p p₀, ha, hp]⟩
  linarith

end Elements.Book11
