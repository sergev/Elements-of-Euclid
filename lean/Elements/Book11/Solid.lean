import Elements.Book11.Lemmas
import Elements.Book11.Prop16

/-
The parallelepiped as an object: its relabelings, and the parallelograms of its faces.
-/

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- Lines in parallel planes do not meet. -/
theorem apart_of_parallel {π σ : Space.Plane} {L M : Space.Line} (h : ParallelPlanes π σ)
    (hL : L.inPlane π) (hM : M.inPlane σ) : Apart L M := fun p h₁ h₂ =>
  h p (Space.on_plane_of_in_plane p L π ⟨h₁, hL⟩) (Space.on_plane_of_in_plane p M σ ⟨h₂, hM⟩)

/-- Parallel planes, the other way. -/
theorem ParallelPlanes.symm {π σ : Space.Plane} (h : ParallelPlanes π σ) :
    ParallelPlanes σ π := fun p h₁ h₂ => h p h₂ h₁

/-- The parallelepiped turned over onto its face `abfe`. -/
theorem Parallelepiped.turn₁ {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Parallelepiped a b f e d c g h σ₁ σ₂ π₁ π₂ τ₁ τ₂ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨hσ, hπ, hτ, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ', a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂,
    aτ, eτ, hτ', dτ, bτ, fτ, gτ, cτ⟩

/-- The parallelepiped turned onto its face `adhe`. -/
theorem Parallelepiped.turn₂ {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Parallelepiped a d c b e h g f π₁ π₂ τ₁ τ₂ σ₁ σ₂ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨hπ, hτ, hσ, a₁, d₁, c₁, b₁, e₂, h₂, g₂, f₂, aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ,
    aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ'⟩

/-- The parallelepiped turned upside down, on its face `efgh`. -/
theorem Parallelepiped.flip {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Parallelepiped e f g h a b c d π₂ π₁ σ₁ σ₂ τ₁ τ₂ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨fun p h₁ h₂ => hπ p h₂ h₁, hσ, hτ, e₂, f₂, g₂, h₂, a₁, b₁, c₁, d₁,
    eσ, fσ, bσ, aσ,
    hσ', gσ, cσ, dσ, eτ, hτ', dτ, aτ, fτ, gτ, cτ, bτ⟩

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

/-- The edge `ab` of a parallelepiped: `a`, `b` are on the parallel planes `τ₁`, `τ₂`. -/
theorem Parallelepiped.ne_ab {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) : a ≠ b := by
  obtain ⟨-, -, hτ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aτ, -, -, -, bτ, -, -,
    -⟩ := P
  exact fun h' => hτ a aτ (h' ▸ bτ)

/-- The face `abcd` is a parallelogram in `π₁`: its sides are the common sections of `π₁`
with the parallel planes `σ₁`, `σ₂` and `τ₁`, `τ₂` [Prop. 11.16]. -/
theorem Parallelepiped.base_sides {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    ∃ AB DC AD BC : Space.Line, PgramIn a b c d AB DC AD BC π₁ ∧ AB.inPlane σ₁ ∧
      DC.inPlane σ₂ ∧ AD.inPlane τ₁ ∧ BC.inPlane τ₂ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have hab : a ≠ b := fun h' => hτ a aτ (h' ▸ bτ)
  have hdc : d ≠ c := fun h' => hτ d dτ (h' ▸ cτ)
  have had : a ≠ d := fun h' => hσ a aσ (h' ▸ dσ)
  have hbc : b ≠ c := fun h' => hσ b bσ (h' ▸ cσ)
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b hab
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c hdc
  obtain ⟨AD, hA', hD'⟩ := Space.line_from_points a d had
  obtain ⟨BC, hB', hC'⟩ := Space.line_from_points b c hbc
  have i₁ := Space.line_in_plane a b AB π₁ ⟨hab, hA, hB, a₁, b₁⟩
  have i₂ := Space.line_in_plane d c DC π₁ ⟨hdc, hD, hC, d₁, c₁⟩
  have i₃ := Space.line_in_plane a d AD π₁ ⟨had, hA', hD', a₁, d₁⟩
  have i₄ := Space.line_in_plane b c BC π₁ ⟨hbc, hB', hC', b₁, c₁⟩
  have j₁ := Space.line_in_plane a b AB σ₁ ⟨hab, hA, hB, aσ, bσ⟩
  have j₂ := Space.line_in_plane d c DC σ₂ ⟨hdc, hD, hC, dσ, cσ⟩
  have j₃ := Space.line_in_plane a d AD τ₁ ⟨had, hA', hD', aτ, dτ⟩
  have j₄ := Space.line_in_plane b c BC τ₂ ⟨hbc, hB', hC', bτ, cτ⟩
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, j₁, i₁, j₂, i₂⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, j₃, i₃, j₄, i₄⟩
  exact ⟨AB, DC, AD, BC, ⟨hA, hB, hD, hC, hA', hD', hB', hC', hab, had, i₁, i₂, i₃, i₄,
    p₁, p₂⟩, j₁, j₂, j₃, j₄⟩

theorem Parallelepiped.base_lines {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    ∃ AB DC AD BC : Space.Line, PgramIn a b c d AB DC AD BC π₁ :=
  let ⟨AB, DC, AD, BC, G, _⟩ := P.base_sides
  ⟨AB, DC, AD, BC, G⟩

/-- The edges of a parallelepiped: the common sections of its planes [Prop. 11.16]; and
its base, a parallelogram. -/
theorem Parallelepiped.edges {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    ∃ AB DC EF HG AD BC EH FG AE BF CG DH : Space.Line,
      Edges a b c d e f g h AB DC EF HG AD BC EH FG AE BF CG DH π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
      PgramIn a b c d AB DC AD BC π₁ := by
  obtain ⟨AB, DC, AD, BC, G, ABσ₁, DCσ₂, ADτ₁, BCτ₂⟩ := P.base_sides
  have G₀ := G
  obtain ⟨aAB, bAB, dDC, cDC, aAD, dAD, bBC, cBC, -, -, ABπ₁, DCπ₁, ADπ₁, BCπ₁, -, -⟩ := G₀
  obtain ⟨EF, HG, EH, FG, ⟨eEF, fEF, hHG, gHG, eEH, hEH, fFG, gFG, -, -, EFπ₂, HGπ₂, EHπ₂, FGπ₂,
    -, -⟩, EFσ₁, HGσ₂, EHτ₁, FGτ₂⟩ := P.flip.base_sides
  obtain ⟨-, -, AE, BF, ⟨-, -, -, -, aAE, eAE, bBF, fBF, -, -, -, -, AEσ₁, BFσ₁, -, -⟩, -, -,
    AEτ₁, BFτ₂⟩ := P.turn₁.base_sides
  obtain ⟨-, -, DH, CG, ⟨-, -, -, -, dDH, hDH, cCG, gCG, -, -, -, -, DHσ₂, CGσ₂, -, -⟩, -, -,
    DHτ₁, CGτ₂⟩ := P.turn₁.flip.base_sides
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨AB, DC, EF, HG, AD, BC, EH, FG, AE, BF, CG, DH, ⟨    aAB, bAB, dDC, cDC, eEF, fEF, hHG, gHG, aAD, dAD, bBC, cBC, eEH, hEH, fFG, gFG, aAE,
    eAE, bBF, fBF, cCG, gCG, dDH, hDH, ABπ₁, ABσ₁, DCπ₁, DCσ₂, EFπ₂, EFσ₁, HGπ₂, HGσ₂, ADπ₁,
    ADτ₁, BCπ₁, BCτ₂, EHπ₂, EHτ₁, FGπ₂, FGτ₂, AEσ₁, AEτ₁, BFσ₁, BFτ₂, CGσ₂, CGτ₂, DHσ₂,
    DHτ₁, hπ a a₁, hσ a aσ, hτ a aτ, hπ b b₁, hσ b bσ, fun h' => hτ b h' bτ, hπ c c₁,
    fun h' => hσ c h' cσ, fun h' => hτ c h' cτ, hπ d d₁, fun h' => hσ d h' dσ, hτ d dτ,
    fun h' => hπ e h' e₂, hσ e eσ, hτ e eτ, fun h' => hπ f h' f₂, hσ f fσ,
    fun h' => hτ f h' fτ, fun h' => hπ g h' g₂, fun h' => hσ g h' gσ, fun h' => hτ g h' gτ,
    fun h' => hπ h h' h₂, fun h' => hσ h h' hσ', hτ h hτ'⟩, G⟩

/-- The solid angle at `a`: `e` is off the plane of `a`, `b`, `d`. -/
theorem Parallelepiped.solidAngle {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) : SolidAngle a b d e := by
  obtain ⟨AB, DC, AD, BC, aAB, bAB, dDC, -, -, -, -, -, hab, -, -, -, -, -, nAB, -⟩ :=
    P.base_lines
  have ⟨hπ, _, _, a₁, b₁, _, d₁, e₂, _⟩ := P
  intro ψ ha hb hd he
  have := Space.plane_unique a b d AB ψ π₁ ⟨hab, aAB, bAB, fun h => nAB d h dDC, ha, hb, hd,
    a₁, b₁, d₁⟩
  exact hπ e (this ▸ he) e₂

/-- The face `abcd` has its opposite sides equal [Props. 11.16, 1.34]. -/
theorem Parallelepiped.face {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.dist a b = Space.dist d c ∧ Space.dist a d = Space.dist b c :=
  let ⟨_, _, _, _, G⟩ := P.base_lines
  let ⟨h₁, h₂, _⟩ := proposition_1_34 _ _ _ _ _ _ _ _ _ G
  ⟨h₁, h₂⟩

/-- The diagonal `ac` cuts the face `abcd` in half [Prop. 1.34]. -/
theorem Parallelepiped.base_half {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.area a c d = Space.area a b c :=
  let ⟨_, _, _, _, G⟩ := P.base_lines
  (proposition_1_34 _ _ _ _ _ _ _ _ _ G).2.2.symm

end Elements.Book11
