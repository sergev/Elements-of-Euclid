import Elements.Book11.Prop23
import Elements.Book11.Prop26
import Elements.Book11.Axioms

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- Prop. 1.34 in space: in a parallelogram `abcd` the opposite sides are equal, and the
diagonal `ac` bisects it. -/
theorem proposition_1_34 : ∀ (a b c d : Space.Point) (AB DC AD BC : Space.Line)
    (π : Space.Plane),
    a.onLine AB ∧ b.onLine AB ∧ d.onLine DC ∧ c.onLine DC ∧ a.onLine AD ∧ d.onLine AD ∧
    b.onLine BC ∧ c.onLine BC ∧ a ≠ b ∧ a ≠ d ∧ AB.inPlane π ∧ DC.inPlane π ∧
    AD.inPlane π ∧ BC.inPlane π ∧ (∀ p : Space.Point, p.onLine AB → ¬ p.onLine DC) ∧
    (∀ p : Space.Point, p.onLine AD → ¬ p.onLine BC) →
    Space.dist a b = Space.dist d c ∧ Space.dist a d = Space.dist b c ∧
    Space.area a b c = Space.area a c d := by
  rintro a b c d AB DC AD BC π
    ⟨ha, hb, hd, hc, ha', hd', hb', hc', hab, had, hAB, hDC, hAD, hBC, h₁, h₂⟩
  have := h₁ a ha
  have := h₁ b hb
  have := h₂ a ha'
  have := h₂ d hd'
  have hac : a ≠ c := fun e => h₁ a ha (e ▸ hc)
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point d π as d'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line DC π as DC'
  euclid_apply Space.pull_line AD π as AD'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply pull_parallel AB DC AB' DC' π
  euclid_apply pull_parallel AD BC AD' BC' π
  euclid_apply line_from_points a' c' as AC'
  euclid_apply Elements.Book1.proposition_34 b' a' c' d' AB' DC' BC' AD' AC'
  euclid_finish

/-- The points of a plane `σ` parallel to `π` are on one side of `π`. -/
theorem same_side_of_parallel : ∀ (p q : Space.Point) (π σ : Space.Plane),
    (∀ x : Space.Point, x.onPlane π → ¬ x.onPlane σ) ∧ p.onPlane σ ∧ q.onPlane σ →
    p.sameSide q π := by
  rintro p q π σ ⟨h, hp, hq⟩
  have hpπ : ¬ p.onPlane π := fun h' => h p h' hp
  have hqπ : ¬ q.onPlane π := fun h' => h q h' hq
  by_contra hs
  obtain ⟨x, hx, hb⟩ := Space.cross_plane p q π ⟨hpπ, hqπ, hs⟩
  exact h x hx (Space.between_on_plane p x q σ ⟨hb, hp, hq⟩)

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

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The face `abcd` has its opposite sides equal [Props. 11.16, 1.34]. -/
theorem Parallelepiped.face {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
      (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Space.dist a b = Space.dist d c ∧ Space.dist a d = Space.dist b c := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have := hτ a aτ
  have := hτ d dτ
  have := hσ a aσ
  have := hσ b bσ
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AD, hA', hD'⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, hB', hC'⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have := proposition_1_34 a b c d AB DC AD BC π₁ ⟨hA, hB, hD, hC, hA', hD', hB', hC',
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, p₁, p₂⟩
  exact ⟨this.1, this.2.1⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- 11.24 for the opposite faces `abfe`, `dcgh`: parallelograms, since the common sections
of parallel planes are parallel [Prop. 11.16]; and equal, the angles `abf`, `dcg` being
equal [Prop. 11.10], with their sides [Prop. 1.34], so the triangles `abf`, `dcg`
[Prop. 1.4], halves of the parallelograms [Prop. 1.34]. -/
theorem proposition_24_pair : ∀ (a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane), Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ →
    IsPgram a b f e ∧ IsPgram d c g h ∧ size (pgram a b f e) = size (pgram d c g h) := by
  rintro a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂
    ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ,
    bσ, fσ, eσ, dσ, cσ, gσ, hσ', aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩
  have := hπ a a₁
  have := hπ b b₁
  have := hπ c c₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hσ f fσ
  have := hσ e eσ
  have := hτ a aτ
  have := hτ d dτ
  have := hτ h hτ'
  have := hτ e eτ
  have hab : a ≠ b := by euclid_finish
  have hae : a ≠ e := by euclid_finish
  have hbf : b ≠ f := by euclid_finish
  have hdc : d ≠ c := by euclid_finish
  have hdh : d ≠ h := by euclid_finish
  have hcg : c ≠ g := by euclid_finish
  have hef : e ≠ f := by euclid_finish
  have hhg : h ≠ g := by euclid_finish
  euclid_apply Space.line_from_points a b hab as AB
  euclid_apply Space.line_from_points d c hdc as DC
  euclid_apply Space.line_from_points b f hbf as BF
  euclid_apply Space.line_from_points c g hcg as CG
  euclid_apply Space.line_from_points a e hae as AE
  euclid_apply Space.line_from_points d h hdh as DH
  euclid_apply Space.line_from_points e f hef as EF
  euclid_apply Space.line_from_points h g hhg as HG
  -- the common sections are parallel [Prop. 11.16]
  have pAB := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have pBF := proposition_16 BF CG σ₁ σ₂ τ₂ ⟨hσ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have pAE := proposition_16 AE BF τ₁ τ₂ σ₁ ⟨hτ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have pDH := proposition_16 DH CG τ₁ τ₂ σ₂ ⟨hτ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have pAB' := proposition_16 AB EF π₁ π₂ σ₁ ⟨hπ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have pDC := proposition_16 DC HG π₁ π₂ σ₂ ⟨hπ, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  refine ⟨⟨AB, EF, AE, BF, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, pAB', pAE⟩, ⟨DC, HG, DH, CG, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, pDC, pDH⟩, ?_⟩
  obtain ⟨_, _, _, hAB⟩ := pAB
  obtain ⟨_, _, _, hBF⟩ := pBF
  obtain ⟨_, _, _, hAE⟩ := pAE
  obtain ⟨_, _, _, hDH⟩ := pDH
  obtain ⟨_, _, _, hAB'⟩ := pAB'
  obtain ⟨_, _, _, hDC⟩ := pDC
  -- `ab`, `bf` equal to `dc`, `cg` [Prop. 1.34]
  euclid_apply Space.line_from_points a d (by euclid_finish) as AD
  euclid_apply Space.line_from_points b c (by euclid_finish) as BC
  euclid_apply Space.line_from_points f g (by euclid_finish) as FG
  obtain ⟨_, _, _, hAD⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, hBC⟩ := proposition_16 BC FG π₁ π₂ τ₂ ⟨hπ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have s₁ := proposition_1_34 a b c d AB DC AD BC π₁ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hab, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hAB, hAD⟩
  have s₂ := proposition_1_34 b c g f BC FG BF CG τ₂ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hbf, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hBC, hBF⟩
  -- the angles `abf`, `dcg` are equal [Prop. 11.10]
  have hang := proposition_10 a b f d c g AB BF DC CG π₁ τ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hab, hbf.symm, hdc,
    hcg.symm, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    hAB, hBF, same_side_of_parallel a d τ₂ τ₁ ⟨fun x h₁ h₂ => hτ x h₂ h₁, aτ, dτ⟩,
    same_side_of_parallel f g π₁ π₂ ⟨hπ, f₂, g₂⟩⟩
  -- the triangles `abf`, `dcg` are equal [Prop. 1.4]
  euclid_apply Space.line_from_points a f (by euclid_finish) as AF
  euclid_apply Space.line_from_points d g (by euclid_finish) as DG
  have t := proposition_1_4 b a f c d g AB AF BF DC DG CG ⟨by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  -- each half of its parallelogram [Prop. 1.34]
  have s₃ := proposition_1_34 a b f e AB EF AE BF σ₁ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hab, hae, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hAB', hAE⟩
  have s₄ := proposition_1_34 d c g h DC HG DH CG σ₂ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hdc, hdh, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, hDC, hDH⟩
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
