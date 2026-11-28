import Elements.Book11.Prop31

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Equal angles `avc`, `avd` on one side of `va` are on one ray [Prop. 1.13 and sums of
angles]: else one would be a part of the other. -/
theorem same_ray : ∀ (v a c d : Point) (L C : Line),
    v.onLine L ∧ a.onLine L ∧ v.onLine C ∧ c.onLine C ∧ v ≠ a ∧ v ≠ c ∧ v ≠ d ∧
    ¬ c.onLine L ∧ c.sameSide d L ∧ ∠ a:v:c = ∠ a:v:d → d.onLine C := by
  euclid_intros
  by_contra hd
  euclid_apply line_from_points v d as D
  have hL : L ≠ C := by euclid_finish
  by_cases hs : d.sameSide a C
  · have := sum_angles_onlyif v a c d L C (by euclid_finish)
    have := degenerated_angle_onlyif v c d C (by euclid_finish)
    euclid_finish
  · have := triple_incidence_2 L C D v a c d (by euclid_finish)
    have := sum_angles_onlyif v a d c L D (by euclid_finish)
    have := degenerated_angle_onlyif v d c D (by euclid_finish)
    euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The figure of 11.32 in the plane of the base `pqrs`: on `qr`, in the angle at `q`
beyond `pq`, the parallelogram `qtxr` equal to a given triangle [Prop. 1.44], `t` on `pq`
produced and `x` on `sr`. -/
theorem fig32 : ∀ (p q r s c₁ c₂ c₃ : Point) (PQ SR PS QR C₁₂ C₂₃ C₃₁ : Line),
    p.onLine PQ ∧ q.onLine PQ ∧ s.onLine SR ∧ r.onLine SR ∧ p.onLine PS ∧ s.onLine PS ∧
    q.onLine QR ∧ r.onLine QR ∧ p ≠ q ∧ q ≠ r ∧ ¬ r.onLine PQ ∧ ¬ PQ.intersectsLine SR ∧
    ¬ PS.intersectsLine QR ∧ formTriangle c₁ c₂ c₃ C₁₂ C₂₃ C₃₁ →
    ∃ (t x : Point) (K : Line), t.onLine PQ ∧ between p q t ∧ x.onLine SR ∧ t.onLine K ∧
      x.onLine K ∧ ¬ K.intersectsLine QR ∧
      Triangle.area △q:t:x + Triangle.area △q:x:r = Triangle.area △c₁:c₂:c₃ := by
  euclid_intros
  euclid_apply extend_point PQ p q as t₀
  have hrq : r ≠ q := by euclid_finish
  have hqt : q ≠ t₀ := by euclid_finish
  have hpQR : ¬ p.onLine QR := by euclid_finish
  have hpos : 0 < ∠ r:q:t₀ := by
    by_contra h
    have := angle_range (∡ r:q:t₀)
    have : ∠ r:q:t₀ = 0 := by linarith [this.1]
    have := degenerated_angle_onlyif q t₀ r PQ (by euclid_finish)
    euclid_finish
  have hlt : ∠ r:q:t₀ < ∟ + ∟ := by
    by_contra h
    have := angle_range (∡ r:q:t₀)
    have : ∠ r:q:t₀ = ∟ + ∟ := by linarith [this.2]
    have := flat_angle_if r q t₀ ⟨hrq, hqt, this⟩
    euclid_finish
  obtain ⟨m, l, BM, AL, ML, hm, hpg, hang, harea⟩ :=
    Elements.Book1.proposition_44' r q c₁ c₂ c₃ r q t₀ p QR C₁₂ C₂₃ C₃₁ QR PQ
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, hpQR, hpos, hlt⟩
  -- `m` on `pq` produced, `l` on `sr`
  have hmPQ : m.onLine PQ := same_ray q r t₀ m QR PQ (by euclid_finish)
  have hBM : BM = PQ := by euclid_finish
  have hAL : AL = SR := parallel_line_unique r PQ AL SR
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by rw [← hBM]; euclid_finish,
      by euclid_finish⟩
  have hl : l.onLine SR := hAL ▸ (by euclid_finish)
  -- the parallelogram `qmlr` is double the triangle `qmr` [Props. 1.34, 1.37]
  euclid_apply line_from_points l q as LQ
  euclid_apply line_from_points r m as RM
  have h₁ := Elements.Book1.proposition_37' l q m r LQ BM ML QR RM AL (by euclid_finish)
  have h₂ := Elements.Book1.proposition_34 q m r l BM AL QR ML RM (by euclid_finish)
  have h₃ := Elements.Book1.proposition_34 m q l r BM AL ML QR LQ (by euclid_finish)
  refine ⟨m, l, ML, hmPQ, by euclid_finish, hl, by euclid_finish, by euclid_finish,
    by euclid_finish, ?_⟩
  euclid_finish


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 64000000 in
/-- Parallelepipeds `abcd`-`efgh`, `pqrs`-`p'q'r's'` with the same height `t` are to one
another as their bases. Euclid: to `qr` the parallelogram `qtxr` equal to `abcd` is
applied [Prop. 1.45], and the solid on it, of the same height, completed; it is equal to
`abcd`-`efgh` [Prop. 11.31], and the solid on `ptxs`, cut by the plane through `qr`, is to
it as `pqrs` is to `qtxr` [Prop. 11.25]. -/
theorem proposition_32 : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane) (t : ℝ),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧ Height π₂ π₁ t ∧
    Height ρ₂ ρ₁ t →
    pgram a b c d ∶ pgram p q r s ∷ solid a b c d e f g h ∶ solid p q r s p'
      q' r' s' := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ t
    ⟨P, Q, hP, hQ⟩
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
  have := hρ p p₁
  have hqν : ¬ q.onPlane ν₁ := fun h => hν q h qν
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨PQ, pPQ, qPQ⟩ := Space.line_from_points p q (by euclid_finish)
  obtain ⟨SR, sSR, rSR⟩ := Space.line_from_points s r (by euclid_finish)
  obtain ⟨PS, pPS, sPS⟩ := Space.line_from_points p s (by euclid_finish)
  obtain ⟨QR, qQR, rQR⟩ := Space.line_from_points q r (by euclid_finish)
  -- the base `abcd` is double the triangle `abc` [Prop. 1.34]
  have hhalf := proposition_1_34 a b c d AB DC AD BC π₁
    ⟨aAB, bAB, dDC, cDC, aAD, dAD, bBC,
    cBC, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish,
    fun x h₁ h₂ => hσ x (by euclid_finish) (by euclid_finish),
    fun x h₁ h₂ => hτ x (by euclid_finish) (by euclid_finish)⟩
  -- so equal to the triangle `ab₂c`, `bb₂` equal to `ab` on `ab` produced
  obtain ⟨a₀, oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨b₀, ob⟩ := Space.pull_point b π₁ b₁
  obtain ⟨c₀, oc⟩ := Space.pull_point c π₁ c₁
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB π₁ (by euclid_finish)
  have hab₀ : a₀ ≠ b₀ := fun h => (by euclid_finish : a ≠ b)
    (Space.over_unique π₁ a₀ a b ⟨oa, h ▸ ob⟩)
  have ha₀ := Space.over_on_line' π₁ a₀ AB₀ a AB ⟨oa, oAB, aAB⟩
  have hb₀ := Space.over_on_line' π₁ b₀ AB₀ b AB ⟨ob, oAB, bAB⟩
  have hc₀ : ¬ c₀.onLine AB₀ := fun h => (fun h' : c.onLine AB =>
    hσ c (by euclid_finish) cσ) (Space.over_on_line π₁ c₀ AB₀ c AB ⟨oc, oAB, h⟩)
  obtain ⟨b₂, hb₂, hbb, hlen⟩ := Elements.Book6.lay_beyond a₀ b₀ a₀ b₀ AB₀
    ⟨⟨ha₀, hb₀, hab₀⟩, hab₀⟩
  have harea₀ : Triangle.area △a₀:b₂:c₀ = Triangle.area △a₀:b₀:c₀ +
      Triangle.area △a₀:b₀:c₀ := by
    have := sum_areas_if a₀ b₂ b₀ c₀ AB₀ (by euclid_finish)
    have := Elements.Book6.proposition_1_eq c₀ b₀ a₀ b₂ AB₀ (by euclid_finish)
    euclid_finish
  -- the base `pqrs` in System E's plane, and to `qr` the parallelogram `qtxr` equal to
  -- `ab₂c` [Prop. 1.44]
  obtain ⟨p₀, op⟩ := Space.pull_point p ρ₁ p₁
  obtain ⟨q₀, oq⟩ := Space.pull_point q ρ₁ q₁
  obtain ⟨r₀, or⟩ := Space.pull_point r ρ₁ r₁
  obtain ⟨s₀, os⟩ := Space.pull_point s ρ₁ s₁
  obtain ⟨PQ₀, oPQ⟩ := Space.pull_line PQ ρ₁ (by euclid_finish)
  obtain ⟨SR₀, oSR⟩ := Space.pull_line SR ρ₁ (by euclid_finish)
  obtain ⟨PS₀, oPS⟩ := Space.pull_line PS ρ₁ (by euclid_finish)
  obtain ⟨QR₀, oQR⟩ := Space.pull_line QR ρ₁ (by euclid_finish)
  have := pull_parallel PQ SR PQ₀ SR₀ ρ₁ ⟨oPQ, oSR,
    fun x h₁ h₂ => hμ x (by euclid_finish) (by euclid_finish)⟩
  have := pull_parallel PS QR PS₀ QR₀ ρ₁ ⟨oPS, oQR,
    fun x h₁ h₂ => hν x (by euclid_finish) (by euclid_finish)⟩
  have hrPQ : ¬ r.onLine PQ := fun h => hμ r (by euclid_finish) rμ
  obtain ⟨B₂C, hb₂B, hcB⟩ := line_from_points b₂ c₀ (fun h => hc₀ (h ▸ hb₂))
  obtain ⟨CA, hcC, haC⟩ := line_from_points c₀ a₀ (fun h => hc₀ (h ▸ ha₀))
  have ol := fun (x : Space.Point) (x₀ : Point) (L : Space.Line) (L₀ : Line)
    (hx : ρ₁.over x₀ x) (hL : ρ₁.overLine L₀ L) (h : x.onLine L) =>
    Space.over_on_line' ρ₁ x₀ L₀ x L ⟨hx, hL, h⟩
  have ne := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : ρ₁.over x₀ x)
    (hy : ρ₁.over y₀ y) (h : x ≠ y) =>
    fun h₀ : x₀ = y₀ => h (Space.over_unique ρ₁ x₀ x y ⟨hx, h₀ ▸ hy⟩)
  obtain ⟨t₀, x₀, K₀, ht₁, ht₂, hx₁, ht₃, hx₂, hK, harea⟩ := fig32 p₀ q₀ r₀
    s₀ a₀ b₂ c₀ PQ₀
    SR₀ PS₀ QR₀ AB₀ B₂C CA ⟨ol _ _ _ _ op oPQ pPQ, ol _ _ _ _ oq oPQ qPQ,
      ol _ _ _ _ os oSR sSR, ol _ _ _ _ or oSR rSR, ol _ _ _ _ op oPS pPS,
      ol _ _ _ _ os oPS sPS, ol _ _ _ _ oq oQR qQR, ol _ _ _ _ or oQR rQR,
      ne _ _ _ _ op oq (by euclid_finish), ne _ _ _ _ oq or (by euclid_finish),
      fun h => hrPQ (Space.over_on_line ρ₁ r₀ PQ₀ r PQ ⟨or, oPQ, h⟩), ‹_›, ‹_›,
      ⟨⟨ha₀, hb₂, by euclid_finish⟩, hb₂B, hcB, hcC, haC, by euclid_finish,
        by euclid_finish, by euclid_finish⟩⟩
  obtain ⟨T, oT⟩ := Space.push_point t₀ ρ₁
  obtain ⟨X, oX⟩ := Space.push_point x₀ ρ₁
  obtain ⟨K, oK⟩ := Space.push_line K₀ ρ₁
  have TPQ := Space.over_on_line ρ₁ t₀ PQ₀ T PQ ⟨oT, oPQ, ht₁⟩
  have XSR := Space.over_on_line ρ₁ x₀ SR₀ X SR ⟨oX, oSR, hx₁⟩
  have TK := Space.over_on_line ρ₁ t₀ K₀ T K ⟨oT, oK, ht₃⟩
  have XK := Space.over_on_line ρ₁ x₀ K₀ X K ⟨oX, oK, hx₂⟩
  have bpqT := Space.over_between ρ₁ p₀ q₀ t₀ p q T ⟨op, oq, oT, ht₂⟩
  -- the section of `pqrs`-`p'q'r's'` produced, through `t`, parallel to `psp's'`
  have := hν p' p'ν
  have := hν s' s'ν
  have hp'ρ : ¬ p'.onPlane ρ₁ := fun h => hρ p' h p₂
  obtain ⟨PQ', pPQ', qPQ'⟩ := Space.line_from_points p' q' (by euclid_finish)
  obtain ⟨SR', sSR', rSR'⟩ := Space.line_from_points s' r' (by euclid_finish)
  obtain ⟨d', e', h', κ, ⟨-, d'SR, e'PQ', h'SR', Tκ, d'κ, e'κ, h'κ⟩, hκ⟩ :=
    section_exists p q r s p' q' r' s' T PQ SR PQ' SR' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
      ⟨Q, pPQ, qPQ, sSR,
      rSR, pPQ', qPQ', sSR', rSR', TPQ⟩
  have hTp : T ≠ p := (Space.between_symm _ _ _ bpqT).2.2.1.symm
  have hTq : T ≠ q := (Space.between_symm _ _ _ bpqT).2.2.2.1.symm
  have hTν₁ : ¬ T.onPlane ν₁ := fun h => hTp (by
    by_contra hne
    exact hν q (by euclid_finish) qν)
  have hTν₂ : ¬ T.onPlane ν₂ := fun h => hTq (by
    by_contra hne
    exact hν p pν (by euclid_finish))
  have hκ₁ : ParallelPlanes κ ν₁ := by
    rcases hκ with rfl | hκ
    · exact absurd Tκ hTν₁
    · exact hκ
  obtain ⟨PP, pPP, p'PP⟩ := Space.line_from_points p p' (by euclid_finish)
  have hκ₂ : ParallelPlanes κ ν₂ := parallel_planes_trans p s p' PS PP ν₁ κ ν₂ ⟨pPS, sPS,
    pPP, p'PP, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, hκ₁, fun x h₁ h₂ => hν x h₂ h₁, fun h => hTν₂ (h ▸ Tκ)⟩
  -- it meets `sr` at `x`: in the plane `pqrs`, both `td'` and `tx` are parallel to `qr`
  have hdX : d' = X := by
    have hTd' : T ≠ d' := fun h => hμ T (by euclid_finish) (h ▸ by euclid_finish)
    obtain ⟨TD, TTD, d'TD⟩ := Space.line_from_points T d' hTd'
    obtain ⟨d₀, od⟩ := Space.pull_point d' ρ₁ (by euclid_finish)
    obtain ⟨TD₀, oTD⟩ := Space.pull_line TD ρ₁ (by euclid_finish)
    have h₁ := pull_parallel TD QR TD₀ QR₀ ρ₁ ⟨oTD, oQR,
      fun x h₁ h₂ => hκ₂ x (by euclid_finish) (by euclid_finish)⟩
    have hTD : TD₀ = K₀ := parallel_line_unique t₀ QR₀ TD₀ K₀ ⟨by euclid_finish,
      by euclid_finish, ht₃, fun h => h₁ (intersection_symm _ _ h),
      fun h => hK (intersection_symm _ _ h)⟩
    have : d₀ = x₀ := by
      by_contra hne
      have : t₀.onLine SR₀ := by euclid_finish
      exact hμ T (by euclid_finish) (Space.over_on_line ρ₁ t₀ SR₀ T SR ⟨oT, oSR, this⟩ |>
        fun h => by euclid_finish)
    exact Space.over_unique ρ₁ d₀ d' X ⟨od, this ▸ oX⟩
  subst hdX
  have onp := fun (x : Space.Point) (L : Space.Line) (π : Space.Plane) (hx : x.onLine L)
    (hL : L.inPlane π) => Space.on_plane_of_in_plane x L π ⟨hx, hL⟩
  have hPQρ : PQ.inPlane ρ₁ := by euclid_finish
  have hSRρ : SR.inPlane ρ₁ := by euclid_finish
  have hPQμ : PQ.inPlane μ₁ := by euclid_finish
  have hSRμ : SR.inPlane μ₂ := by euclid_finish
  have hPQ'ρ : PQ'.inPlane ρ₂ := by euclid_finish
  have hSR'ρ : SR'.inPlane ρ₂ := by euclid_finish
  have hPQ'μ : PQ'.inPlane μ₁ := by euclid_finish
  have hSR'μ : SR'.inPlane μ₂ := by euclid_finish
  have νκ : ParallelPlanes ν₁ κ := fun x h₁ h₂ => hκ₁ x h₂ h₁
  have ν₂κ : ParallelPlanes ν₂ κ := fun x h₁ h₂ => hκ₂ x h₂ h₁
  have ν₂₁ : ParallelPlanes ν₂ ν₁ := fun x h₁ h₂ => hν x h₂ h₁
  -- the solids on `ptxs` and `qtxr`
  have CI : Parallelepiped p T d' s p' e' h' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ κ := ⟨hρ, hμ, νκ, p₁,
    onp _ _ _ TPQ hPQρ, onp _ _ _ d'SR hSRρ, s₁, p₂, onp _ _ _ e'PQ' hPQ'ρ,
    onp _ _ _ h'SR' hSR'ρ, s₂, pμ, onp _ _ _ TPQ hPQμ, onp _ _ _ e'PQ' hPQ'μ, p'μ, sμ,
    onp _ _ _ d'SR hSRμ, onp _ _ _ h'SR' hSR'μ, s'μ, pν, sν, s'ν, p'ν, Tκ, d'κ, h'κ, e'κ⟩
  have RI : Parallelepiped q T d' r q' e' h' r' ρ₁ ρ₂ μ₁ μ₂ ν₂ κ := ⟨hρ, hμ, ν₂κ, q₁,
    onp _ _ _ TPQ hPQρ, onp _ _ _ d'SR hSRρ, r₁, q₂, onp _ _ _ e'PQ' hPQ'ρ,
    onp _ _ _ h'SR' hSR'ρ, r₂, qμ, onp _ _ _ TPQ hPQμ, onp _ _ _ e'PQ' hPQ'μ, q'μ, rμ,
    onp _ _ _ d'SR hSRμ, onp _ _ _ h'SR' hSR'μ, r'μ, qν, rν, r'ν, q'ν, Tκ, d'κ, h'κ, e'κ⟩
  have nPQSR : ∀ x : Space.Point, x.onLine PQ → ¬ x.onLine SR := fun x h₁ h₂ =>
    hμ x (onp _ _ _ h₁ hPQμ) (onp _ _ _ h₂ hSRμ)
  have nPQ : ∀ x : Space.Point, x.onLine PQ → ¬ x.onLine PQ' := fun x h₁ h₂ =>
    hρ x (onp _ _ _ h₁ hPQρ) (onp _ _ _ h₂ hPQ'ρ)
  have nSR : ∀ x : Space.Point, x.onLine SR → ¬ x.onLine SR' := fun x h₁ h₂ =>
    hρ x (onp _ _ _ h₁ hSRρ) (onp _ _ _ h₂ hSR'ρ)
  obtain ⟨bsrX, -⟩ := strip_space p q T s r d' PQ SR ρ₁ ν₁ ν₂ κ ⟨hPQρ, hSRρ, pPQ, qPQ,
    TPQ, sSR, rSR, d'SR, nPQSR, pν, sν, qν, rν, Tκ, d'κ, hν, ν₂κ, νκ, bpqT⟩
  obtain ⟨bpqe, -⟩ := strip_space p q T p' q' e' PQ PQ' μ₁ ν₁ ν₂ κ ⟨hPQμ, hPQ'μ, pPQ, qPQ,
    TPQ, pPQ', qPQ', e'PQ', nPQ, pν, p'ν, qν, q'ν, Tκ, e'κ, hν, ν₂κ, νκ, bpqT⟩
  obtain ⟨bsrh, -⟩ := strip_space s r d' s' r' h' SR SR' μ₂ ν₁ ν₂ κ
    ⟨hSRμ, hSR'μ, sSR, rSR,
    d'SR, sSR', rSR', h'SR', nSR, sν, s'ν, rν, r'ν, d'κ, h'κ, hν, ν₂κ, νκ, bsrX⟩
  -- as the base `pqrs` is to `qtxr`, so the solid on `pqrs` to that on `qtxr`
  -- [Prop. 11.25]
  have h₁ := proposition_25 p T d' s p' e' h' s' q r r' q' ρ₁ ρ₂ μ₁ μ₂ ν₁ κ ν₂
    ⟨CI, ν₂₁, ν₂κ,
    qν, rν, r'ν, q'ν, bpqT, bsrX, bsrh, bpqe⟩
  -- and the solid on `qtxr`, on a base equal to `abcd`, is equal to `abcd`-`efgh`
  -- [Prop. 11.31]
  have harea' : size (pgram a b c d) = size (pgram q T d' r) := by
    simp only [size_pgram]
    rw [Space.over_area ρ₁ q₀ t₀ x₀ q T d' ⟨oq, oT, oX⟩,
      Space.over_area ρ₁ q₀ x₀ r₀ q d' r ⟨oq, oX, or⟩, harea, harea₀,
      ← Space.over_area π₁ a₀ b₀ c₀ a b c ⟨oa, ob, oc⟩]
    linarith [hhalf.2.2]
  have h₂ := proposition_31 a b c d e f g h q T d' r q' e' h' r' π₁ π₂ σ₁ σ₂
    τ₁ τ₂ ρ₁ ρ₂ μ₁
    μ₂ ν₂ κ t ⟨P, RI, harea', hP, hQ⟩
  exact Proportional.of_size h₁.inv harea'.symm rfl h₂.symm rfl

end Elements.Book11
