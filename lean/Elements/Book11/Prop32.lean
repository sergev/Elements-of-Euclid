import Elements.Book11.Prop31

namespace Elements.Book11

open Elements.Book5 Elements.Book6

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


set_option maxHeartbeats 1000000 in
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
  have hρ := Q.1
  have hμ := Q.2.1
  have hν := Q.2.2.1
  have hhalf := P.base_half
  obtain ⟨AB, DC, AD, BC, aAB, bAB, -, cDC, -, -, -, -, hab, -, iAB, -, -, -, nAB, -⟩ :=
    P.base_lines
  obtain ⟨PQ, SR, PQ', SR', PS, QR, PS', QR', PP, QQ, RR, SS, E, G⟩ := Q.edges
  -- the triangle `abc`, half the base [Prop. 1.34], and `ab₂c` equal to the base, `bb₂`
  -- equal to `ab` on `ab` produced
  obtain ⟨a₀, oa⟩ := Space.pull_point a π₁ P.2.2.2.1
  obtain ⟨b₀, ob⟩ := Space.pull_point b π₁ P.2.2.2.2.1
  obtain ⟨c₀, oc⟩ := Space.pull_point c π₁ P.2.2.2.2.2.1
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB π₁ iAB
  have hab₀ : a₀ ≠ b₀ := fun h => hab (Space.over_unique π₁ a₀ a b ⟨oa, h ▸ ob⟩)
  have ha₀ := Space.over_on_line' π₁ a₀ AB₀ a AB ⟨oa, oAB, aAB⟩
  have hb₀ := Space.over_on_line' π₁ b₀ AB₀ b AB ⟨ob, oAB, bAB⟩
  have hc₀ : ¬ c₀.onLine AB₀ := fun h =>
    nAB c (Space.over_on_line π₁ c₀ AB₀ c AB ⟨oc, oAB, h⟩) cDC
  obtain ⟨b₂, hb₂, hbb, hlen⟩ := Elements.Book6.lay_beyond a₀ b₀ a₀ b₀ AB₀
    ⟨⟨ha₀, hb₀, hab₀⟩, hab₀⟩
  have harea₀ : Triangle.area △a₀:b₂:c₀ = Triangle.area △a₀:b₀:c₀ +
      Triangle.area △a₀:b₀:c₀ := by
    have := sum_areas_if a₀ b₂ b₀ c₀ AB₀ (by euclid_finish)
    have := Elements.Book6.proposition_1_eq c₀ b₀ a₀ b₂ AB₀ (by euclid_finish)
    euclid_finish
  obtain ⟨B₂C, hb₂B, hcB⟩ := line_from_points b₂ c₀ (fun h => hc₀ (h ▸ hb₂))
  obtain ⟨CA, hcC, haC⟩ := line_from_points c₀ a₀ (fun h => hc₀ (h ▸ ha₀))
  -- the base `pqrs` in System E's plane, and to `qr` the parallelogram `qtxr` equal to
  -- `ab₂c` [Prop. 1.44]
  obtain ⟨p₀, q₀, r₀, s₀, PQ₀, SR₀, PS₀, QR₀, op, oq, or, os, oPQ, oSR, oPS, oQR, n₁, n₂⟩ :=
    pull_pgram _ _ _ _ _ _ _ _ _ G
  obtain ⟨t₀, x₀, K₀, ht₁, ht₂, hx₁, ht₃, hx₂, hK, harea⟩ := fig32 p₀ q₀ r₀
    s₀ a₀ b₂ c₀ PQ₀ SR₀ PS₀ QR₀ AB₀ B₂C CA (by euclid_finish)
  obtain ⟨T, oT⟩ := Space.push_point t₀ ρ₁
  obtain ⟨X, oX⟩ := Space.push_point x₀ ρ₁
  obtain ⟨K, oK⟩ := Space.push_line K₀ ρ₁
  obtain ⟨TPQ, XSR, TK, XK, bpqT⟩ : T.onLine PQ ∧ X.onLine SR ∧ T.onLine K ∧ X.onLine K ∧
      Space.between p q T := by euclid_finish
  -- the section of `pqrs`-`p'q'r's'` produced, through `t`, parallel to `psp's'`
  obtain ⟨d', e', h', κ, ⟨-, d'SR, e'PQ', h'SR', Tκ, d'κ, e'κ, h'κ⟩, hκ⟩ :=
    section_exists p q r s p' q' r' s' T PQ SR PQ' SR' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ (by euclid_finish)
  have hTp : T ≠ p := (Space.between_symm _ _ _ bpqT).2.2.1.symm
  have hTq : T ≠ q := (Space.between_symm _ _ _ bpqT).2.2.2.1.symm
  have hTν₁ : ¬ T.onPlane ν₁ := fun h => hTp (by
    by_contra hne
    exact hν q (by euclid_finish) (by euclid_finish))
  have hTν₂ : ¬ T.onPlane ν₂ := fun h => hTq (by
    by_contra hne
    exact hν p (by euclid_finish) (by euclid_finish))
  have hκ₁ : ParallelPlanes κ ν₁ := by
    rcases hκ with rfl | hκ
    · exact absurd Tκ hTν₁
    · exact hκ
  have hκ₂ : ParallelPlanes κ ν₂ := parallel_planes_trans p s p' PS PP ν₁ κ ν₂ ⟨by
    euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, hκ₁,
    hν.symm, fun h => hTν₂ (h ▸ Tκ)⟩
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
  have νκ := hκ₁.symm
  have ν₂κ := hκ₂.symm
  -- the solids on `ptxs` and `qtxr`
  have CI : Parallelepiped p T d' s p' e' h' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ κ := by euclid_finish
  have RI : Parallelepiped q T d' r q' e' h' r' ρ₁ ρ₂ μ₁ μ₂ ν₂ κ := by euclid_finish
  have nPQ : Apart PQ PQ' := apart_of_parallel hρ (by euclid_finish) (by euclid_finish)
  have nSR : Apart SR SR' := apart_of_parallel hρ (by euclid_finish) (by euclid_finish)
  obtain ⟨bsrX, -⟩ := strip_space p q T s r d' PQ SR ρ₁ ν₁ ν₂ κ (by euclid_finish)
  obtain ⟨bpqe, -⟩ := strip_space p q T p' q' e' PQ PQ' μ₁ ν₁ ν₂ κ (by euclid_finish)
  obtain ⟨bsrh, -⟩ := strip_space s r d' s' r' h' SR SR' μ₂ ν₁ ν₂ κ (by euclid_finish)
  -- as the base `pqrs` is to `qtxr`, so the solid on `pqrs` to that on `qtxr`
  -- [Prop. 11.25]
  have h₁ := proposition_25 p T d' s p' e' h' s' q r r' q' ρ₁ ρ₂ μ₁ μ₂ ν₁ κ ν₂
    ⟨CI, hν.symm, ν₂κ, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, bpqT, bsrX, bsrh, bpqe⟩
  -- and the solid on `qtxr`, on a base equal to `abcd`, is equal to `abcd`-`efgh`
  -- [Prop. 11.31]
  have harea' : size (pgram a b c d) = size (pgram q T d' r) := by
    simp only [size_pgram]
    rw [Space.over_area ρ₁ q₀ t₀ x₀ q T d' ⟨oq, oT, oX⟩,
      Space.over_area ρ₁ q₀ x₀ r₀ q d' r ⟨oq, oX, or⟩, harea, harea₀,
      ← Space.over_area π₁ a₀ b₀ c₀ a b c ⟨oa, ob, oc⟩]
    linarith [hhalf]
  have h₂ := proposition_31 a b c d e f g h q T d' r q' e' h' r' π₁ π₂ σ₁ σ₂
    τ₁ τ₂ ρ₁ ρ₂ μ₁
    μ₂ ν₂ κ t ⟨P, RI, harea', hP, hQ⟩
  exact Proportional.of_size h₁.inv harea'.symm rfl h₂.symm rfl

end Elements.Book11
