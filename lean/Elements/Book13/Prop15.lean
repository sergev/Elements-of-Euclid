import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A point `b` at right angles to the straight line `pa` at `p` is off it. -/
theorem right_off_line : ∀ (a p b : Space.Point) (L : Space.Line),
    p.onLine L ∧ a.onLine L ∧ p ≠ a ∧ b ≠ p ∧ Space.angle a p b = ∟ → ¬ b.onLine L := by
  rintro a p b L ⟨hp, ha, hpa, hbp, hR⟩ hb
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point p π as p'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_line L π as L'
  have h₁ : ∠ a':p':b' = ∟ := by euclid_finish
  have := off_line_of_right a' p' b' L' (by euclid_finish)
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- At a corner `p` of a face in the plane `σ`, with sides `pa`, `pb` at right angles,
`qp` at right angles to both is at right angles to the plane [Prop. 11.4], and so to `pr`
for any `r` of the plane [Def. 11.3]. -/
theorem right_from_face : ∀ (q p a b r : Space.Point) (σ : Space.Plane),
    p.onPlane σ ∧ a.onPlane σ ∧ b.onPlane σ ∧ r.onPlane σ ∧ a ≠ p ∧ b ≠ p ∧ q ≠ p ∧
    r ≠ p ∧ Space.angle a p b = ∟ ∧ Space.angle q p a = ∟ ∧ Space.angle q p b = ∟ →
    Space.angle q p r = ∟ := by
  rintro q p a b r σ ⟨hp, ha, hb, hr, hap, hbp, hqp, hrp, h₁, h₂, h₃⟩
  obtain ⟨PA, pPA, aPA⟩ := Space.line_from_points p a (Ne.symm hap)
  obtain ⟨PB, pPB, bPB⟩ := Space.line_from_points p b (Ne.symm hbp)
  have hbPA := right_off_line a p b PA ⟨pPA, aPA, Ne.symm hap, hbp, h₁⟩
  have R := proposition_4 a b p q PA PB σ
    ⟨Space.line_in_plane p a PA σ ⟨Ne.symm hap, pPA, aPA, hp, ha⟩,
      Space.line_in_plane p b PB σ ⟨Ne.symm hbp, pPB, bPB, hp, hb⟩, pPA, pPB, aPA, bPB,
      hap, hbp, fun h => hbPA (h ▸ bPB), hqp, h₂, h₃⟩
  exact R.2.2 r hr hrp

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Prop. 1.47 in space, for a right angle `bac`. -/
theorem right_sq : ∀ (a b c : Space.Point), b ≠ a ∧ c ≠ a ∧ Space.angle b a c = ∟ →
    Space.dist b c * Space.dist b c =
      Space.dist b a * Space.dist b a + Space.dist a c * Space.dist a c := by
  rintro a b c ⟨hba, hca, hR⟩
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (Ne.symm hba)
  obtain ⟨CA, cCA, aCA⟩ := Space.line_from_points c a hca
  have hc := right_off_line b a c AB ⟨aAB, bAB, Ne.symm hba, hca, hR⟩
  have hbc : b ≠ c := fun h => hc (h ▸ bAB)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c hbc
  exact proposition_1_47 a b c AB BC CA ⟨⟨aAB, bAB, Ne.symm hba, bBC, cBC, cCA, aCA,
    fun h => hc (h ▸ cBC), fun h => hc (by
      have : CA = AB := Space.line_unique a b CA AB ⟨Ne.symm hba, aCA, h ▸ bBC,
        aAB, bAB⟩
      exact this ▸ cCA), fun h => hc (h ▸ cCA)⟩, hR⟩

/-- Ends of a side of length `s > 0` are distinct. -/
theorem ne_of_dist {a b : Space.Point} {s : ℝ} (h : Space.dist a b = s) (hs : 0 < s) :
    a ≠ b := fun e => by
  subst e
  rw [Space.dist_self] at h
  linarith

/-- A right angle at `p` makes `p`, `q`, `r` three points. -/
theorem ne_of_right {q p r : Space.Point} (hq : q ≠ p) (hr : r ≠ p)
    (h : Space.angle q p r = ∟) : q ≠ r := by
  obtain ⟨L, pL, qL⟩ := Space.line_from_points p q (Ne.symm hq)
  have := right_off_line q p r L ⟨pL, qL, Ne.symm hq, hr, h⟩
  exact fun e => this (e ▸ qL)

/-- `on_sphere` for a right angle `kpg`, `o` the middle of `kg`. -/
theorem on_sphere' : ∀ (k p g o : Space.Point), p ≠ k ∧ p ≠ g ∧ Space.between k o g ∧
    Space.dist k o = Space.dist o g ∧ Space.angle k p g = ∟ →
    Space.dist o p = Space.dist o k := by
  rintro k p g o ⟨hpk, hpg, hb, hm, hR⟩
  have hkg := ne_of_right (Ne.symm hpk) (Ne.symm hpg) hR
  obtain ⟨KG, kKG, gKG⟩ := Space.line_from_points k g hkg
  obtain ⟨PK, pPK, kPK⟩ := Space.line_from_points p k hpk
  have := right_off_line k p g PK ⟨pPK, kPK, hpk, Ne.symm hpg, hR⟩
  refine on_sphere k p g o KG ⟨kKG, gKG, hkg, hb, hm, fun hp => this ?_, hR⟩
  have : PK = KG := Space.line_unique p k PK KG ⟨hpk, pPK, kPK, hp, kKG⟩
  exact this ▸ gKG

set_option maxHeartbeats 4000000 in
/-- The cube is enclosed in the sphere on its diameter `kg`, `k` = `v 4`, `g` = `v 2`:
the semicircle on `kg` passes through each corner, the angle there being right
[Props. 11.4, 3.31]; and the square on `kg` is three times the square on the side
[Prop. 1.47]. -/
theorem cube_enclosed : ∀ (v : ℕ → Space.Point) (s : ℝ), Cube v s →
    ∃ o : Space.Point, Enclosed 8 v o (Space.dist o (v 4)) ∧
      Space.dist (v 4) (v 2) = Space.dist o (v 4) + Space.dist o (v 4) ∧
      Space.dist (v 4) (v 2) * Space.dist (v 4) (v 2) = 3 * (s * s) := by
  rintro v s ⟨hs, hF⟩
  obtain ⟨⟨π₀, p00, p01, p02, p03⟩, d01, d12, d23, d30, a0, a1, a2, a3⟩ :=
    hF (0, 1, 2, 3) (by simp [cubeFaces])
  obtain ⟨⟨π₁, p14, p15, p16, p17⟩, d45, d56, d67, d74, b4, b5, b6, b7⟩ :=
    hF (4, 5, 6, 7) (by simp [cubeFaces])
  obtain ⟨⟨π₂, p20, p21, p25, p24⟩, -, d15, d54, d40, c0, c1, c5, c4⟩ :=
    hF (0, 1, 5, 4) (by simp [cubeFaces])
  obtain ⟨⟨π₃, p31, p32, p36, p35⟩, -, d26, d65, d51, e1, e2, e6, e5⟩ :=
    hF (1, 2, 6, 5) (by simp [cubeFaces])
  obtain ⟨⟨π₄, p43, p42, p46, p47⟩, d32, -, -, d73, g3, g2, g6, g7⟩ :=
    hF (3, 2, 6, 7) (by simp [cubeFaces])
  obtain ⟨⟨π₅, p50, p53, p57, p54⟩, d03, d37, -, -, h0, h3, h7, h4⟩ :=
    hF (0, 3, 7, 4) (by simp [cubeFaces])
  -- the sides are distinct points
  have n01 := ne_of_dist d01 hs
  have n12 := ne_of_dist d12 hs
  have n23 := ne_of_dist d23 hs
  have n30 := ne_of_dist d30 hs
  have n45 := ne_of_dist d45 hs
  have n56 := ne_of_dist d56 hs
  have n67 := ne_of_dist d67 hs
  have n74 := ne_of_dist d74 hs
  have n15 := ne_of_dist d15 hs
  have n40 := ne_of_dist d40 hs
  have n26 := ne_of_dist d26 hs
  have n73 := ne_of_dist d73 hs
  have sy := Space.angle_symm
  -- the diagonals of the faces
  have n02 : v 0 ≠ v 2 := ne_of_right n01 (Ne.symm n12) a1
  have n14 : v 1 ≠ v 4 := ne_of_right (Ne.symm n01) n40 (by
    rw [sy _ _ _ ⟨Ne.symm n01, n40⟩]; exact c0)
  have n34 : v 3 ≠ v 4 := ne_of_right n30 n40 (by
    rw [sy _ _ _ ⟨n30, n40⟩]; exact h0)
  -- the angle at each corner on `kg` is right [Props. 11.4, 3.31]
  have r0 : Space.angle (v 4) (v 0) (v 2) = ∟ :=
    right_from_face (v 4) (v 0) (v 1) (v 3) (v 2) π₀ ⟨p00, p01, p03, p02, Ne.symm n01,
      n30, n40, Ne.symm n02, by rw [sy _ _ _ ⟨Ne.symm n01, n30⟩]; exact a0, c0, h0⟩
  have r1 : Space.angle (v 2) (v 1) (v 4) = ∟ :=
    right_from_face (v 2) (v 1) (v 0) (v 5) (v 4) π₂ ⟨p21, p20, p25, p24, n01,
      Ne.symm n15, Ne.symm n12, Ne.symm n14, c1,
      by rw [sy _ _ _ ⟨Ne.symm n12, n01⟩]; exact a1,
      by rw [sy _ _ _ ⟨Ne.symm n12, Ne.symm n15⟩]; exact e1⟩
  have r3 : Space.angle (v 2) (v 3) (v 4) = ∟ :=
    right_from_face (v 2) (v 3) (v 0) (v 7) (v 4) π₅ ⟨p53, p50, p57, p54, Ne.symm n30,
      n73, n23, Ne.symm n34, h3, a3,
      by rw [sy _ _ _ ⟨n23, n73⟩]; exact g3⟩
  have n52 : v 5 ≠ v 2 := ne_of_right (Ne.symm n15) (Ne.symm n12) e1
  have r5 : Space.angle (v 4) (v 5) (v 2) = ∟ :=
    right_from_face (v 4) (v 5) (v 1) (v 6) (v 2) π₃ ⟨p35, p31, p36, p32, n15,
      Ne.symm n56, n45, Ne.symm n52,
      by rw [sy _ _ _ ⟨n15, Ne.symm n56⟩]; exact e5,
      by rw [sy _ _ _ ⟨n45, n15⟩]; exact c5, b5⟩
  have n72 : v 7 ≠ v 2 := ne_of_right n73 n23 g3
  have r7 : Space.angle (v 4) (v 7) (v 2) = ∟ :=
    right_from_face (v 4) (v 7) (v 3) (v 6) (v 2) π₄ ⟨p47, p43, p46, p42, Ne.symm n73,
      n67, Ne.symm n74, Ne.symm n72,
      by rw [sy _ _ _ ⟨Ne.symm n73, n67⟩]; exact g7,
      by rw [sy _ _ _ ⟨Ne.symm n74, Ne.symm n73⟩]; exact h7,
      by rw [sy _ _ _ ⟨Ne.symm n74, n67⟩]; exact b7⟩
  have n46 : v 4 ≠ v 6 := ne_of_right n45 (Ne.symm n56) b5
  have r6 : Space.angle (v 2) (v 6) (v 4) = ∟ :=
    right_from_face (v 2) (v 6) (v 5) (v 7) (v 4) π₁ ⟨p16, p15, p17, p14, n56,
      Ne.symm n67, n26, n46, b6, e6, g6⟩
  -- the middle `o` of the diameter `kg`: each corner is on the sphere about it
  have n42 : v 4 ≠ v 2 := ne_of_right n40 (Ne.symm n02) r0
  obtain ⟨o, hb, hm⟩ := Elements.Book12.exists_mid (v 4) (v 2) n42
  have on : ∀ p, p ≠ v 4 → p ≠ v 2 → Space.angle (v 4) p (v 2) = ∟ →
      Space.dist o p = Space.dist o (v 4) := fun p h₁ h₂ h₃ =>
    on_sphere' (v 4) p (v 2) o ⟨h₁, h₂, hb, hm, h₃⟩
  have o2 : Space.dist o (v 2) = Space.dist o (v 4) := by
    rw [Space.dist_symm o (v 4)]; exact hm.symm
  refine ⟨o, fun i hi => ?_, ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact on _ (Ne.symm n40) n02 r0
    · exact on _ n14 n12 (by rw [sy _ _ _ ⟨Ne.symm n14, Ne.symm n12⟩]; exact r1)
    · exact o2
    · exact on _ n34 (Ne.symm n23) (by rw [sy _ _ _ ⟨Ne.symm n34, n23⟩]; exact r3)
    · rfl
    · exact on _ (Ne.symm n45) n52 r5
    · exact on _ (Ne.symm n46) (Ne.symm n26) (by
        rw [sy _ _ _ ⟨n46, n26⟩]; exact r6)
    · exact on _ n74 n72 r7
  · have := Elements.Book12.dist_between (v 4) o (v 2) hb
    rw [Space.dist_symm (v 4) o] at this
    linarith
  · -- the square on `kg` is the squares on `ke`, `eg`, and that on `eg` the squares on
    -- `ef`, `fg` [Prop. 1.47]
    have t₁ := right_sq (v 0) (v 4) (v 2) ⟨n40, Ne.symm n02, r0⟩
    have t₂ := right_sq (v 1) (v 0) (v 2) ⟨n01, Ne.symm n12, a1⟩
    rw [t₁, t₂, d40, d01, d12]
    ring

set_option maxHeartbeats 4000000 in
/-- The side of the cube in a sphere with the diameter `ab`: `ab` cut at `c`, `ac` double
`cb` [Prop. 6.9], the semicircle on `ab`, `cd` at right angles: the square on `ab` is
three times that on `bd` [Prop. 6.8, Def. 5.9]. In the plane `π` of `a`, `b`, `bd` is
`b'd`. -/
theorem cube_side : ∀ (a b : Space.Point) (π : Space.Plane), a ≠ b ∧ a.onPlane π ∧
    b.onPlane π → ∃ d : Space.Point, d.onPlane π ∧ d ≠ b ∧
      Space.dist a b * Space.dist a b = 3 * (Space.dist d b * Space.dist d b) := by
  rintro a b π ⟨hab, ha, hb⟩
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hab' : a' ≠ b' := fun h => hab (Space.over_unique π a' a b ⟨oa, h ▸ ob⟩)
  obtain ⟨AB, aAB, bAB⟩ := line_from_points a' b' hab'
  obtain ⟨c, hc, h3⟩ := cut_part 3 (by decide) a' b' AB ⟨aAB, bAB, hab'⟩
  obtain ⟨d, -, -, -, hbd, -, -⟩ := semicircle_mean a' b' c AB ⟨⟨aAB, bAB, hab'⟩, hc⟩
  obtain ⟨D, oD⟩ := Space.push_point d π
  have e₁ : Space.dist a b = |(a'─b')| := Space.over_dist π a' b' a b ⟨oa, ob⟩
  have e₂ : Space.dist D b = |(d─b')| := Space.over_dist π d b' D b ⟨oD, ob⟩
  have q₁ : |(d─b')| = |(b'─d)| := segment_symmetric d b'
  have q₂ : |(b'─c)| = |(c─b')| := segment_symmetric b' c
  have hpos : 0 < |(a'─b')| := length_pos_of_ne a' b' hab'
  refine ⟨D, Space.over_on_plane π d D oD, fun h => ?_, ?_⟩
  · subst h
    have : d = b' := Space.over_inj π d b' D ⟨oD, ob⟩
    have h0 : |(b'─d)| = 0 := zero_segment_onlyif b' d this.symm
    rw [h0, q₂] at hbd
    push_cast at h3
    nlinarith
  · rw [e₁, e₂, q₁, hbd, q₂]
    push_cast at h3
    nlinarith

set_option maxHeartbeats 4000000 in
/-- To construct a cube, enclose it in a sphere with the given diameter `ab`, and show
that the square on the diameter is three times the square on the side. The side is `bd`
of `cube_side`, the cube that of `exists_cube` (the square `efgh`, `ek`, `fl`, `gm`, `hn`
at right angles to its plane [Props. 11.12, 11.27]), and its sphere that on `kg`
(`cube_enclosed`): `kg` is equal to `ab`. -/
theorem proposition_15 : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ), Cube v s ∧
      Enclosed 8 v o r ∧ r + r = Space.dist a b ∧
      Space.dist a b * Space.dist a b = 3 * (s * s) := by
  intro a b hab
  obtain ⟨π, ha, hb, -⟩ := Space.plane_from_points a b a
  obtain ⟨d, hd, hdb, h3⟩ := cube_side a b π ⟨hab, ha, hb⟩
  obtain ⟨p, hp⟩ := Space.point_off_plane π
  obtain ⟨v, hC, -, -, -, -⟩ := exists_cube d b p π ⟨hdb, hd, hb, hp⟩
  obtain ⟨o, hE, hr, h3'⟩ := cube_enclosed v _ hC
  refine ⟨v, _, o, _, hC, hE, ?_, h3⟩
  -- the squares on `kg`, `ab` are each three times that on the side: `kg` is `ab`
  have : Space.dist (v 4) (v 2) = Space.dist a b := by
    have h₁ := Space.dist_nonneg (v 4) (v 2)
    have h₂ := Space.dist_nonneg a b
    nlinarith
  linarith

end Elements.Book13
