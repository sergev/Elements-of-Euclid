import Elements.Book12.Prop11

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- Triangles `oab`, `pcd` on the centres of two circles with equal angles at the centres:
the chords are to one another as the radii [Props. 6.6, 6.4]. -/
theorem chord_ratio : ∀ (o a b p c d : Point) (AB CD : Line),
    distinctPointsOnLine a b AB ∧ ¬ o.onLine AB ∧ distinctPointsOnLine c d CD ∧
    ¬ p.onLine CD ∧ |(o─a)| = |(o─b)| ∧ |(p─c)| = |(p─d)| ∧ ∠ a:o:b = ∠ c:p:d →
    (a─b) ∶ (c─d) ∷ (o─a) ∶ (p─c) := by
  rintro o a b p c d AB CD ⟨hAB, ho, hCD, hp, e₁, e₂, hang⟩
  obtain ⟨OA, hOA⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨OB, hOB⟩ := line_from_points b o (by euclid_finish)
  obtain ⟨PC, hPC⟩ := line_from_points p c (by euclid_finish)
  obtain ⟨PD, hPD⟩ := line_from_points d p (by euclid_finish)
  have T₁ : formTriangle o a b OA AB OB := by euclid_finish
  have T₂ : formTriangle p c d PC CD PD := by euclid_finish
  have r : (a─o) ∶ (o─b) ∷ (c─p) ∶ (p─d) :=
    Proportional.of_equals (size_segment_pos.mpr (by euclid_finish))
      (size_segment_pos.mpr (by euclid_finish)) (by show |(a─o)| = |(o─b)|; euclid_finish)
      (by show |(c─p)| = |(p─d)|; euclid_finish)
  have E := Elements.Book6.proposition_6 o a b p c d OA AB OB PC CD PD ⟨T₁, T₂, hang, r⟩
  have S := Elements.Book6.proposition_4 o a b p c d OA AB OB PC CD PD ⟨T₁, T₂, E⟩
  exact S.2.1.inv.alt

/-- The radii of two circles are to one another as the diameters [Prop. 5.15]. -/
theorem radius_ratio : ∀ (o x b d p y f h : Point) (α β : Circle),
    o.isCentre α ∧ x.onCircle α ∧ b.onCircle α ∧ d.onCircle α ∧ between b o d ∧
    p.isCentre β ∧ y.onCircle β ∧ f.onCircle β ∧ h.onCircle β ∧ between f p h →
    (o─x) ∶ (p─y) ∷ (b─d) ∶ (f─h) := by
  rintro o x b d p y f h α β ⟨ho, hx, hb, hd, hbd, hp, hy, hf, hh, hfh⟩
  exact Proportional.of_double (size_segment_pos.mpr (by euclid_finish))
    (size_segment_pos.mpr (by euclid_finish))
    (by show |(b─d)| = |(o─x)| + |(o─x)|; euclid_finish)
    (by show |(f─h)| = |(p─y)| + |(p─y)|; euclid_finish)

/-- A triangle of space on two points of a plane and a point off it. -/
theorem tri_of_off {a b t : Space.Point} {π : Space.Plane} (ha : a.onPlane π)
    (hb : b.onPlane π) (hab : a ≠ b) (ht : ¬ t.onPlane π) :
    ∃ AB BT TA : Space.Line, Space.formTriangle a b t AB BT TA := by
  have hbt : b ≠ t := fun e => ht (e ▸ hb)
  have hta : t ≠ a := fun e => ht (e ▸ ha)
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  obtain ⟨BT, bBT, tBT⟩ := Space.line_from_points b t hbt
  obtain ⟨TA, tTA, aTA⟩ := Space.line_from_points t a hta
  have tAB : ¬ t.onLine AB := fun h => ht (Space.on_plane_of_in_plane t AB π
    ⟨h, Space.line_in_plane a b AB π ⟨hab, aAB, bAB, ha, hb⟩⟩)
  refine ⟨AB, BT, TA, aAB, bAB, hab, bBT, tBT, tTA, aTA, fun e => tAB (e ▸ tBT),
    fun e => ?_, fun e => tAB (e ▸ tTA)⟩
  exact tAB (Space.line_unique a b BT AB ⟨hab, e ▸ aTA, bBT, aAB, bAB⟩ ▸ tBT)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Prop. 6.6 in space, for the third sides: triangles `abc`, `def` with the angles at
`a`, `d` equal and the sides about them proportional have `bc` to `ef` as `ab` to `de`
[Prop. 6.4]. -/
theorem third_side_ratio : ∀ (a b c d e f : Space.Point)
    (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    Space.angle b a c = Space.angle e d f ∧ seg b a ∶ seg a c ∷ seg e d ∶ seg d f →
    seg b c ∶ seg e f ∷ seg a b ∶ seg d e := by
  rintro a b c d e f AB BC CA DE EF FD ⟨T, T', hang, r⟩
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  obtain ⟨ρ, hd, he, hf⟩ := Space.plane_from_points d e f
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  obtain ⟨c', oc⟩ := Space.pull_point c π hc
  obtain ⟨d', od⟩ := Space.pull_point d ρ hd
  obtain ⟨e', oe⟩ := Space.pull_point e ρ he
  obtain ⟨f', of'⟩ := Space.pull_point f ρ hf
  obtain ⟨AB', oAB⟩ := Space.pull_line AB π (by euclid_finish)
  obtain ⟨BC', oBC⟩ := Space.pull_line BC π (by euclid_finish)
  obtain ⟨CA', oCA⟩ := Space.pull_line CA π (by euclid_finish)
  obtain ⟨DE', oDE⟩ := Space.pull_line DE ρ (by euclid_finish)
  obtain ⟨EF', oEF⟩ := Space.pull_line EF ρ (by euclid_finish)
  obtain ⟨FD', oFD⟩ := Space.pull_line FD ρ (by euclid_finish)
  have T₁ : formTriangle a' b' c' AB' BC' CA' := by euclid_finish
  have T₂ : formTriangle d' e' f' DE' EF' FD' := by euclid_finish
  have r' : (b'─a') ∶ (a'─c') ∷ (e'─d') ∶ (d'─f') := Proportional.of_size r
    (Space.over_dist π b' a' b a ⟨ob, oa⟩) (Space.over_dist π a' c' a c ⟨oa, oc⟩)
    (Space.over_dist ρ e' d' e d ⟨oe, od⟩) (Space.over_dist ρ d' f' d f ⟨od, of'⟩)
  have hang' : ∠ b':a':c' = ∠ e':d':f' := by
    rw [← Space.over_angle π b' a' c' b a c ⟨ob, oa, oc⟩,
      ← Space.over_angle ρ e' d' f' e d f ⟨oe, od, of'⟩]
    exact hang
  have E := Elements.Book6.proposition_6 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
    ⟨T₁, T₂, hang', r'⟩
  have S := Elements.Book6.proposition_4 a' b' c' d' e' f' AB' BC' CA' DE' EF' FD'
    ⟨T₁, T₂, E⟩
  exact Proportional.of_size S.2.1.alt.symm
    (Space.over_dist π b' c' b c ⟨ob, oc⟩).symm
    (Space.over_dist ρ e' f' e f ⟨oe, of'⟩).symm
    (Space.over_dist π a' b' a b ⟨oa, ob⟩).symm
    (Space.over_dist ρ d' e' d e ⟨od, oe⟩).symm

section
variable {X Y Z W : Type} [Figure X Volume] [Figure Y Volume] [Figure Z Length]
  [Figure W Length]

/-- Inversely, for the cubed ratio. -/
theorem cubed_inv {p : X} {q : Y} {r : Z} {s : W} (h : CubedRatio' p q r s) :
    CubedRatio' q p s r := by
  obtain ⟨hp, hq, hr, hs, x, y, h₁, h₂, h₃⟩ := h
  exact ⟨hq, hp, hs, hr, y, x, Elements.Book5.proposition_7_corollary h₃,
    Elements.Book5.proposition_7_corollary h₂, Elements.Book5.proposition_7_corollary h₁⟩

/-- A solid to which `p` has the cubed ratio of `r : s`: three fourth proportionals, a
fact of the model. -/
theorem exists_cubed {p : X} {r : Z} {s : W} (hp : 0 < size p) (hr : 0 < size r)
    (hs : 0 < size s) : ∃ S : Volume, CubedRatio' p S r s := by
  obtain ⟨x, hx⟩ := Positive.fourth (mag r hr) (mag s hs) (mag p hp)
  obtain ⟨y, hy⟩ := Positive.fourth (mag r hr) (mag s hs) x
  obtain ⟨S, hS⟩ := Positive.fourth (mag r hr) (mag s hs) y
  exact ⟨S, hp, S.2, hr, hs, x, y, hx.symm, hy.symm, hS.symm⟩

end

section
variable {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point} {α β : Circle}
  {b d f h : Point}

set_option maxHeartbeats 1600000 in
/-- The pyramids of two similar cones on the polygons of `4 · 2ᵏ` sides in their bases
are similar, and so in the cubed ratio of the diameters of the bases [Prop. 12.8
corollary]. The sides of the polygons are as the radii [Prop. 6.6], and the straight
lines from the apexes to the angles of the polygons too, the axes being as the radii
and at right angles to them [Prop. 6.6]; so the triangles about the apexes are similar
[Prop. 6.5]. -/
theorem pyramids_cubed (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hb : b.onCircle α) (hd : d.onCircle α) (hbd : between b o' d) (hf : f.onCircle β)
    (hh : h.onCircle β) (hfh : between f p' h) (sim : SimilarCones t o b d t₁ o₁ f h)
    (k : ℕ) {u w : ℕ → Space.Point} (ou : ∀ i, π.over ((stages C₁.1 k).v i) (u i))
    (ow : ∀ i, ρ.over ((stages C₂.1 k).v i) (w i)) :
    CubedRatio' (pyramidOn t (gonN k) u) (pyramidOn t₁ (gonN k) w) (b─d) (f─h) := by
  obtain ⟨ho, oo, R₁⟩ := id C₁
  obtain ⟨hp, op, R₂⟩ := id C₂
  have G₁ := (stages C₁.1 k).gon
  have G₂ := (stages C₂.1 k).gon
  have hs := Gon.similar ho hp G₁ G₂
  have uπ := fun i => Space.over_on_plane π _ _ (ou i)
  have wρ := fun i => Space.over_on_plane ρ _ _ (ow i)
  -- the radii, the sides and the axes are as the diameters
  have rad : ∀ i, seg o (u i) ∶ seg o₁ (w i) ∷ (b─d) ∶ (f─h) := fun i =>
    Proportional.of_size (radius_ratio o' _ b d p' _ f h α β
      ⟨ho, G₁.2.2.1 i, hb, hd, hbd, hp, G₂.2.2.1 i, hf, hh, hfh⟩)
      (Space.over_dist π _ _ _ _ ⟨oo, ou i⟩).symm
      (Space.over_dist ρ _ _ _ _ ⟨op, ow i⟩).symm rfl rfl
  have side : ∀ i, seg (u i) (u (i + 1)) ∶ seg (w i) (w (i + 1)) ∷ (b─d) ∶ (f─h) := by
    intro i
    have c := chord_ratio o' _ _ p' _ _ _ _ ⟨G₁.2.2.2.1 i,
      not_on_of_sameSide _ _ _ (G₁.2.2.2.2.1 i 0 (by omega)), G₂.2.2.2.1 i,
      not_on_of_sameSide _ _ _ (G₂.2.2.2.2.1 i 0 (by omega)),
      by have := G₁.2.2.1 i; have := G₁.2.2.1 (i + 1); euclid_finish,
      by have := G₂.2.2.1 i; have := G₂.2.2.1 (i + 1); euclid_finish,
      (G₁.2.2.2.2.2 i).trans (G₂.2.2.2.2.2 i).symm⟩
    exact Proportional.of_size (c.trans (radius_ratio o' _ b d p' _ f h α β
      ⟨ho, G₁.2.2.1 i, hb, hd, hbd, hp, G₂.2.2.1 i, hf, hh, hfh⟩))
      (Space.over_dist π _ _ _ _ ⟨ou i, ou (i + 1)⟩).symm
      (Space.over_dist ρ _ _ _ _ ⟨ow i, ow (i + 1)⟩).symm rfl rfl
  have axis : seg t o ∶ seg t₁ o₁ ∷ (b─d) ∶ (f─h) := Proportional.alt sim
  have hou : ∀ i, o ≠ u i := fun i e => by
    have := Space.over_inj π o' _ (u i) ⟨e ▸ oo, ou i⟩
    have := G₁.2.2.1 i
    euclid_finish
  have how : ∀ i, o₁ ≠ w i := fun i e => by
    have := Space.over_inj ρ p' _ (w i) ⟨e ▸ op, ow i⟩
    have := G₂.2.2.1 i
    euclid_finish
  -- the straight lines from the apexes to the angles of the polygons
  have slant : ∀ i, seg (u i) t ∶ seg (w i) t₁ ∷ (b─d) ∶ (f─h) := by
    intro i
    obtain ⟨OU, UT, TO, T⟩ := tri_of_off R₁.1 (uπ i) (hou i) R₁.2.1
    obtain ⟨OW, WT, TO', T'⟩ := tri_of_off R₂.1 (wρ i) (how i) R₂.2.1
    have a₁ := R₁.2.2 (u i) (uπ i) (Ne.symm (hou i))
    have a₂ := R₂.2.2 (w i) (wρ i) (Ne.symm (how i))
    have hto : t ≠ o := fun e => R₁.2.1 (e ▸ R₁.1)
    have hto' : t₁ ≠ o₁ := fun e => R₂.2.1 (e ▸ R₂.1)
    have r : seg (u i) o ∶ seg o t ∷ seg (w i) o₁ ∶ seg o₁ t₁ :=
      Proportional.of_size ((rad i).trans axis.symm).alt (Space.dist_symm _ _)
        (Space.dist_symm _ _) (Space.dist_symm _ _) (Space.dist_symm _ _)
    have := third_side_ratio o (u i) t o₁ (w i) t₁ OU UT TO OW WT TO' ⟨T, T', by
      rw [Space.angle_symm (u i) o t ⟨Ne.symm (hou i), hto⟩,
        Space.angle_symm (w i) o₁ t₁ ⟨Ne.symm (how i), hto'⟩, a₁, a₂], r⟩
    exact this.trans (rad i)
  have slant' : ∀ i, seg t (u i) ∶ seg t₁ (w i) ∷ (b─d) ∶ (f─h) := fun i =>
    Proportional.of_size (slant i) (Space.dist_symm _ _) (Space.dist_symm _ _) rfl rfl
  -- the triangles about the apexes are similar
  have face : ∀ i, SimilarTri (u i) (u (i + 1)) t (w i) (w (i + 1)) t₁ := by
    intro i
    have n₁ : u i ≠ u (i + 1) := fun e =>
      (G₁.2.2.2.1 i).2.2 (Space.over_inj π _ _ (u (i + 1)) ⟨e ▸ ou i, ou (i + 1)⟩)
    have n₂ : w i ≠ w (i + 1) := fun e =>
      (G₂.2.2.2.1 i).2.2 (Space.over_inj ρ _ _ (w (i + 1)) ⟨e ▸ ow i, ow (i + 1)⟩)
    obtain ⟨A, B, C, T⟩ := tri_of_off (uπ i) (uπ (i + 1)) n₁ R₁.2.1
    obtain ⟨A', B', C', T'⟩ := tri_of_off (wρ i) (wρ (i + 1)) n₂ R₂.2.1
    exact similarTri_of_ratio T T' (side i) (slant (i + 1)) (slant' i)
  have cube := proposition_8_corollary (gonN k) u w _ _ _ _ t t₁ π ρ
    ⟨⟨(Gon.inscribed G₁).1, ou⟩, ⟨(Gon.inscribed G₂).1, ow⟩, R₁.2.1, R₂.2.1, hs, face⟩
  exact cubed_of_same cube (side 0)

/--
The first half of 12.12: the cone on `α` has not to a solid `S` less than the cone on `β`
the cubed ratio of `bd` to `fh`. For if so, let pyramids be set up in the cone on `β`
until the segments of the cone left are less than its excess over `S` [Prop. 10.1,
`exhaust_cone`]: the pyramid is greater than `S`. The pyramid on the similar polygon in
`α` has to it the cubed ratio of `bd` to `fh` (`pyramids_cubed`), so as the cone on `α`
is to `S`, so pyramid to pyramid; and the pyramid in the cone on `α` is greater than the
cone [Prop. 5.14]: but it is less.
-/
theorem proposition_12_less (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hb : b.onCircle α) (hd : d.onCircle α) (hbd : between b o' d) (hf : f.onCircle β)
    (hh : h.onCircle β) (hfh : between f p' h) (sim : SimilarCones t o b d t₁ o₁ f h)
    (S : Volume) (hS : CubedRatio' (cone t π α) S (b─d) (f─h)) :
    ¬ size S < size (cone t₁ ρ β) := by
  intro hlt
  obtain ⟨k, hk⟩ := exhaust_cone C₂ (size (cone t₁ ρ β) - size S) (sub_pos.mpr hlt)
  obtain ⟨u, ou⟩ := exists_lift π (stages C₁.1 k).v
  obtain ⟨w, ow⟩ := exists_lift ρ (stages C₂.1 k).v
  have h₁ : size S < size (pyramidOn t₁ (gonN k) w) := by
    have := hk w ow
    have : volumeOf (cone t₁ ρ β) = size (cone t₁ ρ β) := rfl
    linarith
  have P := pyramids_cubed C₁ C₂ hb hd hbd hf hh hfh sim k ou ow
  have h₂ : pyramidOn t (gonN k) u ∶ pyramidOn t₁ (gonN k) w ∷ cone t π α ∶ S :=
    CubedRatio'.same P hS (Proportional.refl hS.2.2.1 hS.2.2.2.1)
  have h₃ := h₂.lt_first h₁
  exact absurd (cone_stage C₁ k u ou) (not_lt.mpr h₃.le)

end

/--
Similar cones and cylinders are to one another in the cubed ratio of the diameters of
their bases. The cones have the apexes `t`, `t₁`, the cylinders the axes `to`, `t₁o₁`, on
the circles `α`, `β` with the diameters `bd`, `fh`; they are similar: as axis to diameter,
so axis to diameter (Def. 11.24). Let the cone on `α` have to a solid `S` the cubed ratio
of `bd` to `fh` (fourth proportionals, a fact of the model). `S` is not less than the cone
on `β` (`proposition_12_less`). Nor greater: for then, inversely, `S` has to the cone on
`α` the cubed ratio of `fh` to `bd`, and as `S` is to the cone on `α`, so is the cone on
`β` to a solid `T` less than the cone on `α` [Prop. 5.14]; so the cone on `β` has to `T`
the cubed ratio of `fh` to `bd`, which was shown impossible. So `S` is equal to the cone
on `β`. And the cylinders are three of the cones [Props. 12.10, 5.15].
-/
theorem proposition_12 : ∀ (t o t₁ o₁ : Space.Point) (π ρ : Space.Plane)
    (o' p' b d f h : Point) (α β : Circle),
    Cone t o π o' α ∧ Cone t₁ o₁ ρ p' β ∧ b.onCircle α ∧ d.onCircle α ∧ between b o' d ∧
    f.onCircle β ∧ h.onCircle β ∧ between f p' h ∧ SimilarCones t o b d t₁ o₁ f h →
    CubedRatio' (cone t π α) (cone t₁ ρ β) (b─d) (f─h) ∧
    CubedRatio' (cylinder t o π α) (cylinder t₁ o₁ ρ β) (b─d) (f─h) := by
  rintro t o t₁ o₁ π ρ o' p' b d f h α β ⟨C₁, C₂, hb, hd, hbd, hf, hh, hfh, sim⟩
  -- the cones are magnitudes: the pyramids on the squares in them are
  obtain ⟨u, ou⟩ := exists_lift π (stages C₁.1 0).v
  obtain ⟨w, ow⟩ := exists_lift ρ (stages C₂.1 0).v
  obtain ⟨hp₁, hp₂, hr, hs, -⟩ := pyramids_cubed C₁ C₂ hb hd hbd hf hh hfh sim 0 ou ow
  have hc₁ : 0 < size (cone t π α) := lt_trans hp₁ (cone_stage C₁ 0 u ou)
  have hc₂ : 0 < size (cone t₁ ρ β) := lt_trans hp₂ (cone_stage C₂ 0 w ow)
  obtain ⟨S, hS⟩ := exists_cubed (p := cone t π α) (r := (b─d)) (s := (f─h)) hc₁ hr hs
  have cones : CubedRatio' (cone t π α) (cone t₁ ρ β) (b─d) (f─h) := by
    rcases lt_trichotomy (size S) (size (cone t₁ ρ β)) with hlt | heq | hgt
    · exact absurd hlt (proposition_12_less C₁ C₂ hb hd hbd hf hh hfh sim S hS)
    · exact cubed_congr hS
        (Proportional.of_size (Proportional.refl hc₁ S.2) rfl rfl rfl heq)
    · -- inversely, and as `S` to the cone on `α`, so the cone on `β` to `T`
      obtain ⟨T, hT⟩ := volume_fourth S (mag (cone t π α) hc₁) (mag (cone t₁ ρ β) hc₂)
      have hT' : S ∶ cone t π α ∷ cone t₁ ρ β ∶ T := ⟨S.2, hc₁, hc₂, T.2, hT⟩
      have hTlt : size T < size (cone t π α) :=
        (Elements.Book5.proposition_14 hT).1 (show mag (cone t₁ ρ β) hc₂ < S from hgt)
      have sim' : SimilarCones t₁ o₁ f h t o b d := Proportional.symm sim
      exact absurd hTlt (proposition_12_less C₂ C₁ hf hh hfh hb hd hbd sim' T
        (cubed_congr (cubed_inv hS) hT'))
  refine ⟨cones, cubed_congr cones (Proportional.of_triple hc₁ hc₂ ?_ ?_)⟩
  · exact proposition_10 t o π o' α C₁
  · exact proposition_10 t₁ o₁ ρ p' β C₂

end Elements.Book12
