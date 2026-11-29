import Elements.Book12.Globe

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The faces of the hemisphere of `P`, then of `P'`: `4 n` columns of `2 n - 1` faces. -/
def globeFace (n : ℕ) (g : ℕ → ℕ → Space.Point) (g' : ℕ → ℕ → Space.Point) (t : ℕ) :
    Space.Point :=
  if t < 4 * n * (2 * n - 1) then g (t / (2 * n - 1)) (t % (2 * n - 1))
  else g' ((t - 4 * n * (2 * n - 1)) / (2 * n - 1)) ((t - 4 * n * (2 * n - 1)) % (2 * n
      - 1))

/-- The polyhedron of 12.17 about `o`: the pyramids on the faces of the two hemispheres.
    -/
def globe (n : ℕ) (K : ℕ → Space.Point) (P P' : Space.Point) (S S' : ℕ → ℕ → Space.Point)
    (o : Space.Point) : Polyhedron where
  o := o
  m := 2 * (4 * n * (2 * n - 1)) - 1
  a := globeFace n (faceA n K P S) (faceA n K P' S')
  b := globeFace n (faceB n K P S) (faceB n K P' S')
  c := globeFace n (faceC n K P S) (faceC n K P' S')

theorem globe_size (n : ℕ) (hn : 1 ≤ n) (K : ℕ → Space.Point) (P P' : Space.Point)
    (S S' : ℕ → ℕ → Space.Point) (o : Space.Point) :
    size (globe n K P P' S S' o) =
      sumTo (fun c => colVol n K P S o c) (4 * n) +
        sumTo (fun c => colVol n K P' S' o c) (4 * n) := by
  set Fc := 2 * n - 1 with hFc
  have hF : 1 ≤ Fc := by omega
  show (globe n K P P' S S' o).sum ((globe n K P P' S S' o).m + 1) = _
  rw [Polyhedron.sum_eq]
  have hm : (globe n K P P' S S' o).m + 1 = 4 * n * Fc + 4 * n * Fc := by
    show 2 * (4 * n * Fc) - 1 + 1 = _
    have : 0 < 4 * n * Fc := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
    omega
  rw [hm, sumTo_split]
  congr 1
  · rw [sumTo_congr (g := fun t => Space.volume (faceA n K P S (t / Fc) (t % Fc))
        (faceB n K P S (t / Fc) (t % Fc)) (faceC n K P S (t / Fc) (t % Fc)) o)
        (fun t ht => by simp [globe, globeFace, ← hFc, ht]),
      sumTo_mul]
    apply sumTo_congr
    intro c _
    rw [colVol_eq n hn]
    apply sumTo_congr
    intro u hu
    have e₁ : (c * Fc + u) / Fc = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu,
          zero_add]
    have e₂ : (c * Fc + u) % Fc = u := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
    simp only [e₁, e₂]
  · rw [sumTo_congr (g := fun t => Space.volume (faceA n K P' S' (t / Fc) (t % Fc))
        (faceB n K P' S' (t / Fc) (t % Fc)) (faceC n K P' S' (t / Fc) (t % Fc)) o)
        (fun t ht => by simp [globe, globeFace, ← hFc]),
      sumTo_mul]
    apply sumTo_congr
    intro c _
    rw [colVol_eq n hn]
    apply sumTo_congr
    intro u hu
    have e₁ : (c * Fc + u) / Fc = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu,
          zero_add]
    have e₂ : (c * Fc + u) % Fc = u := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
    simp only [e₁, e₂]

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P : Space.Point}
  {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- The angles of the faces are on the sphere. -/
theorem face_radius (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|) (c u : ℕ)
    (hu : u < 2 * 2 ^ k - 1) :
    Space.dist o (faceA (2 ^ k) K P S c u) = |(o'─v 0)| ∧
      Space.dist o (faceB (2 ^ k) K P S c u) = |(o'─v 0)| ∧
      Space.dist o (faceC (2 ^ k) K P S c u) = |(o'─v 0)| := by
  have rad : ∀ j' i, i ≤ 2 ^ k → Space.dist o (merid (2 ^ k) K P S j' i) = |(o'─v 0)| :=
      by
    intro j' i h
    rw [merid_radius E T RP hP j' i h]
    have := E.G.2.2.1 (j' + i); have := E.G.2.2.1 0; have := E.ho; euclid_finish
  simp only [faceA, faceB, faceC]
  split_ifs <;> exact ⟨rad _ _ (by omega), rad _ _ (by omega), rad _ _ (by omega)⟩

end

/--
There being two spheres about the same center, to inscribe a polyhedral solid in the
greater sphere, not touching the lesser sphere on its surface. The spheres are about `o`,
the greater through `b`, the lesser through `g`. Let them be cut by a plane `π` through
the centre [Def. 11.14]: in the greater circle a polygon of `4 · 2ᵏ` equal sides is
inscribed, not touching the lesser [Prop. 12.16]; the perpendicular to `π` at the centre
meets the sphere at the poles `P`, `P'` [Prop. 11.12]. The points of the polygon turned
up about the radii (`Turned`), as on the semicircles through the poles, make the
meridians, and between two meridians and two latitudes a face, in one plane
[Props. 6.2, 11.6, 1.33, 11.9, 11.7]. The perpendicular from the centre to the plane of
a face falls on the centre of the circle through its angles [Props. 11.11, 1.47], and the
square on the side of the polygon is greater than double the square on its radius: its
sides on the meridians are equal to the side of the polygon and greater than the others
(`trapezoid_circle`; Euclid shows this for `KBPS`, the rest "similarly"). So the
perpendicular is greater than the distance of the foot of the side from the centre, and
than the radius of the lesser sphere [Props. 12.16, 1.47]: the polyhedron does not touch
it. And the lesser sphere is enclosed by the polyhedron, which is enclosed by the greater
sphere (`hemisphere_cells`).
-/
theorem proposition_17 : ∀ (o b g : Space.Point), g ≠ o ∧ Space.dist o g < Space.dist o
    b →
    ∃ Q : Polyhedron, Q.o = o ∧ Q.InscribedIn (Space.dist o b) ∧
      Q.Clear (Space.dist o g) ∧ size (sphere o (Space.dist o g)) ≤ size Q ∧
      size Q < size (sphere o (Space.dist o b)) := by
  rintro o b g ⟨hgo, hlt⟩
  have hob : o ≠ b := fun e => by
    rw [← e, Space.dist_self] at hlt; linarith [Space.dist_nonneg o g]
  -- the plane through the centre, and the circles of the two spheres in it
  obtain ⟨π, oπ, bπ, gπ⟩ := Space.plane_from_points o b g
  obtain ⟨o', oo⟩ := Space.pull_point o π oπ
  obtain ⟨b', ob⟩ := Space.pull_point b π bπ
  obtain ⟨g', og⟩ := Space.pull_point g π gπ
  have db := Space.over_dist π o' b' o b ⟨oo, ob⟩
  have dg := Space.over_dist π o' g' o g ⟨oo, og⟩
  have hob' : o' ≠ b' := fun e => hob (Space.over_unique π o' o b ⟨oo, e ▸ ob⟩)
  have hog' : o' ≠ g' := fun e => hgo (Space.over_unique π o' o g ⟨oo, e ▸ og⟩).symm
  obtain ⟨α, hα⟩ := circle_from_points o' b' hob'
  obtain ⟨β, hβ⟩ := circle_from_points o' g' hog'
  -- the polygon in the greater circle not touching the lesser [Prop. 12.16]
  obtain ⟨k, v, L, hθ, G, H⟩ := proposition_16' o' g' b' α β
    ⟨hα.1, hβ.1, hβ.2, hα.2, by rw [← db, ← dg]; exact hlt⟩
  obtain ⟨K, oK⟩ := exists_lift π v
  have E : Equator π o o' α k v L K := ⟨hα.1, oo, G, oK, hθ⟩
  have h2 := two_le E
  have hr : |(o'─v 0)| = Space.dist o b := by
    rw [db]; have := G.2.2.1 0; have := hα; euclid_finish
  -- the poles [Prop. 11.12]
  obtain ⟨z, hz⟩ := Space.point_off_plane π
  obtain ⟨z', hz', hzz⟩ := Space.point_opposite z π hz
  obtain ⟨P, RP, sP, dP⟩ := raise oπ hz hob
  obtain ⟨P', RP', sP', dP'⟩ := raise oπ hz' hob
  have hP : Space.dist P o = |(o'─v 0)| := by rw [dP, hr]
  have hP' : Space.dist P' o = |(o'─v 0)| := by rw [dP', hr]
  have opp : ¬ P.sameSide P' π := fun h => hzz (Space.same_side_trans z P z' π
    ⟨Space.same_side_symm _ _ π sP, Space.same_side_trans P P' z' π ⟨h, sP'⟩⟩)
  obtain ⟨f, F, S, T, hS⟩ := E.exists_turned_periodic P RP.2.1
  obtain ⟨f', F', S', T', hS'⟩ := E.exists_turned_periodic P' RP'.2.1
  obtain ⟨Mp, hMp, DM⟩ := meridian_planes E
  -- the lesser sphere is clear of the planes of the faces
  set s := Space.dist o g with hs_def
  have hs₀ : 0 < s := dist_pos (Ne.symm hgo)
  have hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2 := by
    obtain ⟨M, hoM, hfM, -, -, r⟩ := foot_angle E T 0 1 le_rfl (by omega)
    obtain ⟨hb, -⟩ := T 0 1 le_rfl (by omega)
    have hv0M : (v 0).onLine M := by
      have := hα.1
      have hfo : f 0 1 ≠ o' := by euclid_finish
      euclid_finish
    have := H 0 (f 0 1) M hoM hv0M hfM (by have := hα.1; euclid_finish) r
    exact side_square E T hs₀.le (by rw [dg]; exact this)
  have U := hemisphere_cells E T RP hP hS hMp DM hs₀ hs
  have D := hemisphere_cells E T' RP' hP' hS' hMp DM hs₀ hs
  have hFc : 0 < 2 * 2 ^ k - 1 := by omega
  have cut : ∀ X : Set Space.Point, SBounded X →
      volumeOf X = volumeOf (X ∩ halfSpace π P) + volumeOf (X ∩ halfSpace π P') :=
    fun X hX => volume_cut X π P P' hX RP.2.1 RP'.2.1 opp
  have hsize := globe_size (2 ^ k) (by omega) K P P' S S' o
  refine ⟨globe (2 ^ k) K P P' S S' o, rfl, fun t _ => ?_, fun t _ σ' ha hb hc p hp => ?_,
    ?_, ?_⟩
  · show Space.dist o (globeFace _ _ _ t) = _ ∧ Space.dist o (globeFace _ _ _ t) = _ ∧
      Space.dist o (globeFace _ _ _ t) = _
    simp only [globeFace]
    split_ifs
    · obtain ⟨h₁, h₂, h₃⟩ := face_radius E T RP hP _ _ (Nat.mod_lt _ hFc)
      rw [hr] at h₁ h₂ h₃; exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := face_radius E T' RP' hP' _ _ (Nat.mod_lt _ hFc)
      rw [hr] at h₁ h₂ h₃; exact ⟨h₁, h₂, h₃⟩
  · change (globeFace _ _ _ t).onPlane σ' at ha
    change (globeFace _ _ _ t).onPlane σ' at hb
    change (globeFace _ _ _ t).onPlane σ' at hc
    show s < _
    simp only [globeFace] at ha hb hc
    split_ifs at ha hb hc
    · exact face_clear_col E T RP hP DM _ _ (Nat.mod_lt _ hFc) hs₀.le hs σ' ha hb hc p hp
    · exact face_clear_col E T' RP' hP' DM _ _ (Nat.mod_lt _ hFc) hs₀.le hs σ' ha hb hc
        p hp
  · show volumeOf (sphere o s) ≤ _
    rw [hsize, cut _ (sbounded_sphere o s)]
    exact add_le_add U.1 D.1
  · show _ < volumeOf (sphere o (Space.dist o b))
    rw [hsize, cut _ (sbounded_sphere o _), ← hr]
    exact add_lt_add U.2 D.2

end Elements.Book12
