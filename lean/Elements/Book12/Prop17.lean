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

/-- The equator of 12.17: a plane through the centre, and in the greater circle the
polygon of 12.16, the square on the radius of the lesser sphere less than that on the
radius of the greater by more than half that on the side. -/
theorem equator_clear (o b g : Space.Point) (hgo : g ≠ o)
    (hlt : Space.dist o g < Space.dist o b) :
    ∃ (π : Space.Plane) (o' : Point) (α : Circle) (k : ℕ) (v : ℕ → Point) (L : ℕ → Line)
      (K : ℕ → Space.Point), Equator π o o' α k v L K ∧ |(o'─v 0)| = Space.dist o b ∧
      Space.dist o g * Space.dist o g <
        |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2 := by
  have hob : o ≠ b := fun e => by
    rw [← e, Space.dist_self] at hlt; linarith [Space.dist_nonneg o g]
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
  have hr : |(o'─v 0)| = Space.dist o b := by
    rw [db]; have := G.2.2.1 0; have := hα; euclid_finish
  refine ⟨π, o', α, k, v, L, K, E, hr, ?_⟩
  obtain ⟨z, hz⟩ := Space.point_off_plane π
  obtain ⟨f, F, S, T⟩ := E.exists_turned z hz
  obtain ⟨M, hoM, hfM, -, -, r⟩ := foot_angle E T 0 1 le_rfl (by have := two_le E; omega)
  obtain ⟨hb, -⟩ := T 0 1 le_rfl (by have := two_le E; omega)
  have hv0M : (v 0).onLine M := by
    have := hα.1
    have hfo : f 0 1 ≠ o' := by euclid_finish
    euclid_finish
  have := H 0 (f 0 1) M hoM hv0M hfM (by have := hα.1; euclid_finish) r
  exact side_square E T (Space.dist_nonneg o g) (by rw [dg]; exact this)

/-- The polyhedron of 12.17 built on the equator: the poles `P`, `P'` on opposite sides
of `π`, at the radius from the centre, and the points of the equator turned up towards
each, the same after a whole turn. -/
structure Build (π : Space.Plane) (o : Space.Point) (o' : Point) (α : Circle) (k : ℕ)
    (v : ℕ → Point) (L : ℕ → Line) (K : ℕ → Space.Point) (P P' : Space.Point)
    (f f' : ℕ → ℕ → Point) (F S F' S' : ℕ → ℕ → Space.Point) : Prop where
  E : Equator π o o' α k v L K
  T : Turned π o' v P (2 ^ k) f F S
  T' : Turned π o' v P' (2 ^ k) f' F' S'
  RP : RightToPlane P o π
  RP' : RightToPlane P' o π
  hP : Space.dist P o = |(o'─v 0)|
  hP' : Space.dist P' o = |(o'─v 0)|
  opp : ¬ P.sameSide P' π
  hS : ∀ j i, S (j + (gonN k + 3)) i = S j i
  hS' : ∀ j i, S' (j + (gonN k + 3)) i = S' j i

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point}

/-- The poles [Prop. 11.12], and the points turned up towards them. -/
theorem Equator.exists_build (E : Equator π o o' α k v L K) :
    ∃ (P P' : Space.Point) (f f' : ℕ → ℕ → Point) (F S F' S' : ℕ → ℕ → Space.Point),
      Build π o o' α k v L K P P' f f' F S F' S' := by
  have := E.ho
  have := E.G.2.2.1 0
  have hK : o ≠ K 0 := fun e =>
    (show o' ≠ v 0 by euclid_finish) (Space.over_inj π o' (v 0) o ⟨E.oo, e ▸ E.oK 0⟩)
  have oπ := Space.over_on_plane π o' o E.oo
  have hr : Space.dist o (K 0) = |(o'─v 0)| := Space.over_dist π o' (v 0) o (K 0)
    ⟨E.oo, E.oK 0⟩
  obtain ⟨z, hz⟩ := Space.point_off_plane π
  obtain ⟨z', hz', hzz⟩ := Space.point_opposite z π hz
  obtain ⟨P, RP, sP, dP⟩ := raise oπ hz hK
  obtain ⟨P', RP', sP', dP'⟩ := raise oπ hz' hK
  have opp : ¬ P.sameSide P' π := fun h => hzz (Space.same_side_trans z P z' π
    ⟨Space.same_side_symm _ _ π sP, Space.same_side_trans P P' z' π ⟨h, sP'⟩⟩)
  obtain ⟨f, F, S, T, hS⟩ := E.exists_turned_periodic P RP.2.1
  obtain ⟨f', F', S', T', hS'⟩ := E.exists_turned_periodic P' RP'.2.1
  exact ⟨P, P', f, f', F, S, F', S', E, T, T', RP, RP', by rw [dP, hr], by rw [dP', hr],
    opp, hS, hS'⟩

end

section
variable {π : Space.Plane} {o : Space.Point} {o' : Point} {α : Circle} {k : ℕ}
  {v : ℕ → Point} {L : ℕ → Line} {K : ℕ → Space.Point} {P P' : Space.Point}
  {f f' : ℕ → ℕ → Point} {F S F' S' : ℕ → ℕ → Space.Point}

/-- The polyhedron is inscribed in the sphere, and clear of a lesser sphere about the
same centre whose radius `s` has its square less than that of the sphere by more than
half that of the side of the equator: and the lesser sphere is not greater than it, the
greater sphere greater. -/
theorem Build.props (B : Build π o o' α k v L K P P' f f' F S F' S') {s : ℝ}
    (hs₀ : 0 < s)
    (hs : s * s < |(o'─v 0)| * |(o'─v 0)| - |(v 0─v 1)| * |(v 0─v 1)| / 2) :
    (globe (2 ^ k) K P P' S S' o).InscribedIn |(o'─v 0)| ∧
      (globe (2 ^ k) K P P' S S' o).Clear s ∧
      size (sphere o s) ≤ size (globe (2 ^ k) K P P' S S' o) ∧
      size (globe (2 ^ k) K P P' S S' o) < size (sphere o |(o'─v 0)|) := by
  have E := B.E
  have h2 := two_le E
  obtain ⟨Mp, hMp, DM⟩ := meridian_planes E
  have U := hemisphere_cells E B.T B.RP B.hP B.hS hMp DM hs₀ hs
  have D := hemisphere_cells E B.T' B.RP' B.hP' B.hS' hMp DM hs₀ hs
  have hFc : 0 < 2 * 2 ^ k - 1 := by omega
  have cut : ∀ X : Set Space.Point, SBounded X →
      volumeOf X = volumeOf (X ∩ halfSpace π P) + volumeOf (X ∩ halfSpace π P') :=
    fun X hX => volume_cut X π P P' hX B.RP.2.1 B.RP'.2.1 B.opp
  have hsize := globe_size (2 ^ k) (by omega) K P P' S S' o
  refine ⟨fun t _ => ?_, fun t _ σ' ha hb hc p hp => ?_, ?_, ?_⟩
  · show Space.dist o (globeFace _ _ _ t) = _ ∧ Space.dist o (globeFace _ _ _ t) = _ ∧
      Space.dist o (globeFace _ _ _ t) = _
    simp only [globeFace]
    split_ifs
    · exact face_radius E B.T B.RP B.hP _ _ (Nat.mod_lt _ hFc)
    · exact face_radius E B.T' B.RP' B.hP' _ _ (Nat.mod_lt _ hFc)
  · change (globeFace _ _ _ t).onPlane σ' at ha
    change (globeFace _ _ _ t).onPlane σ' at hb
    change (globeFace _ _ _ t).onPlane σ' at hc
    show s < _
    simp only [globeFace] at ha hb hc
    split_ifs at ha hb hc
    · exact face_clear_col E B.T B.RP B.hP DM _ _ (Nat.mod_lt _ hFc) hs₀.le hs σ' ha hb hc
        p hp
    · exact face_clear_col E B.T' B.RP' B.hP' DM _ _ (Nat.mod_lt _ hFc) hs₀.le hs σ' ha hb
        hc p hp
  · show volumeOf (sphere o s) ≤ _
    rw [hsize, cut _ (sbounded_sphere o s)]
    exact add_le_add U.1 D.1
  · show _ < volumeOf (sphere o |(o'─v 0)|)
    rw [hsize, cut _ (sbounded_sphere o _)]
    exact add_lt_add U.2 D.2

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
sphere (`hemisphere_cells`). Missed by Euclid: the other faces, whose sides on the
latitudes are not those of `KBPS`, by the two equal sides being greater than the others;
and the enclosing, which he takes from the figure.
-/
theorem proposition_17 : ∀ (o b g : Space.Point), g ≠ o ∧ Space.dist o g < Space.dist o
    b →
    ∃ Q : Polyhedron, Q.o = o ∧ Q.InscribedIn (Space.dist o b) ∧
      Q.Clear (Space.dist o g) ∧ size (sphere o (Space.dist o g)) ≤ size Q ∧
      size Q < size (sphere o (Space.dist o b)) := by
  rintro o b g ⟨hgo, hlt⟩
  obtain ⟨π, o', α, k, v, L, K, E, hr, hs⟩ := equator_clear o b g hgo hlt
  obtain ⟨P, P', f, f', F, S, F', S', B⟩ := E.exists_build
  obtain ⟨I, C, h₁, h₂⟩ := B.props (dist_pos (Ne.symm hgo)) hs
  rw [hr] at I h₂
  exact ⟨_, rfl, I, C, h₁, h₂⟩

section
variable {X Y Z W : Type} [Figure X Length] [Figure Y Length] [Figure Z Length]
  [Figure W Length]

/-- Lines proportional: the rectangle of the extremes is that of the means. A fact of the
model (between two unequal ratios of reals falls a ratio of numbers). -/
theorem Proportional.mul_eq {p : X} {q : Y} {r : Z} {s : W} (h : p ∶ q ∷ r ∶ s) :
    size p * size s = size q * size r := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  have lt_iff : ∀ {A B : Type} [Figure A Length] [Figure B Length] {a : A} {b : B}
      (ha : 0 < size a) (hb : 0 < size b) (m n : ℕ+),
      m • mag a ha < n • mag b hb ↔ (m : ℝ) * size a < n * size b := by
    intro A B _ _ a b ha hb m n
    have e₁ : (m • mag a ha).val = m * size a := Positive.mult_val m (mag a ha)
    have e₂ : (n • mag b hb).val = n * size b := Positive.mult_val n (mag b hb)
    constructor
    · intro h
      have : (m • mag a ha).val < (n • mag b hb).val := h
      linarith
    · intro h
      show (m • mag a ha).val < (n • mag b hb).val
      linarith
  have btwn : ∀ {x y : ℝ}, 0 < x → x < y →
      ∃ m n : ℕ+, (m : ℝ) * x < n ∧ (n : ℝ) < m * y := by
    intro x y hx hxy
    obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn hxy
    have ht : 0 < t := by exact_mod_cast hx.trans ht₁
    have hnum : 0 < t.num := Rat.num_pos.mpr ht
    have hd : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
    have ht' : (t : ℝ) = t.num / t.den := by exact_mod_cast (Rat.num_div_den t).symm
    have hn : ((t.num.toNat : ℕ) : ℝ) = t.num := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [ht', lt_div_iff₀ hd] at ht₁
    rw [ht', div_lt_iff₀ hd] at ht₂
    refine ⟨⟨t.den, t.den_pos⟩, ⟨t.num.toNat, by omega⟩, ?_, ?_⟩ <;>
      simp only [PNat.mk_coe, hn] <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨m, n, h₁, h₂⟩ := btwn (x := size p / size q) (y := size r / size s)
      (div_pos hp hq) (by rw [div_lt_div_iff₀ hq hs]; linarith)
    rw [mul_div_assoc', div_lt_iff₀ hq] at h₁
    rw [mul_div_assoc', lt_div_iff₀ hs] at h₂
    have := (H.lt m n).mp ((lt_iff hp hq m n).mpr (by linarith))
    rw [lt_iff hr hs] at this
    linarith
  · obtain ⟨m, n, h₁, h₂⟩ := btwn (x := size r / size s) (y := size p / size q)
      (div_pos hr hs) (by rw [div_lt_div_iff₀ hs hq]; linarith)
    rw [mul_div_assoc', div_lt_iff₀ hs] at h₁
    rw [mul_div_assoc', lt_div_iff₀ hq] at h₂
    have := (H.lt m n).mpr ((lt_iff hr hs m n).mpr (by linarith))
    rw [lt_iff hp hq] at this
    linarith

/-- Conversely, lines the rectangle of whose extremes is that of the means are
proportional. A fact of the model. -/
theorem Proportional.of_mul_eq {p : X} {q : Y} {r : Z} {s : W} (hp : 0 < size p)
    (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s)
    (h : size p * size s = size q * size r) : p ∶ q ∷ r ∶ s :=
  ⟨hp, hq, hr, hs, Positive.proportion_of_mul_eq h⟩

end

/-- Triangles with equal angles at `o`, `o₁`, the sides about them as `c` to `c₁`: so is
the third side [Props. 6.6, 6.4]. -/
theorem sas_scale : ∀ (o a b o₁ a₁ b₁ : Point) (N N₁ : Line) (c c₁ : ℝ),
    o.onLine N ∧ a.onLine N ∧ o ≠ a ∧ ¬ b.onLine N ∧ o₁.onLine N₁ ∧ a₁.onLine N₁ ∧
    o₁ ≠ a₁ ∧ ¬ b₁.onLine N₁ ∧ 0 < c ∧ 0 < c₁ ∧ ∠ a:o:b = ∠ a₁:o₁:b₁ ∧
    |(o₁─a₁)| * c = |(o─a)| * c₁ ∧ |(o₁─b₁)| * c = |(o─b)| * c₁ →
    |(a₁─b₁)| * c = |(a─b)| * c₁ := by
  rintro o a b o₁ a₁ b₁ N N₁ c c₁ ⟨hoN, haN, hoa, hbN, hoN₁, haN₁, hoa₁, hbN₁, hc, hc₁,
    ang, e₁, e₂⟩
  have hab : a ≠ b := fun e => hbN (e ▸ haN)
  have hob : o ≠ b := fun e => hbN (e ▸ hoN)
  have hab₁ : a₁ ≠ b₁ := fun e => hbN₁ (e ▸ haN₁)
  have hob₁ : o₁ ≠ b₁ := fun e => hbN₁ (e ▸ hoN₁)
  obtain ⟨AB, hAB⟩ := line_from_points a b hab
  obtain ⟨BO, hBO⟩ := line_from_points b o hob.symm
  obtain ⟨AB₁, hAB₁⟩ := line_from_points a₁ b₁ hab₁
  obtain ⟨BO₁, hBO₁⟩ := line_from_points b₁ o₁ hob₁.symm
  have T : formTriangle o a b N AB BO := by euclid_finish
  have T₁ : formTriangle o₁ a₁ b₁ N₁ AB₁ BO₁ := by euclid_finish
  have p₁ : 0 < |(o─a)| := by
    have := size_segment_pos.mpr hoa; exact this
  have p₂ : 0 < |(o─b)| := by
    have := size_segment_pos.mpr hob; exact this
  have p₃ : 0 < |(o₁─a₁)| := by
    have := size_segment_pos.mpr hoa₁; exact this
  have p₄ : 0 < |(o₁─b₁)| := by
    have := size_segment_pos.mpr hob₁; exact this
  have q₁ : |(a─o)| = |(o─a)| := by euclid_finish
  have q₂ : |(a₁─o₁)| = |(o₁─a₁)| := by euclid_finish
  have r : (a─o) ∶ (o─b) ∷ (a₁─o₁) ∶ (o₁─b₁) := by
    refine Proportional.of_mul_eq (by show 0 < |(a─o)|; linarith) p₂
      (by show 0 < |(a₁─o₁)|; linarith) p₄ ?_
    show |(a─o)| * |(o₁─b₁)| = |(o─b)| * |(a₁─o₁)|
    rw [q₁, q₂]
    apply mul_right_cancel₀ (ne_of_gt hc)
    calc |(o─a)| * |(o₁─b₁)| * c = |(o─a)| * (|(o─b)| * c₁) := by rw [mul_assoc, e₂]
      _ = |(o─b)| * (|(o─a)| * c₁) := by ring
      _ = |(o─b)| * |(o₁─a₁)| * c := by rw [← e₁]; ring
  have Eq := Elements.Book6.proposition_6 o a b o₁ a₁ b₁ N AB BO N₁ AB₁ BO₁ ⟨T, T₁, ang,
      r⟩
  obtain ⟨-, m, -⟩ := Elements.Book6.proposition_4 o a b o₁ a₁ b₁ N AB BO N₁ AB₁ BO₁
    ⟨T, T₁, Eq⟩
  have m := Proportional.mul_eq m
  change |(o─a)| * |(a₁─b₁)| = |(a─b)| * |(o₁─a₁)| at m
  apply mul_left_cancel₀ (ne_of_gt p₁)
  calc |(o─a)| * (|(a₁─b₁)| * c) = |(a─b)| * (|(o₁─a₁)| * c) :=
      by rw [← mul_assoc, m]; ring
    _ = |(o─a)| * (|(a─b)| * c₁) := by rw [e₁]; ring

section
variable {π π₁ : Space.Plane} {o o₁ : Space.Point} {o' p' : Point} {α β : Circle} {k : ℕ}
  {v w : ℕ → Point} {L M : ℕ → Line} {K K₁ : ℕ → Space.Point}

/-- Chords of the two equators `m` sides apart are as the radii [Prop. 6.6]. -/
theorem chord_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (a m : ℕ) (h₁ : 1 ≤ m) (h₂ : m < 2 * 2 ^ k) :
    |(w a─w (a + m))| * |(o'─v 0)| = |(v a─v (a + m))| * |(p'─w 0)| := by
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E.G.2.2.1 a
  have := E.G.2.2.1 (a + m)
  have := E₁.G.2.2.1 0
  have := E₁.G.2.2.1 a
  have := E₁.G.2.2.1 (a + m)
  obtain ⟨q, hne⟩ := E.angle a m h₁ h₂
  obtain ⟨q₁, hne₁⟩ := E₁.angle a m h₁ h₂
  have hvo : v a ≠ o' := by euclid_finish
  have hwo : w a ≠ p' := by euclid_finish
  obtain ⟨AB, hAB⟩ := line_from_points (v a) (v (a + m)) hne
  obtain ⟨CD, hCD⟩ := line_from_points (w a) (w (a + m)) hne₁
  have ho : ¬ o'.onLine AB := by
    intro h
    obtain ⟨N, hoN, hvN⟩ := line_from_points o' (v a) hvo.symm
    have : N = AB := by euclid_finish
    subst this
    exact E.off a m h₁ h₂ N hoN hvN hAB.2
  have hp : ¬ p'.onLine CD := by
    intro h
    obtain ⟨N, hoN, hvN⟩ := line_from_points p' (w a) hwo.symm
    have : N = CD := by euclid_finish
    subst this
    exact E₁.off a m h₁ h₂ N hoN hvN hCD.2
  have r := chord_ratio o' (v a) (v (a + m)) p' (w a) (w (a + m)) AB CD
    ⟨⟨hAB.1, hAB.2, hne⟩, ho, ⟨hCD.1, hCD.2, hne₁⟩, hp, by euclid_finish, by
      euclid_finish,
      by rw [q, q₁]⟩
  have e := Proportional.mul_eq r
  have e₁ : |(o'─v a)| = |(o'─v 0)| := by euclid_finish
  have e₂ : |(p'─w a)| = |(p'─w 0)| := by euclid_finish
  change |(v a─v (a + m))| * |(p'─w a)| = |(w a─w (a + m))| * |(o'─v a)| at e
  rw [e₁, e₂] at e
  linarith

variable {P P₁ : Space.Point} {f f₁ : ℕ → ℕ → Point} {F S F₁ S₁ : ℕ → ℕ → Space.Point}

/-- The feet on the radii, and the perpendiculars to them, are as the radii: the
triangles are equiangular [Props. 1.32, 6.4]. -/
theorem foot_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (T : Turned π o' v P (2 ^ k) f F S) (T₁ : Turned π₁ p' w P₁ (2 ^ k) f₁ F₁ S₁)
    (j i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) :
    |(p'─f₁ j i)| * |(o'─v 0)| = |(o'─f j i)| * |(p'─w 0)| ∧
      |(f₁ j i─w (j + i))| * |(o'─v 0)| = |(f j i─v (j + i))| * |(p'─w 0)| := by
  obtain ⟨N, hoN, hfN, hxN, a, r⟩ := foot_angle E T j i h₁ h₂
  obtain ⟨N₁, hoN₁, hfN₁, hxN₁, a₁, r₁⟩ := foot_angle E₁ T₁ j i h₁ h₂
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E.G.2.2.1 (j + i)
  have := E₁.G.2.2.1 0
  have := E₁.G.2.2.1 (j + i)
  have hb := (T j i h₁ h₂).1
  have hb₁ := (T₁ j i h₁ h₂).1
  have hj := E.G.2.2.1 j
  have hj₁ := E₁.G.2.2.1 j
  have hfo : f j i ≠ o' := by euclid_finish
  have hfo₁ : f₁ j i ≠ p' := by euclid_finish
  have hxo : v (j + i) ≠ o' := by euclid_finish
  have hxo₁ : w (j + i) ≠ p' := by euclid_finish
  have hfx : f j i ≠ v (j + i) := fun e => hxN (e ▸ hfN)
  have hfx₁ : f₁ j i ≠ w (j + i) := fun e => hxN₁ (e ▸ hfN₁)
  obtain ⟨FX, hFX⟩ := line_from_points (f j i) (v (j + i)) hfx
  obtain ⟨XO, hXO⟩ := line_from_points (v (j + i)) o' hxo
  obtain ⟨FX₁, hFX₁⟩ := line_from_points (f₁ j i) (w (j + i)) hfx₁
  obtain ⟨XO₁, hXO₁⟩ := line_from_points (w (j + i)) p' hxo₁
  have Tr : formTriangle o' (f j i) (v (j + i)) N FX XO := by euclid_finish
  have Tr₁ : formTriangle p' (f₁ j i) (w (j + i)) N₁ FX₁ XO₁ := by euclid_finish
  have s := triangle_angles o' (f j i) (v (j + i)) N FX XO Tr
  have s₁ := triangle_angles p' (f₁ j i) (w (j + i)) N₁ FX₁ XO₁ Tr₁
  have c := angle_symm (v (j + i)) o' (f j i) ⟨hxo, hfo.symm⟩
  have c₁ := angle_symm (w (j + i)) p' (f₁ j i) ⟨hxo₁, hfo₁.symm⟩
  have d := angle_symm o' (v (j + i)) (f j i) ⟨hxo.symm, hfx.symm⟩
  have d₁ := angle_symm p' (w (j + i)) (f₁ j i) ⟨hxo₁.symm, hfx₁.symm⟩
  have Sm := Elements.Book6.proposition_4 o' (f j i) (v (j + i)) p' (f₁ j i) (w (j + i))
    N FX XO N₁ FX₁ XO₁ ⟨Tr, Tr₁, by linarith, by linarith, by linarith⟩
  obtain ⟨-, -, q₂, q₃⟩ := Sm
  have m₂ := Proportional.mul_eq q₂
  have m₃ := Proportional.mul_eq q₃
  change |(f j i─v (j + i))| * |(w (j + i)─p')| = |(v (j + i)─o')| * |(f₁ j i─w (j + i))|
    at m₂
  change |(v (j + i)─o')| * |(p'─f₁ j i)| = |(o'─f j i)| * |(w (j + i)─p')| at m₃
  have e₁ : |(v (j + i)─o')| = |(o'─v 0)| := by euclid_finish
  have e₂ : |(w (j + i)─p')| = |(p'─w 0)| := by euclid_finish
  rw [e₁, e₂] at m₂ m₃
  constructor <;> linarith

/-- Points on two neighbouring radii, each as far from the centre as its fellow in the
other equator in the ratio of the radii: so are they from one another (`sas_scale`). -/
theorem pair_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (j : ℕ) (a b a₁ b₁ : Point) (ha : a = v j ∨ between o' a (v j))
    (hb : b = v (j + 1) ∨ between o' b (v (j + 1))) (ha₁ : a₁ = w j ∨ between p' a₁ (w j))
    (hb₁ : b₁ = w (j + 1) ∨ between p' b₁ (w (j + 1)))
    (sa : |(p'─a₁)| * |(o'─v 0)| = |(o'─a)| * |(p'─w 0)|)
    (sb : |(p'─b₁)| * |(o'─v 0)| = |(o'─b)| * |(p'─w 0)|) :
    |(a₁─b₁)| * |(o'─v 0)| = |(a─b)| * |(p'─w 0)| := by
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E₁.G.2.2.1 0
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 (j + 1)
  have hj₁ := E₁.G.2.2.1 j
  have hj₁' := E₁.G.2.2.1 (j + 1)
  have h1 : 1 < 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  obtain ⟨q, -⟩ := E.angle j 1 le_rfl h1
  obtain ⟨q₁, -⟩ := E₁.angle j 1 le_rfl h1
  have hvo : v j ≠ o' := by euclid_finish
  have hvo' : v (j + 1) ≠ o' := by euclid_finish
  have hwo : w j ≠ p' := by euclid_finish
  have hwo' : w (j + 1) ≠ p' := by euclid_finish
  obtain ⟨N, hoN, hvN⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨N', hoN', hvN'⟩ := line_from_points o' (v (j + 1)) hvo'.symm
  obtain ⟨N₁, hoN₁, hwN₁⟩ := line_from_points p' (w j) hwo.symm
  obtain ⟨N₁', hoN₁', hwN₁'⟩ := line_from_points p' (w (j + 1)) hwo'.symm
  have x := E.off j 1 le_rfl h1 N hoN hvN
  have x₁ := E₁.off j 1 le_rfl h1 N₁ hoN₁ hwN₁
  have hao : a ≠ o' := by rcases ha with e | e <;> [(rw [e]; exact hvo); euclid_finish]
  have hbo : b ≠ o' := by rcases hb with e | e <;> [(rw [e]; exact hvo'); euclid_finish]
  have hao₁ : a₁ ≠ p' := by rcases ha₁ with e | e <;> [(rw [e]; exact hwo); euclid_finish]
  have hbo₁ : b₁ ≠ p' := by
    rcases hb₁ with e | e <;> [(rw [e]; exact hwo'); euclid_finish]
  have haN : a.onLine N := by
    rcases ha with e | e <;> [(rw [e]; exact hvN); euclid_finish]
  have hbN' : b.onLine N' := by
    rcases hb with e | e <;> [(rw [e]; exact hvN'); euclid_finish]
  have haN₁ : a₁.onLine N₁ := by
    rcases ha₁ with e | e <;> [(rw [e]; exact hwN₁); euclid_finish]
  have hbN₁' : b₁.onLine N₁' := by
    rcases hb₁ with e | e <;> [(rw [e]; exact hwN₁'); euclid_finish]
  have na : ¬ between a o' (v j) := by
    rcases ha with e | e <;> [(rw [e]; euclid_finish); euclid_finish]
  have nb : ¬ between b o' (v (j + 1)) := by
    rcases hb with e | e <;> [(rw [e]; euclid_finish); euclid_finish]
  have na₁ : ¬ between a₁ p' (w j) := by
    rcases ha₁ with e | e <;> [(rw [e]; euclid_finish); euclid_finish]
  have nb₁ : ¬ between b₁ p' (w (j + 1)) := by
    rcases hb₁ with e | e <;> [(rw [e]; euclid_finish); euclid_finish]
  have g := equal_angles o' a (v j) b (v (j + 1)) N N'
    ⟨hoN, haN, hvN, hoN', hbN', hvN', hao, hvo, hbo, hvo', na, nb⟩
  have g₁ := equal_angles p' a₁ (w j) b₁ (w (j + 1)) N₁ N₁'
    ⟨hoN₁, haN₁, hwN₁, hoN₁', hbN₁', hwN₁', hao₁, hwo, hbo₁, hwo', na₁, nb₁⟩
  have hbN : ¬ b.onLine N := by
    intro h
    have : N = N' := by
      by_contra hne
      exact hbo (by euclid_finish)
    exact x (this ▸ hvN')
  have hbN₁ : ¬ b₁.onLine N₁ := by
    intro h
    have : N₁ = N₁' := by
      by_contra hne
      exact hbo₁ (by euclid_finish)
    exact x₁ (this ▸ hwN₁')
  have r₀ : 0 < |(o'─v 0)| := by
    have := size_segment_pos.mpr (show o' ≠ v 0 by euclid_finish); exact this
  have r₁ : 0 < |(p'─w 0)| := by
    have := size_segment_pos.mpr (show p' ≠ w 0 by euclid_finish); exact this
  exact sas_scale o' a b p' a₁ b₁ N N₁ _ _ ⟨hoN, haN, hao.symm, hbN, hoN₁, haN₁,
      hao₁.symm,
    hbN₁, r₀, r₁, by rw [g, g₁, q, q₁], sa, sb⟩

/-- Points other than the centre on neighbouring radii are distinct. -/
theorem radii_ne (E : Equator π o o' α k v L K) (j : ℕ) (a b : Point)
    (ha : a = v j ∨ between o' a (v j)) (hb : b = v (j + 1) ∨ between o' b (v (j + 1))) :
    a ≠ b := by
  have := E.ho
  have hj := E.G.2.2.1 j
  have hj' := E.G.2.2.1 (j + 1)
  have h1 : 1 < 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have hvo : v j ≠ o' := by euclid_finish
  have hvo' : v (j + 1) ≠ o' := by euclid_finish
  obtain ⟨N, hoN, hvN⟩ := line_from_points o' (v j) hvo.symm
  obtain ⟨N', hoN', hvN'⟩ := line_from_points o' (v (j + 1)) hvo'.symm
  have x := E.off j 1 le_rfl h1 N hoN hvN
  have hbo : b ≠ o' := by rcases hb with e | e <;> [(rw [e]; exact hvo'); euclid_finish]
  have haN : a.onLine N := by
    rcases ha with e | e <;> [(rw [e]; exact hvN); euclid_finish]
  have hbN' : b.onLine N' := by
    rcases hb with e | e <;> [(rw [e]; exact hvN'); euclid_finish]
  intro e
  rw [e] at haN
  have : N = N' := by
    by_contra hne
    exact hbo (by euclid_finish)
  exact x (this ▸ hvN')

variable {P : Space.Point} {f : ℕ → ℕ → Point} {F S : ℕ → ℕ → Space.Point}

/-- Points of neighbouring meridians off the equator: the square on the straight line
joining them is those on the line joining the feet and on the difference of the heights
(`above_sq`). -/
theorem lat_sq (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i i' : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 2 ^ k) (h₁' : 1 ≤ i') (h₂' : i' < 2 ^ k) :
    Space.dist (S j i) (S (j + 1) i') * Space.dist (S j i) (S (j + 1) i') =
      |(f j i─f (j + 1) i')| * |(f j i─f (j + 1) i')| +
      (|(f j i─v (j + i))| - |(f (j + 1) i'─v (j + 1 + i'))|) *
      (|(f j i─v (j + i))| - |(f (j + 1) i'─v (j + 1 + i'))|) := by
  obtain ⟨hb, -, oA, RA, sA, dA⟩ := T j i h₁ h₂
  obtain ⟨hb', -, oB, RB, sB, dB⟩ := T (j + 1) i' h₁' h₂'
  have hne := radii_ne E j _ _ (Or.inr hb) (Or.inr hb')
  have hFF : F j i ≠ F (j + 1) i' := fun h => hne (Space.over_inj π _ _ _ ⟨oA, h ▸ oB⟩)
  have hss := Space.same_side_trans _ P _ π ⟨sA, Space.same_side_symm _ P π sB⟩
  have := above_sq RA RB hss hFF
  rw [Space.over_dist π _ _ _ _ ⟨oA, oB⟩, dA, dB] at this
  exact this

/-- A vertex of the equator and a point of the next meridian off it. -/
theorem base_sq (E : Equator π o o' α k v L K) (T : Turned π o' v P (2 ^ k) f F S)
    (j i' : ℕ) (h₁' : 1 ≤ i') (h₂' : i' < 2 ^ k) :
    Space.dist (K j) (S (j + 1) i') * Space.dist (K j) (S (j + 1) i') =
      |(v j─f (j + 1) i')| * |(v j─f (j + 1) i')| +
      |(f (j + 1) i'─v (j + 1 + i'))| * |(f (j + 1) i'─v (j + 1 + i'))| := by
  obtain ⟨hb', -, oB, RB, sB, dB⟩ := T (j + 1) i' h₁' h₂'
  have hne := radii_ne E j _ _ (Or.inl rfl) (Or.inr hb')
  have hKF : K j ≠ F (j + 1) i' := fun h =>
    hne (Space.over_inj π _ _ _ ⟨E.oK j, h ▸ oB⟩)
  have := above_dist RB (Space.over_on_plane π _ _ (E.oK j)) hKF
  rw [Space.over_dist π _ _ _ _ ⟨E.oK j, oB⟩, Space.dist_symm (F _ _) (S _ _), dB] at this
  exact this

theorem scale_of_sq {x x₁ r r₁ : ℝ} (hx : 0 ≤ x) (hx₁ : 0 ≤ x₁) (hr : 0 ≤ r)
    (hr₁ : 0 ≤ r₁) (h : x₁ * x₁ * (r * r) = x * x * (r₁ * r₁)) : x₁ * r = x * r₁ :=
  sq_inj (mul_nonneg hx₁ hr) (mul_nonneg hx hr₁) (by linear_combination h)

variable {P₁ : Space.Point} {f₁ : ℕ → ℕ → Point} {F₁ S₁ : ℕ → ℕ → Space.Point}

/-- Points of neighbouring meridians below the poles are as far apart as their fellows
in the ratio of the radii. -/
theorem cross_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (T : Turned π o' v P (2 ^ k) f F S) (T₁ : Turned π₁ p' w P₁ (2 ^ k) f₁ F₁ S₁)
    (j i i' : ℕ) (hii : i ≤ i') (h₂ : i' < 2 ^ k) :
    Space.dist (merid (2 ^ k) K₁ P₁ S₁ j i) (merid (2 ^ k) K₁ P₁ S₁ (j + 1) i') *
      |(o'─v 0)| =
    Space.dist (merid (2 ^ k) K P S j i) (merid (2 ^ k) K P S (j + 1) i') *
      |(p'─w 0)| := by
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E₁.G.2.2.1 0
  have hj := E.G.2.2.1 j
  have hj₁ := E₁.G.2.2.1 j
  have h1 : 1 < 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have hr := segment_gte_zero (o'─v 0)
  have hr₁ := segment_gte_zero (p'─w 0)
  have rad : |(p'─w j)| * |(o'─v 0)| = |(o'─v j)| * |(p'─w 0)| := by
    have e₁ : |(p'─w j)| = |(p'─w 0)| := by euclid_finish
    have e₂ : |(o'─v j)| = |(o'─v 0)| := by euclid_finish
    rw [e₁, e₂]; ring
  rcases Nat.eq_zero_or_pos i' with h0' | hi'
  · -- on the equator
    have h0 : i = 0 := by omega
    subst h0 h0'
    simp only [merid, ↓reduceIte]
    rw [Space.over_dist π _ _ _ _ ⟨E.oK j, E.oK (j + 1)⟩,
      Space.over_dist π₁ _ _ _ _ ⟨E₁.oK j, E₁.oK (j + 1)⟩]
    exact chord_scale E E₁ j 1 le_rfl h1
  have mi' : merid (2 ^ k) K P S (j + 1) i' = S (j + 1) i' := merid_mid (j + 1) i' hi' h₂
  have mi₁' : merid (2 ^ k) K₁ P₁ S₁ (j + 1) i' = S₁ (j + 1) i' :=
    merid_mid (j + 1) i' hi' h₂
  obtain ⟨hb', -⟩ := T (j + 1) i' hi' h₂
  obtain ⟨hb₁', -⟩ := T₁ (j + 1) i' hi' h₂
  obtain ⟨u₁, u₂⟩ := foot_scale E E₁ T T₁ (j + 1) i' hi' h₂
  rw [mi', mi₁']
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · -- from the equator
    subst h0
    simp only [merid, ↓reduceIte]
    have q := base_sq E T j i' hi' h₂
    have q₁ := base_sq E₁ T₁ j i' hi' h₂
    have c := pair_scale E E₁ j _ _ _ _ (Or.inl rfl) (Or.inr hb') (Or.inl rfl) (Or.inr
        hb₁')
      rad u₁
    apply scale_of_sq (Space.dist_nonneg _ _) (Space.dist_nonneg _ _) hr hr₁
    rw [q, q₁]
    linear_combination (|(w j─f₁ (j + 1) i')| * |(o'─v 0)| +
      |(v j─f (j + 1) i')| * |(p'─w 0)|) * c +
      (|(f₁ (j + 1) i'─w (j + 1 + i'))| * |(o'─v 0)| +
        |(f (j + 1) i'─v (j + 1 + i'))| * |(p'─w 0)|) * u₂
  · have mi : merid (2 ^ k) K P S j i = S j i := merid_mid j i hi (by omega)
    have mi₁ : merid (2 ^ k) K₁ P₁ S₁ j i = S₁ j i := merid_mid j i hi (by omega)
    rw [mi, mi₁]
    obtain ⟨hb, -⟩ := T j i hi (by omega)
    obtain ⟨hb₁, -⟩ := T₁ j i hi (by omega)
    obtain ⟨t₁, t₂⟩ := foot_scale E E₁ T T₁ j i hi (by omega)
    have q := lat_sq E T j i i' hi (by omega) hi' h₂
    have q₁ := lat_sq E₁ T₁ j i i' hi (by omega) hi' h₂
    have c := pair_scale E E₁ j _ _ _ _ (Or.inr hb) (Or.inr hb') (Or.inr hb₁) (Or.inr
        hb₁')
      t₁ u₁
    apply scale_of_sq (Space.dist_nonneg _ _) (Space.dist_nonneg _ _) hr hr₁
    rw [q, q₁]
    linear_combination (|(f₁ j i─f₁ (j + 1) i')| * |(o'─v 0)| +
      |(f j i─f (j + 1) i')| * |(p'─w 0)|) * c +
      ((|(f₁ j i─w (j + i))| - |(f₁ (j + 1) i'─w (j + 1 + i'))|) * |(o'─v 0)| +
        (|(f j i─v (j + i))| - |(f (j + 1) i'─v (j + 1 + i'))|) * |(p'─w 0)|) * (t₂ - u₂)

end

/-- Points of one meridian are as far apart as their fellows in the ratio of the radii
(`merid_dist`, `chord_scale`). -/
theorem same_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (T : Turned π o' v P (2 ^ k) f F S) (T₁ : Turned π₁ p' w P₁ (2 ^ k) f₁ F₁ S₁)
    (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
    (RP₁ : RightToPlane P₁ o₁ π₁) (hP₁ : Space.dist P₁ o₁ = |(p'─w 0)|)
    (j i i' : ℕ) (h₁ : i < i') (h₂ : i' ≤ 2 ^ k) :
    Space.dist (merid (2 ^ k) K₁ P₁ S₁ j i) (merid (2 ^ k) K₁ P₁ S₁ j i') *
      |(o'─v 0)| =
    Space.dist (merid (2 ^ k) K P S j i) (merid (2 ^ k) K P S j i') * |(p'─w 0)| := by
  rw [merid_dist E T RP hP j i i' h₁ h₂, merid_dist E₁ T₁ RP₁ hP₁ j i i' h₁ h₂]
  have := chord_scale E E₁ (j + i) (i' - i) (by omega) (by omega)
  rwa [show j + i + (i' - i) = j + i' by omega] at this

/-- The sides of the faces are as their fellows in the ratio of the radii. -/
theorem face_scale (E : Equator π o o' α k v L K) (E₁ : Equator π₁ o₁ p' β k w M K₁)
    (T : Turned π o' v P (2 ^ k) f F S) (T₁ : Turned π₁ p' w P₁ (2 ^ k) f₁ F₁ S₁)
    (RP : RightToPlane P o π) (hP : Space.dist P o = |(o'─v 0)|)
    (RP₁ : RightToPlane P₁ o₁ π₁) (hP₁ : Space.dist P₁ o₁ = |(p'─w 0)|)
    (c u : ℕ) (hu : u < 2 * 2 ^ k - 1) :
    Space.dist (faceA (2 ^ k) K₁ P₁ S₁ c u) (faceB (2 ^ k) K₁ P₁ S₁ c u) * |(o'─v 0)| =
      Space.dist (faceA (2 ^ k) K P S c u) (faceB (2 ^ k) K P S c u) * |(p'─w 0)| ∧
    Space.dist (faceB (2 ^ k) K₁ P₁ S₁ c u) (faceC (2 ^ k) K₁ P₁ S₁ c u) * |(o'─v 0)| =
      Space.dist (faceB (2 ^ k) K P S c u) (faceC (2 ^ k) K P S c u) * |(p'─w 0)| ∧
    Space.dist (faceC (2 ^ k) K₁ P₁ S₁ c u) (faceA (2 ^ k) K₁ P₁ S₁ c u) * |(o'─v 0)| =
      Space.dist (faceC (2 ^ k) K P S c u) (faceA (2 ^ k) K P S c u) * |(p'─w 0)| := by
  have h2 := two_le E
  have hmn : ∀ j', merid (2 ^ k) K P S j' (2 ^ k) = P := by
    intro j'; simp only [merid, show (2 ^ k) ≠ 0 by omega, ↓reduceIte]
  have hmn₁ : ∀ j', merid (2 ^ k) K₁ P₁ S₁ j' (2 ^ k) = P₁ := by
    intro j'; simp only [merid, show (2 ^ k) ≠ 0 by omega, ↓reduceIte]
  have cr := cross_scale E E₁ T T₁
  have sm := same_scale E E₁ T T₁ RP hP RP₁ hP₁
  have sw : ∀ {x y x₁ y₁ : Space.Point}, Space.dist x₁ y₁ * |(o'─v 0)| =
      Space.dist x y * |(p'─w 0)| → Space.dist y₁ x₁ * |(o'─v 0)| =
      Space.dist y x * |(p'─w 0)| := fun {x y x₁ y₁} e => by
    rw [Space.dist_symm y₁, Space.dist_symm y]; exact e
  rcases Nat.even_or_odd u with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq2 : (q + q) % 2 = 0 := by omega
    have hqq : (q + q) / 2 = q := by omega
    simp only [faceA, faceB, faceC, hq2, hqq, ↓reduceIte]
    refine ⟨cr c q q le_rfl (by omega), sm (c + 1) q (q + 1) (by omega) (by omega), ?_⟩
    rcases Nat.lt_or_ge (q + 1) (2 ^ k) with hq | hq
    · exact sw (cr c q (q + 1) (by omega) hq)
    · have h' : q + 1 = 2 ^ k := by omega
      have e := sm c q (2 ^ k) (by omega) le_rfl
      rw [hmn c, hmn₁ c] at e
      rw [h', hmn, hmn₁]
      exact sw e
  · have hq2 : (2 * q + 1) % 2 = 1 := by omega
    have hqq : (2 * q + 1) / 2 = q := by omega
    simp only [faceA, faceB, faceC, hq2, hqq, one_ne_zero, ↓reduceIte]
    exact ⟨cr c q (q + 1) (by omega) (by omega), sw (cr c (q + 1) (q + 1) le_rfl (by
        omega)),
      sw (sm c q (q + 1) (by omega) (by omega))⟩

/-- Lines as `x` to `x₁`. -/
theorem seg_scale {p q p₁ q₁ : Space.Point} {x x₁ : ℝ} (hpq : p ≠ q) (hpq₁ : p₁ ≠ q₁)
    (hx : 0 < x) (hx₁ : 0 < x₁) (e : Space.dist p₁ q₁ * x = Space.dist p q * x₁) :
    seg p q ∶ seg p₁ q₁ ∷ (⟨x⟩ : Sized Length) ∶ (⟨x₁⟩ : Sized Length) :=
  Proportional.of_mul_eq (dist_pos hpq) (dist_pos hpq₁) hx hx₁ (by
    show Space.dist p q * x₁ = Space.dist p₁ q₁ * x; linarith)

/-- Pyramids whose edges are each to each as `x` to `x₁` are similar [Prop. 6.5]. -/
theorem similar_of_scale {a b c d a₁ b₁ c₁ d₁ : Space.Point} {x x₁ : ℝ}
    (S : SolidAngle d a b c) (S₁ : SolidAngle d₁ a₁ b₁ c₁) (hx : 0 < x) (hx₁ : 0 < x₁)
    (eab : Space.dist a₁ b₁ * x = Space.dist a b * x₁)
    (ebc : Space.dist b₁ c₁ * x = Space.dist b c * x₁)
    (eca : Space.dist c₁ a₁ * x = Space.dist c a * x₁)
    (ead : Space.dist a₁ d₁ * x = Space.dist a d * x₁)
    (ebd : Space.dist b₁ d₁ * x = Space.dist b d * x₁)
    (ecd : Space.dist c₁ d₁ * x = Space.dist c d * x₁) :
    SimilarPyramids a b c d a₁ b₁ c₁ d₁ := by
  obtain ⟨AB, BC, CA, AD, BD, CD, T₁, T₂, T₃, T₄⟩ := pyramid_faces a b c d S
  obtain ⟨AB', BC', CA', AD', BD', CD', T₁', T₂', T₃', T₄'⟩ := pyramid_faces a₁ b₁ c₁ d₁
      S₁
  have sw : ∀ {p q p₁ q₁ : Space.Point},
      Space.dist p₁ q₁ * x = Space.dist p q * x₁ →
      Space.dist q₁ p₁ * x = Space.dist q p * x₁ := fun {p q p₁ q₁} e => by
    rw [Space.dist_symm q₁ p₁, Space.dist_symm q p]; exact e
  have r := fun {p q p₁ q₁ : Space.Point} (h : p ≠ q) (h₁ : p₁ ≠ q₁)
    (e : Space.dist p₁ q₁ * x = Space.dist p q * x₁) => seg_scale h h₁ hx hx₁ e
  have n₁ : a ≠ b := S.swap₀.swap₁.ne
  have n₂ : b ≠ c := S.swap₀.swap₁.swap₀.swap₂.swap₁.ne
  have n₃ : a ≠ c := S.swap₀.swap₁.swap₂.swap₁.ne
  have n₄ : d ≠ a := S.ne
  have n₅ : d ≠ b := S.swap₁.ne
  have n₆ : d ≠ c := S.swap₂.swap₁.ne
  have m₁ : a₁ ≠ b₁ := S₁.swap₀.swap₁.ne
  have m₂ : b₁ ≠ c₁ := S₁.swap₀.swap₁.swap₀.swap₂.swap₁.ne
  have m₃ : a₁ ≠ c₁ := S₁.swap₀.swap₁.swap₂.swap₁.ne
  have m₄ : d₁ ≠ a₁ := S₁.ne
  have m₅ : d₁ ≠ b₁ := S₁.swap₁.ne
  have m₆ : d₁ ≠ c₁ := S₁.swap₂.swap₁.ne
  exact ⟨similarTri_of_ratio T₁ T₁' (r n₁ m₁ eab) (r n₂ m₂ ebc) (r n₃.symm m₃.symm eca),
    similarTri_of_ratio T₂ T₂' (r n₁ m₁ eab) (r n₅.symm m₅.symm ebd) (r n₄ m₄ (sw ead)),
    similarTri_of_ratio T₄ T₄' (r n₂ m₂ ebc) (r n₆.symm m₆.symm ecd) (r n₅ m₅ (sw ebd)),
    similarTri_of_ratio T₃ T₃' (r n₃ m₃ (sw eca)) (r n₆.symm m₆.symm ecd)
      (r n₄ m₄ (sw ead))⟩

/-- A polyhedron clear of a sphere about its centre: its pyramids are solid. -/
theorem Polyhedron.solid_of_clear {Q : Polyhedron} {s : ℝ} (C : Q.Clear s) (hs : 0 ≤ s)
    (i : ℕ) (hi : i ≤ Q.m) : SolidAngle (Q.a i) (Q.b i) (Q.c i) Q.o :=
  fun σ ha hb hc ho => by
    have := C i hi σ ha hb hc Q.o ho
    rw [Space.dist_self] at this
    linarith

/-- A polyhedron of solid pyramids is a magnitude. -/
theorem Polyhedron.size_pos {Q : Polyhedron}
    (A : ∀ i, i ≤ Q.m → SolidAngle (Q.a i) (Q.b i) (Q.c i) Q.o) : 0 < size Q := by
  have : ∀ i, i ≤ Q.m → 0 < Q.sum (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro h
      have := pyramid_pos (A 0 h).swap₂.swap₁.swap₀
      simp only [Polyhedron.sum, zero_add]; exact this
    | succ i ih =>
      intro h
      have := pyramid_pos (A (i + 1) h).swap₂.swap₁.swap₀
      have := ih (by omega)
      show 0 < Q.sum (i + 1) + _
      linarith
  exact this Q.m le_rfl

section
variable {π π₁ : Space.Plane} {o o₁ : Space.Point} {o' p' : Point} {α β : Circle} {k : ℕ}
  {v w : ℕ → Point} {L M : ℕ → Line} {K K₁ : ℕ → Space.Point} {P P' P₁ P₁' : Space.Point}
  {f f' f₁ f₁' : ℕ → ℕ → Point} {F S F' S' F₁ S₁ F₁' S₁' : ℕ → ℕ → Space.Point}

/-- The polyhedra built on two equators of `4 · 2ᵏ` sides are similar: their pyramids
have their edges each to each in the ratio of the radii (`face_scale`). Euclid: "a
polyhedral solid similar to the one in the sphere `DEF`". Missed by Euclid: that the
polyhedron so inscribed is similar. -/
theorem Build.similar (B : Build π o o' α k v L K P P' f f' F S F' S')
    (B₁ : Build π₁ o₁ p' β k w M K₁ P₁ P₁' f₁ f₁' F₁ S₁ F₁' S₁')
    (A : ∀ t, t ≤ (globe (2 ^ k) K P P' S S' o).m →
      SolidAngle ((globe (2 ^ k) K P P' S S' o).a t) ((globe (2 ^ k) K P P' S S' o).b t)
        ((globe (2 ^ k) K P P' S S' o).c t) o)
    (A₁ : ∀ t, t ≤ (globe (2 ^ k) K₁ P₁ P₁' S₁ S₁' o₁).m →
      SolidAngle ((globe (2 ^ k) K₁ P₁ P₁' S₁ S₁' o₁).a t)
        ((globe (2 ^ k) K₁ P₁ P₁' S₁ S₁' o₁).b t)
        ((globe (2 ^ k) K₁ P₁ P₁' S₁ S₁' o₁).c t) o₁) :
    (globe (2 ^ k) K P P' S S' o).Similar (globe (2 ^ k) K₁ P₁ P₁' S₁ S₁' o₁) := by
  have E := B.E
  have E₁ := B₁.E
  have h2 := two_le E
  have hFc : 0 < 2 * 2 ^ k - 1 := by omega
  have := E.ho
  have := E₁.ho
  have := E.G.2.2.1 0
  have := E₁.G.2.2.1 0
  have r₀ : 0 < |(o'─v 0)| := by
    have := size_segment_pos.mpr (show o' ≠ v 0 by euclid_finish); exact this
  have r₁ : 0 < |(p'─w 0)| := by
    have := size_segment_pos.mpr (show p' ≠ w 0 by euclid_finish); exact this
  refine ⟨rfl, fun t ht => ?_⟩
  have a := A t ht
  have a₁ := A₁ t ht
  show SimilarPyramids (globeFace _ _ _ t) (globeFace _ _ _ t) (globeFace _ _ _ t) o
    (globeFace _ _ _ t) (globeFace _ _ _ t) (globeFace _ _ _ t) o₁
  change SolidAngle (globeFace _ _ _ t) (globeFace _ _ _ t) (globeFace _ _ _ t) o at a
  change SolidAngle (globeFace _ _ _ t) (globeFace _ _ _ t) (globeFace _ _ _ t) o₁ at a₁
  simp only [globeFace] at a a₁ ⊢
  have key : ∀ {Pa Pb : Space.Point} {Sa Sb : ℕ → ℕ → Space.Point}
      {fa fb : ℕ → ℕ → Point} {Fa Fb : ℕ → ℕ → Space.Point},
      Turned π o' v Pa (2 ^ k) fa Fa Sa → Turned π₁ p' w Pb (2 ^ k) fb Fb Sb →
      RightToPlane Pa o π → Space.dist Pa o = |(o'─v 0)| →
      RightToPlane Pb o₁ π₁ → Space.dist Pb o₁ = |(p'─w 0)| → ∀ c u,
      u < 2 * 2 ^ k - 1 →
      SolidAngle (faceA (2 ^ k) K Pa Sa c u) (faceB (2 ^ k) K Pa Sa c u)
        (faceC (2 ^ k) K Pa Sa c u) o →
      SolidAngle (faceA (2 ^ k) K₁ Pb Sb c u) (faceB (2 ^ k) K₁ Pb Sb c u)
        (faceC (2 ^ k) K₁ Pb Sb c u) o₁ →
      SimilarPyramids (faceA (2 ^ k) K Pa Sa c u) (faceB (2 ^ k) K Pa Sa c u)
        (faceC (2 ^ k) K Pa Sa c u) o (faceA (2 ^ k) K₁ Pb Sb c u)
        (faceB (2 ^ k) K₁ Pb Sb c u) (faceC (2 ^ k) K₁ Pb Sb c u) o₁ := by
    intro Pa Pb Sa Sb fa fb Fa Fb T T₁ RP hP RP₁ hP₁ c u hu a a₁
    obtain ⟨e₁, e₂, e₃⟩ := face_scale E E₁ T T₁ RP hP RP₁ hP₁ c u hu
    obtain ⟨d₁, d₂, d₃⟩ := face_radius E T RP hP c u hu
    obtain ⟨d₁', d₂', d₃'⟩ := face_radius E₁ T₁ RP₁ hP₁ c u hu
    have rad : ∀ {x x₁ : Space.Point}, Space.dist o x = |(o'─v 0)| →
        Space.dist o₁ x₁ = |(p'─w 0)| →
        Space.dist x₁ o₁ * |(o'─v 0)| = Space.dist x o * |(p'─w 0)| :=
      fun {x x₁} h h₁ => by rw [Space.dist_symm x₁, Space.dist_symm x, h, h₁]; ring
    exact similar_of_scale a.swap₂.swap₁.swap₀ a₁.swap₂.swap₁.swap₀ r₀ r₁ e₁ e₂ e₃
      (rad d₁ d₁') (rad d₂ d₂') (rad d₃ d₃')
  split_ifs at a a₁ ⊢
  · exact key B.T B₁.T B.RP B.hP B₁.RP B₁.hP _ _ (Nat.mod_lt _ hFc) a a₁
  · exact key B.T' B₁.T' B.RP' B.hP' B₁.RP' B₁.hP' _ _ (Nat.mod_lt _ hFc) a a₁

end

section
variable {Z W : Type} [Figure Z Length] [Figure W Length]

/-- Polyhedra about centres, the pyramids each to each in the cubed ratio of `r : s`: so
are the wholes [Prop. 5.12]. -/
theorem cubed_polyhedron {r : Z} {s : W} (Q Q₁ : Polyhedron) (hm : Q.m = Q₁.m)
    (h : ∀ i, i ≤ Q.m → CubedRatio' (pyramid (Q.a i) (Q.b i) (Q.c i) Q.o)
      (pyramid (Q₁.a i) (Q₁.b i) (Q₁.c i) Q₁.o) r s) :
    CubedRatio' Q Q₁ r s := by
  have base := h 0 (Nat.zero_le _)
  obtain ⟨hp, hq, hr, hs, -⟩ := id base
  have same : ∀ i, i ≤ Q.m → pyramid (Q.a i) (Q.b i) (Q.c i) Q.o ∶
      pyramid (Q₁.a i) (Q₁.b i) (Q₁.c i) Q₁.o ∷ pyramid (Q.a 0) (Q.b 0) (Q.c 0) Q.o ∶
      pyramid (Q₁.a 0) (Q₁.b 0) (Q₁.c 0) Q₁.o := fun i hi =>
    CubedRatio'.same (h i hi) base (Proportional.refl hr hs)
  have sum : ∀ i, i ≤ Q.m → (⟨Q.sum (i + 1)⟩ : Sized Volume) ∶
      (⟨Q₁.sum (i + 1)⟩ : Sized Volume) ∷ pyramid (Q.a 0) (Q.b 0) (Q.c 0) Q.o ∶
      pyramid (Q₁.a 0) (Q₁.b 0) (Q₁.c 0) Q₁.o := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Proportional.of_size (Proportional.refl hp hq) ?_ ?_ rfl rfl
      · show Space.volume _ _ _ _ = Q.sum 1
        simp only [Polyhedron.sum, zero_add]
      · show Space.volume _ _ _ _ = Q₁.sum 1
        simp only [Polyhedron.sum, zero_add]
    | succ i ih =>
      intro hi
      exact Proportional.add (ih (by omega)) (same (i + 1) hi) rfl rfl
  refine cubed_congr base (Proportional.of_size (sum Q.m le_rfl).symm rfl rfl rfl ?_)
  show Q₁.sum (Q.m + 1) = Q₁.sum (Q₁.m + 1)
  rw [hm]

end

/--
Corollary to 12.17: if a polyhedral solid is inscribed in another sphere similar to the
polyhedral solid in the sphere, the polyhedral solid in the one sphere has to the
polyhedral solid in the other the cubed ratio of the diameters of the spheres. The
polyhedra `Q`, `Q₁` are about the centres of the spheres, with the radii `r`, `r₁` and
the diameters `bd`, `b₁d₁`. The solids are divided into pyramids from the centres, equal
in multitude and similar (Def. 11.9), so in the cubed ratio of their corresponding sides
[Prop. 12.8], of the radii, of the diameters [Prop. 5.15]; and as one is to one, so all
to all [Prop. 5.12].
-/
theorem proposition_17_corollary : ∀ (Q Q₁ : Polyhedron) (r r₁ : ℝ)
    (b d b₁ d₁ : Space.Point),
    Q.Similar Q₁ ∧ (∀ i, i ≤ Q.m → SolidAngle (Q.a i) (Q.b i) (Q.c i) Q.o) ∧
    (∀ i, i ≤ Q₁.m → SolidAngle (Q₁.a i) (Q₁.b i) (Q₁.c i) Q₁.o) ∧
    Q.InscribedIn r ∧ Q₁.InscribedIn r₁ ∧ Space.between b Q.o d ∧ Space.dist Q.o b = r ∧
    Space.dist Q.o d = r ∧ Space.between b₁ Q₁.o d₁ ∧ Space.dist Q₁.o b₁ = r₁ ∧
    Space.dist Q₁.o d₁ = r₁ →
    CubedRatio' Q Q₁ (seg b d) (seg b₁ d₁) := by
  rintro Q Q₁ r r₁ b d b₁ d₁ ⟨⟨hm, sim⟩, S, S₁, I, I₁, hb, db, dd, hb₁, db₁, dd₁⟩
  refine cubed_polyhedron Q Q₁ hm (fun i hi => ?_)
  have hi₁ : i ≤ Q₁.m := hm ▸ hi
  have A := (S i hi).swap₂.swap₁.swap₀
  have A₁ := (S₁ i hi₁).swap₂.swap₁.swap₀
  have C := proposition_8 _ _ _ _ _ _ _ _ ⟨A, A₁, sim i hi⟩
  -- the sides to the centres, the radii
  have hbo : Q.b i ≠ Q.o := (S i hi).swap₀.swap₂.swap₁.ne
  have hbo₁ : Q₁.b i ≠ Q₁.o := (S₁ i hi₁).swap₀.swap₂.swap₁.ne
  have R : seg (Q.a i) (Q.b i) ∶ seg (Q₁.a i) (Q₁.b i) ∷ seg (Q.b i) Q.o ∶
      seg (Q₁.b i) Q₁.o := (sim i hi).2.1.2.2.2.1.alt
  have rb : Space.dist (Q.b i) Q.o = r := by rw [Space.dist_symm]; exact (I i hi).2.1
  have rb₁ : Space.dist (Q₁.b i) Q₁.o = r₁ := by
    rw [Space.dist_symm]; exact (I₁ i hi₁).2.1
  have D : seg (Q.b i) Q.o ∶ seg (Q₁.b i) Q₁.o ∷ seg b d ∶ seg b₁ d₁ :=
    Proportional.of_double (dist_pos hbo) (dist_pos hbo₁)
      (by show Space.dist b d = _ + _; rw [← dist_between _ _ _ hb, Space.dist_symm b,
        db, dd]
          show r + r = Space.dist (Q.b i) Q.o + Space.dist (Q.b i) Q.o; rw [rb])
      (by show Space.dist b₁ d₁ = _ + _
          rw [← dist_between _ _ _ hb₁, Space.dist_symm b₁, db₁, dd₁]
          show r₁ + r₁ = Space.dist (Q₁.b i) Q₁.o + Space.dist (Q₁.b i) Q₁.o; rw [rb₁])
  exact cubed_of_same C (R.trans D)

end Elements.Book12
