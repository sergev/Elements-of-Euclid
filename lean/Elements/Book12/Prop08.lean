import Elements.Book12.Prop07

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The parallelogram `abcd`, read from `b`. -/
theorem _root_.Elements.Book11.IsPgram.swap {a b c d : Space.Point}
    (P : IsPgram a b c d) :
    IsPgram b a d c := by
  obtain ⟨AB, DC, AD, BC, ha, hb, hd, hc, ha', hd', hb', hc', h₁, h₂⟩ := P
  exact ⟨AB, DC, BC, AD, hb, ha, hc, hd, hb', hc', ha', hd', h₁, h₂.symm⟩

/-- The plane through the opposite edges `ae`, `cg` of a parallelepiped cuts it in a
parallelogram [Props. 11.16, 11.28]. -/
theorem _root_.Elements.Book11.Parallelepiped.diag_pgram {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) : IsPgram a c g e := by
  obtain ⟨⟨ψ, aψ, cψ, gψ, eψ⟩, -, -⟩ := P.diag
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  have hac : a ≠ c := fun h => hτ a aτ (h ▸ cτ)
  have heg : e ≠ g := fun h => hτ e eτ (h ▸ gτ)
  have hae : a ≠ e := fun h => hπ a a₁ (h ▸ e₂)
  have hcg : c ≠ g := fun h => hπ c c₁ (h ▸ g₂)
  obtain ⟨AC, aAC, cAC⟩ := Space.line_from_points a c hac
  obtain ⟨EG, eEG, gEG⟩ := Space.line_from_points e g heg
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e hae
  obtain ⟨CG, cCG, gCG⟩ := Space.line_from_points c g hcg
  have p₁ : Parallel AC EG := ⟨ψ, Space.line_in_plane a c AC ψ ⟨hac, aAC, cAC, aψ, cψ⟩,
    Space.line_in_plane e g EG ψ ⟨heg, eEG, gEG, eψ, gψ⟩, fun p hp hp' =>
      hπ p (Space.on_plane_of_in_plane p AC π₁
        ⟨hp, Space.line_in_plane a c AC π₁ ⟨hac, aAC, cAC, a₁, c₁⟩⟩)
      (Space.on_plane_of_in_plane p EG π₂
        ⟨hp', Space.line_in_plane e g EG π₂ ⟨heg, eEG, gEG, e₂, g₂⟩⟩)⟩
  have p₂ : Parallel AE CG := ⟨ψ, Space.line_in_plane a e AE ψ ⟨hae, aAE, eAE, aψ, eψ⟩,
    Space.line_in_plane c g CG ψ ⟨hcg, cCG, gCG, cψ, gψ⟩, fun p hp hp' =>
      hτ p (Space.on_plane_of_in_plane p AE τ₁
        ⟨hp, Space.line_in_plane a e AE τ₁ ⟨hae, aAE, eAE, aτ, eτ⟩⟩)
      (Space.on_plane_of_in_plane p CG τ₂
        ⟨hp', Space.line_in_plane c g CG τ₂ ⟨hcg, cCG, gCG, cτ, gτ⟩⟩)⟩
  exact ⟨AC, EG, AE, CG, aAC, cAC, eEG, gEG, aAE, eAE, cCG, gCG, p₁, p₂⟩

/-- The points of a plane `π₂` parallel to `π₁` are of one height above it. -/
theorem parallel_height {x y : Space.Point} {π₁ π₂ : Space.Plane}
    (hπ : ParallelPlanes π₁ π₂) (hx : x.onPlane π₂) (hy : y.onPlane π₂) :
    ∃ t, ApexHeight x π₁ t ∧ ApexHeight y π₁ t := by
  obtain ⟨q, R⟩ := proposition_11 x π₁ (fun h => hπ x h hx)
  obtain ⟨q', R'⟩ := proposition_11 y π₁ (fun h => hπ y h hy)
  exact ⟨_, ⟨q, R, rfl⟩, q', R',
    height_unique y q' π₁ π₂ _ ⟨hπ, ⟨x, q, hx, R, rfl⟩, hy, R'⟩⟩

/-- The parallelepiped on the three straight lines `ab`, `ad`, `ae` of a pyramid `abde`
is six of the pyramid: the plane through `bd`, `fh` cuts it into two equal prisms
[Prop. 11.28], and the prism `bad`-`feh` is three of the pyramid [Prop. 12.7 corollary].
-/
theorem solid_six {a b c d e f g h : Space.Point} {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    size (solid a b c d e f g h) = 6 * size (pyramid a b d e) := by
  have Q := P.mirror
  obtain ⟨-, k₁, k₂⟩ := proposition_28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q
  obtain ⟨-, -, F₁, -, F₂, -⟩ := proposition_24 _ _ _ _ _ _ _ _ _ _ _ _ _ _ P
  have F₃ := Q.diag_pgram
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := id P
  -- the triangle `abd`
  have hab : a ≠ b := fun h => hτ a aτ (h ▸ bτ)
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  have dAB : ¬ d.onLine AB := fun h => hσ a aσ (by
    have := Space.on_plane_of_in_plane d AB σ₁
      ⟨h, Space.line_in_plane a b AB σ₁ ⟨hab, aAB, bAB, aσ, bσ⟩⟩
    exact absurd dσ (hσ d this))
  have S : SolidAngle f b a d := fun χ fχ bχ aχ dχ =>
    hπ f (Space.plane_unique a b d AB χ π₁
      ⟨hab, aAB, bAB, dAB, aχ, bχ, dχ, a₁, b₁, d₁⟩ ▸ fχ) f₂
  have I : IsPrism b a d f e h π₁ := ⟨F₁.swap, F₂, F₃, b₁, a₁, d₁, S⟩
  obtain ⟨t, H, H'⟩ := parallel_height hπ h₂ e₂
  have k₃ := proposition_7_corollary b a d f e h e π₁ t ⟨I, H, H'⟩
  have k₀ := P.size_mirror
  have : Space.volume b a d e = Space.volume a b d e := by
    simp only [Space.volume_symm_1]
  simp only [size_pyramid] at k₃ ⊢
  linarith

section
variable {X Y X' Y' : Type} {K : Type} [Magnitude K] [Kind K] [Figure X K] [Figure Y K]
  [Figure X' K] [Figure Y' K]

/-- Parts have the same ratio as their sextuples [Prop. 5.15]. -/
theorem Proportional.of_sextuple {p : X} {q : Y} {p' : X'} {q' : Y'} (hp : 0 < size p)
    (hq : 0 < size q) (h₁ : size p' = 6 * size p) (h₂ : size q' = 6 * size q) :
    p ∶ q ∷ p' ∶ q' := by
  have r₁ : p ∶ q ∷ (⟨size p + size p⟩ : Sized K) ∶ (⟨size q + size q⟩ : Sized K) :=
    Proportional.of_double hp hq rfl rfl
  have r₂ : p ∶ q ∷ (⟨size p + size p + size p + size p⟩ : Sized K) ∶
      (⟨size q + size q + size q + size q⟩ : Sized K) :=
    Proportional.of_quadruple hp hq rfl rfl
  refine (Proportional.add r₁.symm r₂.symm ?_ ?_).symm
  · show size p' = (size p + size p) + (size p + size p + size p + size p)
    linarith
  · show size q' = (size q + size q) + (size q + size q + size q + size q)
    linarith

end

section
variable {X Y X' Y' Z W : Type} [Figure X Volume] [Figure Y Volume] [Figure X' Volume]
  [Figure Y' Volume] [Figure Z Length] [Figure W Length]

/-- A ratio of solids the same as a cubed ratio of `r : s` is one too: the two means are
fourth proportionals, a fact of the model (Euclid has the ratios the same, Def. 5.10
being of the ratio); then via equality [Props. 5.11, 5.22]. -/
theorem cubed_congr {p : X} {q : Y} {p' : X'} {q' : Y'} {r : Z} {s : W}
    (h : CubedRatio' p q r s) (hp : p ∶ q ∷ p' ∶ q') : CubedRatio' p' q' r s := by
  obtain ⟨hp₀, hq, hr, hs, x, y, h₁, h₂, h₃⟩ := h
  have H := hp.elim hp₀ hq hp.2.2.1 hp.2.2.2.1
  obtain ⟨x', hx'⟩ := Positive.fourth (mag r hr) (mag s hs) (mag p' hp.2.2.1)
  obtain ⟨y', hy'⟩ := Positive.fourth (mag r hr) (mag s hs) x'
  have e₁ := Elements.Book5.proposition_11 h₁ hx'
  have e₂ := Elements.Book5.proposition_11 h₂ hy'
  have e₃ := Elements.Book5.proposition_22'
    (Elements.Book5.proposition_7_corollary (Elements.Book5.proposition_22' e₁ e₂)) H
  exact ⟨hp.2.2.1, hp.2.2.2.1, hr, hs, x', y', hx'.symm, hy'.symm,
    Elements.Book5.proposition_11 e₃.symm h₃⟩

end

/--
Similar pyramids which also have triangular bases are in the cubed ratio of their
corresponding sides. Let the parallelepipeds on `ab`, `ac`, `ad` and on `ef`, `eg`, `eh`
be completed [Prop. 11.27]. The angles at `a` are equal to those at `e`, and the sides
about them proportional (Def. 11.9), so the solids are in the cubed ratio of `ab` to `ef`
[Prop. 11.33]. And each pyramid is the sixth part of its solid (`solid_six`), so as solid
is to solid, so pyramid to pyramid [Prop. 5.15].
-/
theorem proposition_8 : ∀ (a b c d e f g h : Space.Point),
    SolidAngle d a b c ∧ SolidAngle h e f g ∧ SimilarPyramids a b c d e f g h →
    CubedRatio' (pyramid a b c d) (pyramid e f g h) (seg a b) (seg e f) := by
  rintro a b c d e f g h ⟨S, S', T₁, T₂, -, T₄⟩
  have A : SolidAngle a b c d := S.swap₀.swap₁.swap₂
  have A' : SolidAngle e f g h := S'.swap₀.swap₁.swap₂
  obtain ⟨x, b₁, x₁, c₁, π₁, π₂, σ₁, σ₂, τ₁, τ₂, P⟩ := complete_solid a b c d A
  obtain ⟨y, f₁, y₁, g₁, ρ₁, ρ₂, μ₁, μ₂, ν₁, ν₂, Q⟩ := complete_solid e f g h A'
  have hab := A.ne
  have hac := A.swap₁.ne
  have had := A.swap₂.swap₁.ne
  have hef := A'.ne
  have heg := A'.swap₁.ne
  have heh := A'.swap₂.swap₁.ne
  -- the angles at `a`, `e`
  have k₁ : Space.angle c a b = Space.angle g e f := by
    rw [Space.angle_symm c a b ⟨hac.symm, hab.symm⟩,
      Space.angle_symm g e f ⟨heg.symm, hef.symm⟩]
    exact T₁.1
  have k₂ : Space.angle d a b = Space.angle h e f := by
    rw [Space.angle_symm d a b ⟨had.symm, hab.symm⟩,
      Space.angle_symm h e f ⟨heh.symm, hef.symm⟩]
    exact T₂.1
  have k₃ : Space.angle d a c = Space.angle h e g := by
    rw [Space.angle_symm d a c ⟨had.symm, hac.symm⟩,
      Space.angle_symm h e g ⟨heh.symm, heg.symm⟩]
    exact T₄.1
  have C := proposition_33_corner a b x c d b₁ x₁ c₁ e f y g h f₁ y₁ g₁ π₁ π₂ σ₁ σ₂ τ₁ τ₂
    ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ⟨P, Q, k₁, k₂, k₃, T₁.2.2.2.2.2, T₂.2.2.2.2.2⟩
  -- each pyramid is the sixth part of its solid
  have s₁ := solid_six P
  have s₂ := solid_six Q
  have v₁ : 0 < size (pyramid a b c d) := pyramid_pos S
  have v₂ : 0 < size (pyramid e f g h) := pyramid_pos S'
  exact cubed_congr C (Proportional.of_sextuple v₁ v₂ s₁ s₂).symm

section
variable {X Y Z W Z' W' : Type} {K L : Type} [Magnitude K] [Kind K] [Magnitude L] [Kind L]
  [Figure X K] [Figure Y K] [Figure Z L] [Figure W L] [Figure Z' L] [Figure W' L]

/-- The cubed ratio of `r : s` is that of a ratio the same [Prop. 5.11]. -/
theorem cubed_of_same {p : X} {q : Y} {r : Z} {s : W} {r' : Z'} {s' : W'}
    (h : CubedRatio' p q r s) (hr : r ∶ s ∷ r' ∶ s') : CubedRatio' p q r' s' := by
  obtain ⟨hp, hq, hr₀, hs, x, y, h₁, h₂, h₃⟩ := h
  have H := hr.elim hr₀ hs hr.2.2.1 hr.2.2.2.1
  exact ⟨hp, hq, hr.2.2.1, hr.2.2.2.1, x, y, Elements.Book5.proposition_11 h₁ H,
    Elements.Book5.proposition_11 h₂ H, Elements.Book5.proposition_11 h₃ H⟩

end

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Prop. 6.5 in space: triangles `abc`, `def` with their sides proportional are similar.
-/
theorem similarTri_of_sides : ∀ (a b c d e f : Space.Point)
    (AB BC CA DE EF FD : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.formTriangle d e f DE EF FD ∧
    seg a b ∶ seg b c ∷ seg d e ∶ seg e f ∧ seg b c ∶ seg c a ∷ seg e f ∶ seg f d →
    SimilarTri a b c d e f := by
  rintro a b c d e f AB BC CA DE EF FD ⟨T, T', r₁, r₂⟩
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
  have r₁' : (a'─b') ∶ (b'─c') ∷ (d'─e') ∶ (e'─f') := Proportional.of_size r₁
    (Space.over_dist π a' b' a b ⟨oa, ob⟩) (Space.over_dist π b' c' b c ⟨ob, oc⟩)
    (Space.over_dist ρ d' e' d e ⟨od, oe⟩) (Space.over_dist ρ e' f' e f ⟨oe, of'⟩)
  have r₂' : (b'─c') ∶ (c'─a') ∷ (e'─f') ∶ (f'─d') := Proportional.of_size r₂
    (Space.over_dist π b' c' b c ⟨ob, oc⟩) (Space.over_dist π c' a' c a ⟨oc, oa⟩)
    (Space.over_dist ρ e' f' e f ⟨oe, of'⟩) (Space.over_dist ρ f' d' f d ⟨of', od⟩)
  obtain ⟨k₁, k₂, k₃⟩ := Elements.Book6.proposition_5 a' b' c' d' e' f' AB' BC' CA' DE'
    EF' FD' ⟨T₁, T₂, r₁', r₂'⟩
  refine ⟨?_, ?_, ?_, r₁, r₂, (r₁.exAequali r₂).inv⟩
  · rw [Space.over_angle π b' a' c' b a c ⟨ob, oa, oc⟩,
      Space.over_angle ρ e' d' f' e d f ⟨oe, od, of'⟩]
    exact k₁
  · rw [Space.over_angle π a' b' c' a b c ⟨oa, ob, oc⟩,
      Space.over_angle ρ d' e' f' d e f ⟨od, oe, of'⟩]
    exact k₂
  · rw [Space.over_angle π a' c' b' a c b ⟨oa, oc, ob⟩,
      Space.over_angle ρ d' f' e' d f e ⟨od, of', oe⟩]
    exact k₃

section
variable {Z W : Type} [Figure Z Length] [Figure W Length]

/-- Triangles `abc`, `def` whose sides are each to each as `r` to `s` are similar
[Props. 5.11, 5.16, 6.5]. -/
theorem similarTri_of_ratio {a b c d e f : Space.Point} {AB BC CA DE EF FD : Space.Line}
    {r : Z} {s : W} (T : Space.formTriangle a b c AB BC CA)
    (T' : Space.formTriangle d e f DE EF FD) (x : seg a b ∶ seg d e ∷ r ∶ s)
    (y : seg b c ∶ seg e f ∷ r ∶ s) (z : seg c a ∶ seg f d ∷ r ∶ s) :
    SimilarTri a b c d e f :=
  similarTri_of_sides a b c d e f AB BC CA DE EF FD
    ⟨T, T', (x.trans y.symm).alt, (y.trans z.symm).alt⟩

/-- Pyramids on polygons, the pyramids on the triangles about `v 0`, `w 0` each to each
in the cubed ratio of `r : s`: so are the wholes [Prop. 5.12]. -/
theorem cubed_sum {t u : Space.Point} {v w : ℕ → Space.Point} {r : Z} {s : W} (n : ℕ)
    (h : ∀ k, k ≤ n → CubedRatio' (pyramid (v 0) (v (k + 1)) (v (k + 2)) t)
      (pyramid (w 0) (w (k + 1)) (w (k + 2)) u) r s) :
    CubedRatio' (pyramidOn t n v) (pyramidOn u n w) r s := by
  have base := h 0 (Nat.zero_le n)
  obtain ⟨hp, hq, hr, hs, -⟩ := id base
  -- the ratios are the same
  have same : ∀ k, k ≤ n → pyramid (v 0) (v (k + 1)) (v (k + 2)) t ∶
      pyramid (w 0) (w (k + 1)) (w (k + 2)) u ∷ pyramid (v 0) (v 1) (v 2) t ∶
      pyramid (w 0) (w 1) (w 2) u := fun k hk =>
    CubedRatio'.same (h k hk) base (Proportional.refl hr hs)
  have sum : ∀ k, k ≤ n → (⟨sfan t v (k + 1)⟩ : Sized Volume) ∶
      (⟨sfan u w (k + 1)⟩ : Sized Volume) ∷ pyramid (v 0) (v 1) (v 2) t ∶
      pyramid (w 0) (w 1) (w 2) u := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Proportional.of_size (Proportional.refl hp hq) ?_ ?_ rfl rfl
      · show Space.volume _ _ _ _ = sfan t v 1
        simp only [sfan, zero_add]
      · show Space.volume _ _ _ _ = sfan u w 1
        simp only [sfan, zero_add]
    | succ k ih =>
      intro hk
      exact Proportional.add (ih (by omega)) (same (k + 1) hk) rfl rfl
  exact cubed_congr base (Proportional.of_size (sum n le_rfl).symm rfl rfl rfl rfl)

end

/--
Corollary to 12.8: similar pyramids having polygonal bases are in the cubed ratio of
their corresponding sides. The pyramids `t`, `u` on the polygons `v`, `w` are divided into
the pyramids on the triangles about `v 0`, `w 0`. The triangles are similar [Prop. 6.20,
`fan_similar`], and the sides of the polygons, the straight lines from `v 0`, `w 0` and
those to the apexes are all in the ratio of `v 0 v 1` to `w 0 w 1`; so the planes through
the apexes are similar too [Prop. 6.5], and the pyramids (Def. 11.9), which are thus in
the cubed ratio of their sides [Prop. 12.8]. And as one is to one, so all to all
[Prop. 5.12]. Missed by Euclid: that the planes dividing the pyramids are similar.
-/
theorem proposition_8_corollary : ∀ (n : ℕ) (v w : ℕ → Space.Point) (v' w' : ℕ → Point)
    (L M : ℕ → Line) (t u : Space.Point) (π ρ : Space.Plane),
    PolygonOn π n v v' L ∧ PolygonOn ρ n w w' M ∧ ¬ t.onPlane π ∧ ¬ u.onPlane ρ ∧
    SimilarPyramidsOn t v v' u w w' →
    CubedRatio' (pyramidOn t n v) (pyramidOn u n w) (seg (v 0) (v 1))
      (seg (w 0) (w 1)) := by
  rintro n v w v' w' L M t u π ρ ⟨P, Q, ht, hu, hs, hf⟩
  have F := fan_similar P.1 Q.1 hs
  have R := sides_ratio hs
  have dv : ∀ i j, |(v' i─v' j)| = Space.dist (v i) (v j) := fun i j =>
    (Space.over_dist π _ _ _ _ ⟨P.2 i, P.2 j⟩).symm
  have dw : ∀ i j, |(w' i─w' j)| = Space.dist (w i) (w j) := fun i j =>
    (Space.over_dist ρ _ _ _ _ ⟨Q.2 i, Q.2 j⟩).symm
  -- the sides of the polygons, and the straight lines to the apexes, in one ratio
  have Rs : ∀ i, seg (v i) (v (i + 1)) ∶ seg (w i) (w (i + 1)) ∷ seg (v 0) (v 1) ∶
      seg (w 0) (w 1) := fun i =>
    Proportional.of_size (R i) (dv _ _) (dw _ _) (dv 0 1) (dw 0 1)
  have E : ∀ i, seg (v (i + 1)) t ∶ seg (w (i + 1)) u ∷ seg (v 0) (v 1) ∶
      seg (w 0) (w 1) := fun i => (hf i).2.2.2.1.alt.symm.trans (Rs i)
  have E₀ : seg t (v 0) ∶ seg u (w 0) ∷ seg (v 0) (v 1) ∶ seg (w 0) (w 1) :=
    (hf 0).2.2.2.2.2.alt
  apply cubed_sum
  intro k hk
  -- the straight lines from `v 0`, `w 0` [Prop. 6.20]
  obtain ⟨A, B, A', B', -, -, -, q₁, -, q₃⟩ := F k hk
  have D₁' := q₁.alt.trans (R (k + 1))
  have D₁ : seg (v 0) (v (k + 1)) ∶ seg (w 0) (w (k + 1)) ∷ seg (v 0) (v 1) ∶
      seg (w 0) (w 1) := Proportional.of_size D₁' (dv _ _) (dw _ _) (dv 0 1) (dw 0 1)
  have D₂ : seg (v (k + 2)) (v 0) ∶ seg (w (k + 2)) (w 0) ∷ seg (v 0) (v 1) ∶
      seg (w 0) (w 1) :=
    Proportional.of_size (q₃.alt.trans D₁') (dv _ _) (dw _ _) (dv 0 1) (dw 0 1)
  have D₂' : seg (v 0) (v (k + 2)) ∶ seg (w 0) (w (k + 2)) ∷ seg (v 0) (v 1) ∶
      seg (w 0) (w 1) :=
    Proportional.of_size D₂ (Space.dist_symm _ _) (Space.dist_symm _ _) rfl rfl
  -- the pyramids on the triangles
  obtain ⟨S, -⟩ := base_triangle (P.1.2.2.1 (k + 1))
    (off_of_sameSide _ _ _ (P.1.side₁ hk)) (P.2 0) (P.2 (k + 1)) (P.2 (k + 2)) ht
  obtain ⟨S', -⟩ := base_triangle (Q.1.2.2.1 (k + 1))
    (off_of_sameSide _ _ _ (Q.1.side₁ hk)) (Q.2 0) (Q.2 (k + 1)) (Q.2 (k + 2)) hu
  obtain ⟨AB, BC, CA, AD, BD, CD, T₁, T₂, T₃, -⟩ := pyramid_faces _ _ _ _ S
  obtain ⟨EF, FG, GE, EH, FH, GH, T₁', T₂', T₃', -⟩ := pyramid_faces _ _ _ _ S'
  have sim : SimilarPyramids (v 0) (v (k + 1)) (v (k + 2)) t (w 0) (w (k + 1))
      (w (k + 2)) u :=
    ⟨similarTri_of_ratio T₁ T₁' D₁ (Rs (k + 1)) D₂,
      similarTri_of_ratio T₂ T₂' D₁ (E k) E₀, hf (k + 1),
      similarTri_of_ratio T₃ T₃' D₂' (E (k + 1)) E₀⟩
  exact cubed_of_same (proposition_8 _ _ _ _ _ _ _ _ ⟨S, S', sim⟩) D₁

end Elements.Book12
