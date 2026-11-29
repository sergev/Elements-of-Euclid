import Elements.Book12.Prop03

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The straight line joining the middles `e`, `g` of two sides of a triangle is parallel
to the third [Prop. 6.2]. -/
theorem midline_parallel : ∀ (a b c e g : Point) (AB BC CA EG : Line),
    formTriangle a b c AB BC CA ∧ between a e b ∧ |(a─e)| = |(e─b)| ∧ between a g c ∧
    |(a─g)| = |(g─c)| ∧ e.onLine EG ∧ g.onLine EG → ¬ EG.intersectsLine BC := by
  rintro a b c e g AB BC CA EG ⟨T, he, he', hg, hg', h₁, h₂⟩
  exact proposition_2' a b c e g AB BC CA EG
    ⟨T, he, hg, h₁, h₂, Proportional.of_equals (size_segment_pos.mpr (by euclid_finish))
      (size_segment_pos.mpr (by euclid_finish)) (by show |(b─e)| = |(e─a)|; euclid_finish)
      (by show |(c─g)| = |(g─a)|; euclid_finish)⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `midline_parallel` for a triangle in space. -/
theorem face_parallel : ∀ (x y z p r : Space.Point) (XY YZ ZX PR : Space.Line),
    Space.formTriangle x y z XY YZ ZX ∧ Space.between x p y ∧
    Space.dist x p = Space.dist p y ∧ Space.between x r z ∧
    Space.dist x r = Space.dist r z ∧ p.onLine PR ∧ r.onLine PR → Parallel PR YZ := by
  rintro x y z p r XY YZ ZX PR ⟨T, hp, hp', hr, hr', h₁, h₂⟩
  obtain ⟨π, hx, hy, hz⟩ := Space.plane_from_points x y z
  have hpr : p ≠ r := by euclid_finish
  have hPR : PR.inPlane π := Space.line_in_plane p r PR π (by euclid_finish)
  have hYZ : YZ.inPlane π := Space.line_in_plane y z YZ π (by euclid_finish)
  have hne : PR ≠ YZ := by euclid_finish
  refine ⟨π, hPR, hYZ, ?_⟩
  euclid_apply Space.pull_point x π as x'
  euclid_apply Space.pull_point y π as y'
  euclid_apply Space.pull_point z π as z'
  euclid_apply Space.pull_point p π as p'
  euclid_apply Space.pull_point r π as r'
  euclid_apply Space.pull_line XY π as XY'
  euclid_apply Space.pull_line YZ π as YZ'
  euclid_apply Space.pull_line ZX π as ZX'
  euclid_apply Space.pull_line PR π as PR'
  have := midline_parallel x' y' z' p' r' XY' YZ' ZX' PR' (by euclid_finish)
  exact push_parallel PR YZ PR' YZ' π (by euclid_finish)

/-! The solid on a prism of the cut pyramid -/

/-- The parallelepiped turned a quarter round on its base. -/
theorem _root_.Elements.Book11.Parallelepiped.rot' {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) :
    Parallelepiped d a b c h e f g π₁ π₂ τ₁ τ₂ σ₂ σ₁ := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  exact ⟨hπ, hτ, fun p h₁ h₂ => hσ p h₂ h₁, d₁, a₁, b₁, c₁, h₂, e₂, f₂, g₂,
    dτ, aτ, eτ, hτ', cτ, bτ, fτ, gτ, dσ, cσ, gσ, hσ', aσ, bσ, fσ, eσ⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The diameters of the base of a parallelepiped cut one another [Prop. 11.16]. -/
theorem _root_.Elements.Book11.Parallelepiped.cross {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) (hab : a ≠ b) (hdc : d ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) :
    ∃ o : Space.Point, Space.between a o c ∧ Space.between b o d := by
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ',
    aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b hab
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c hdc
  obtain ⟨AD, hA', hD'⟩ := Space.line_from_points a d had
  obtain ⟨BC, hB', hC'⟩ := Space.line_from_points b c hbc
  obtain ⟨_, _, _, p₁⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, p₂⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  exact pgram_space a b d c AB DC AD BC π₁ ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, hA, hB, hD, hC, hA', hD', hB', hC', hab, p₁, p₂⟩

/-- Two points beyond `fg` from `c`, each joined to `c` across `fg`, with equal straight
lines to `f` and to `g`, are the same [Prop. 1.7]. -/
theorem fourth_unique_plane : ∀ (c f g e e' o o' : Point) (FG : Line),
    distinctPointsOnLine f g FG ∧ ¬ c.onLine FG ∧ between c o e ∧ between f o g ∧
    between c o' e' ∧ between f o' g ∧ |(f─e)| = |(f─e')| ∧ |(g─e)| = |(g─e')| →
    e = e' := by
  rintro c f g e e' o o' FG ⟨hFG, hc, h₁, h₂, h₃, h₄, d₁, d₂⟩
  by_contra hne
  obtain ⟨FE, hFE⟩ := line_from_points f e (by euclid_finish)
  obtain ⟨GE, hGE⟩ := line_from_points e g (by euclid_finish)
  obtain ⟨FE', hFE'⟩ := line_from_points f e' (by euclid_finish)
  obtain ⟨GE', hGE'⟩ := line_from_points e' g (by euclid_finish)
  exact Elements.Book1.proposition_7 f g e e' FG FE GE FE' GE' (by euclid_finish)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `fourth_unique_plane` in space: the fourth angle of a parallelogram is one point. -/
theorem fourth_unique : ∀ (c f g e e' o o' : Space.Point) (FG : Space.Line),
    f.onLine FG ∧ g.onLine FG ∧ f ≠ g ∧ ¬ c.onLine FG ∧ Space.between c o e ∧
    Space.between f o g ∧ Space.between c o' e' ∧ Space.between f o' g ∧
    Space.dist f e = Space.dist f e' ∧ Space.dist g e = Space.dist g e' → e = e' := by
  rintro c f g e e' o o' FG ⟨hf, hg, hfg, hc, h₁, h₂, h₃, h₄, d₁, d₂⟩
  obtain ⟨π, hFG, hcπ⟩ := Space.plane_from_line FG c
  euclid_apply Space.pull_point c π as c₀
  euclid_apply Space.pull_point f π as f₀
  euclid_apply Space.pull_point g π as g₀
  euclid_apply Space.pull_point o π as o₀
  euclid_apply Space.pull_point o' π as o₁
  euclid_apply Space.pull_point e π as e₀
  euclid_apply Space.pull_point e' π as e₁
  euclid_apply Space.pull_line FG π as FG₀
  have := fourth_unique_plane c₀ f₀ g₀ e₀ e₁ o₀ o₁ FG₀ (by euclid_finish)
  euclid_finish


/-- A straight line produced stays in the plane. -/
theorem plane_of_between : ∀ (x y z : Space.Point) (π : Space.Plane),
    Space.between x y z ∧ x.onPlane π ∧ y.onPlane π → z.onPlane π := by
  rintro x y z π ⟨h, hx, hy⟩
  obtain ⟨N, n₁, n₂⟩ := Space.line_from_points x y (by euclid_finish)
  have := Space.line_in_plane x y N π (by euclid_finish)
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/--
The two prisms of the cut pyramid (12.3) are together the parallelepiped on the
parallelogram `gcfe` of the base with the side `cl`: it is completed on the solid angle
at `c` [`complete_solid`], its angles opposite `c` in the faces are `e`, `k`, `h`
[`fourth_unique`], and the plane through `gf`, `hk` cuts it in half [Prop. 11.28].
-/
theorem cut_solid : ∀ (a b c d e f g h k l : Space.Point), SolidAngle d a b c ∧
    Space.between a e b ∧ Space.dist a e = Space.dist e b ∧
    Space.between b f c ∧ Space.dist b f = Space.dist f c ∧
    Space.between a g c ∧ Space.dist a g = Space.dist g c ∧
    Space.between a h d ∧ Space.dist a h = Space.dist h d ∧
    Space.between b k d ∧ Space.dist b k = Space.dist k d ∧
    Space.between c l d ∧ Space.dist c l = Space.dist l d →
    ∃ (m : Space.Point) (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
      Parallelepiped g c f e h l k m π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ a.onPlane π₁ ∧ b.onPlane π₁ ∧
      c.onPlane π₁ ∧ size (solid g c f e h l k m) =
        size (prism k f b h g e) + size (prism g f c h k l) := by
  rintro a b c d e f g h k l ⟨S, he, he', hf, hf', hg, hg', hh, hh', hk, hk', hl, hl'⟩
  obtain ⟨AB, BC, CA, AD, BD, CD, T₁, T₂, T₃, T₄⟩ := pyramid_faces a b c d S
  have hf_s := (Space.between_symm b f c hf).1
  have hg_s := (Space.between_symm a g c hg).1
  have sy : ∀ x y : Space.Point, Space.dist x y = Space.dist y x := Space.dist_symm
  have hf'_s : Space.dist c f = Space.dist f b := by linarith [sy c f, sy f b]
  have hg'_s : Space.dist c g = Space.dist g a := by linarith [sy c g, sy g a]
  -- the faces about `c`, with the straight lines joining the middles of their sides
  obtain ⟨x₁, x₂, x₃, -, -, -, -, -, -, -, o₁, p₁, q₁⟩ :=
    face_midpoints c a b g e f CA AB BC ⟨tri_rot (tri_rot T₁), hg_s, hg'_s, he, he',
      hf_s, hf'_s⟩
  obtain ⟨y₁, y₂, y₃, -, -, -, -, -, -, -, o₂, p₂, q₂⟩ :=
    face_midpoints c b d f k l BC BD CD ⟨tri_swap T₄, hf_s, hf'_s, hk, hk', hl, hl'⟩
  obtain ⟨z₁, z₂, z₃, -, -, -, -, -, -, -, o₃, p₃, q₃⟩ :=
    face_midpoints c a d g h l CA AD CD ⟨tri_swap T₃, hg_s, hg'_s, hh, hh', hl, hl'⟩
  -- the solid angle at `c`, and the solid completed on it
  have SA : SolidAngle c f g l := by
    intro π hc hfπ hgπ hlπ
    have hb := plane_of_between c f b π ⟨hf_s, hc, hfπ⟩
    have ha := plane_of_between c g a π ⟨hg_s, hc, hgπ⟩
    have hd := plane_of_between c l d π ⟨hl, hc, hlπ⟩
    exact S π hd ha hb hc
  obtain ⟨c', f', m, h', π₁, π₂, σ₁, σ₂, τ₁, τ₂, P⟩ := complete_solid c f g l SA
  have ncf : c ≠ f := (Space.between_symm b f c hf).2.2.2.1.symm
  have ncg : c ≠ g := (Space.between_symm a g c hg).2.2.2.1.symm
  have ncl : c ≠ l := (Space.between_symm c l d hl).2.1
  have nfg : f ≠ g := ne_of_dist_pos (by
    rw [sy f g, x₁]; exact dist_pos (Space.between_symm a e b he).2.1)
  have nfl : f ≠ l := ne_of_dist_pos (by
    rw [y₁]; exact dist_pos (Space.between_symm b k d hk).2.1)
  have ngl : g ≠ l := ne_of_dist_pos (by
    rw [z₁]; exact dist_pos (Space.between_symm a h d hh).2.1)
  -- its angle opposite `c` in the base is `e`
  have F₁ := P.face
  have hgc' : g ≠ c' := ne_of_dist_pos (by rw [← F₁.1]; exact dist_pos ncf)
  have hfc' : f ≠ c' := ne_of_dist_pos (by rw [← F₁.2]; exact dist_pos ncg)
  obtain ⟨u₁, r₁, r₁'⟩ := P.cross ncf hgc' ncg hfc'
  obtain ⟨FG, m₁, m₂⟩ := Space.line_from_points f g nfg
  have e₁ : e = c' := fourth_unique c f g e c' o₁ u₁ FG ⟨m₁, m₂, nfg,
    fun hc => SA.off_line FG hc m₁ m₂, p₁, (Space.between_symm g o₁ f q₁).1, r₁, r₁',
    by linarith [sy f e, F₁.2], by linarith [F₁.1]⟩
  subst e₁
  -- in the face `bcd` it is `k`
  have P₁ := P.turn₁
  have F₂ := P₁.face
  have hlf' : l ≠ f' := ne_of_dist_pos (by rw [← F₂.1]; exact dist_pos ncf)
  have hff' : f ≠ f' := ne_of_dist_pos (by rw [← F₂.2]; exact dist_pos ncl)
  obtain ⟨u₂, r₂, r₂'⟩ := P₁.cross ncf hlf' ncl hff'
  obtain ⟨FL, n₁, n₂⟩ := Space.line_from_points f l nfl
  have e₂ : k = f' := fourth_unique c f l k f' o₂ u₂ FL ⟨n₁, n₂, nfl,
    fun hc => SA.swap₂.off_line FL hc n₁ n₂, p₂, q₂, r₂, r₂',
    by linarith [F₂.2], by linarith [sy l k, F₂.1]⟩
  subst e₂
  -- in the face `acd` it is `h`
  have P₂ := P.turn₂.turn₁
  have F₃ := P₂.face
  have hlh' : l ≠ h' := ne_of_dist_pos (by rw [← F₃.1]; exact dist_pos ncg)
  have hgh' : g ≠ h' := ne_of_dist_pos (by rw [← F₃.2]; exact dist_pos ncl)
  obtain ⟨u₃, r₃, r₃'⟩ := P₂.cross ncg hlh' ncl hgh'
  obtain ⟨GL, k₁, k₂⟩ := Space.line_from_points g l ngl
  have e₃ : h = h' := fourth_unique c g l h h' o₃ u₃ GL ⟨k₁, k₂, ngl,
    fun hc => SA.swap₁.swap₂.off_line GL hc k₁ k₂, p₃, q₃, r₃, r₃',
    by linarith [F₃.2], by linarith [sy l h, F₃.1]⟩
  subst e₃
  -- cut by the plane through `gf`, `hk`, it is twice the prism on `gfc` [Prop. 11.28]
  have P' := P.rot'
  obtain ⟨-, h₂₈, h₂₈'⟩ := proposition_28 g c f e h l k m π₁ π₂ τ₁ τ₂ σ₂ σ₁ P'
  have sw := prism_swap₂ g f c h k l o₂ ⟨q₂, p₂⟩
  have p3 := (proposition_3 a b c d e f g h k l
    ⟨S, he, he', hf, hf', hg, hg', hh, hh', hk, hk', hl, hl'⟩).2.2.2.1
  exact ⟨m, π₁, π₂, τ₁, τ₂, σ₂, σ₁, P',
    plane_of_between c g a π₁ ⟨hg_s, P'.2.2.2.2.1, P'.2.2.2.1⟩,
    plane_of_between c f b π₁ ⟨hf_s, P'.2.2.2.2.1, P'.2.2.2.2.2.1⟩, P'.2.2.2.2.1,
    by linarith⟩

/-! Cutting again: the middles, the pyramid at an angle, heights and bases -/

/-- A straight line of space is cut in half [Prop. 1.10]. -/
theorem exists_mid : ∀ (a b : Space.Point), a ≠ b →
    ∃ m : Space.Point, Space.between a m b ∧ Space.dist a m = Space.dist m b := by
  intro a b hab
  obtain ⟨L, ha, hb⟩ := Space.line_from_points a b hab
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_line L π as L'
  obtain ⟨m', h₁, h₂⟩ := Elements.Book1.proposition_10 a' b' L' (by euclid_finish)
  obtain ⟨m, om⟩ := Space.push_point m' π
  exact ⟨m, by euclid_finish, by euclid_finish⟩

open Classical in
/-- The middle of the straight line `ab`. -/
noncomputable def mid (a b : Space.Point) : Space.Point :=
  if h : a ≠ b then (exists_mid a b h).choose else a

theorem mid_spec {a b : Space.Point} (h : a ≠ b) :
    Space.between a (mid a b) b ∧ Space.dist a (mid a b) = Space.dist (mid a b) b := by
  unfold mid
  split
  · exact (exists_mid a b ‹_›).choose_spec
  · contradiction

/-- The pyramid cut off at the angle `a` has its angles not in one plane. -/
theorem corner_solid : ∀ (a b c d e g h : Space.Point), SolidAngle d a b c ∧
    Space.between a e b ∧ Space.between a g c ∧ Space.between a h d →
    SolidAngle h a e g := by
  rintro a b c d e g h ⟨S, he, hg, hh⟩ π hπ ha heπ hgπ
  exact S π (plane_of_between a h d π ⟨hh, ha, hπ⟩) ha
    (plane_of_between a e b π ⟨he, ha, heπ⟩) (plane_of_between a g c π ⟨hg, ha, hgπ⟩)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The middle `h` of a straight line `ad` from the plane `π` to the apex `d` is at half
the height: the perpendicular from `h` is parallel to that from `d` [Props. 6.2, 11.8],
and half of it. -/
theorem half_height : ∀ (a d h : Space.Point) (π : Space.Plane) (t : ℝ),
    ApexHeight d π t ∧ a.onPlane π ∧ Space.between a h d ∧
    Space.dist a h = Space.dist h d → ApexHeight h π (t / 2) := by
  rintro a d h π t ⟨⟨q, R, rfl⟩, ha, hh, hh'⟩
  have hdπ : ¬ d.onPlane π := R.2.1
  have s := dist_between a h d hh
  by_cases hqa : q = a
  · subst hqa
    obtain ⟨L, l₁, l₂⟩ := Space.line_from_points d q (fun e => hdπ (e ▸ ha))
    have := RightToPlane.of_on_line d q h L π ⟨R, l₁, l₂, by euclid_finish,
      (Space.between_symm q h d hh).2.1.symm⟩
    exact ⟨q, this, by linarith [Space.dist_symm h q, Space.dist_symm d q]⟩
  · obtain ⟨n, hn, hn'⟩ := exists_mid a q (Ne.symm hqa)
    obtain ⟨j, hj, hj'⟩ := exists_mid d q (fun e => hdπ (e ▸ R.1))
    obtain ⟨AD, l₁, l₂⟩ := Space.line_from_points a d (fun e => hdπ (e ▸ ha))
    obtain ⟨DQ, l₃, l₄⟩ := Space.line_from_points d q (fun e => hdπ (e ▸ R.1))
    obtain ⟨QA, l₅, l₆⟩ := Space.line_from_points q a hqa
    have hQA : QA.inPlane π := Space.line_in_plane q a QA π ⟨hqa, l₅, l₆, R.1, ha⟩
    have T : Space.formTriangle a d q AD DQ QA := by
      have : ¬ d.onLine QA := fun h' => hdπ (by euclid_finish)
      euclid_finish
    have hnπ : n.onPlane π := Space.between_on_plane a n q π ⟨hn, ha, R.1⟩
    have hhπ : ¬ h.onPlane π := fun h' => hdπ (plane_of_between a h d π ⟨hh, ha, h'⟩)
    obtain ⟨HN, l₇, l₈⟩ := Space.line_from_points h n (fun e => hhπ (e ▸ hnπ))
    have par := face_parallel a d q h n AD DQ QA HN ⟨T, hh, hh', hn, hn', l₇, l₈⟩
    obtain ⟨d₁, -⟩ := face_midpoints a d q h j n AD DQ QA ⟨T, hh, hh', hj, hj', hn, hn'⟩
    have R' := proposition_8 d q h n DQ HN π ⟨par.symm, R, l₃, l₄, l₇, l₈, hnπ,
      fun e => hhπ (e ▸ hnπ)⟩
    have s' := dist_between d j q hj
    exact ⟨n, R', by linarith⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A triangle is four times the triangle cut off at an angle by the straight line
joining the middles of the sides: the four triangles of `midpoints` together. -/
theorem quarter : ∀ (a b c e f g : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA ∧ between a e b ∧ |(a─e)| = |(e─b)| ∧ between b f c ∧
    |(b─f)| = |(f─c)| ∧ between a g c ∧ |(a─g)| = |(g─c)| →
    Triangle.area △a:b:c = Triangle.area △g:f:c + Triangle.area △g:f:c +
      Triangle.area △g:f:c + Triangle.area △g:f:c := by
  rintro a b c e f g AB BC CA ⟨T, he, he', hf, hf', hg, hg'⟩
  obtain ⟨-, -, -, -, -, -, a₁, a₂, a₃, -, -⟩ :=
    midpoints a b c e f g AB BC CA ⟨T, he, he', hf, hf', hg, hg'⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o, ho₁, ho₂⟩ :=
    midpoints b a c e g f AB CA BC (by euclid_finish)
  obtain ⟨BG, hBG⟩ := line_from_points b g (by euclid_finish)
  obtain ⟨EF, hEF⟩ := line_from_points e f (by euclid_finish)
  have n₁ : ¬ e.onLine BG := by euclid_finish
  have n₂ : ¬ f.onLine BG := by euclid_finish
  have n₃ : ¬ b.onLine EF := by euclid_finish
  have n₄ : ¬ g.onLine EF := by euclid_finish
  have s₁ : Triangle.area △a:g:b + Triangle.area △b:g:c = Triangle.area △a:b:c := by
    euclid_apply (sum_areas_if a c g b CA)
    euclid_finish
  have s₂ : Triangle.area △a:e:g + Triangle.area △g:e:b = Triangle.area △a:g:b := by
    euclid_apply (sum_areas_if a b e g AB)
    euclid_finish
  have s₃ : Triangle.area △b:f:g + Triangle.area △g:f:c = Triangle.area △b:g:c := by
    euclid_apply (sum_areas_if b c f g BC)
    euclid_finish
  have s₄ : Triangle.area △g:e:b + Triangle.area △b:f:g =
      Triangle.area △e:b:f + Triangle.area △e:f:g := by
    euclid_apply (sum_areas_if b g o e BG)
    euclid_apply (sum_areas_if b g o f BG)
    euclid_apply (sum_areas_if e f o b EF)
    euclid_apply (sum_areas_if e f o g EF)
    euclid_finish
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `quarter` for a triangle in space. -/
theorem face_quarter : ∀ (a b c e f g : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.between a e b ∧
    Space.dist a e = Space.dist e b ∧ Space.between b f c ∧
    Space.dist b f = Space.dist f c ∧ Space.between a g c ∧
    Space.dist a g = Space.dist g c →
    Space.area a b c = Space.area g f c + Space.area g f c + Space.area g f c +
      Space.area g f c := by
  euclid_intros
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply Space.pull_point e π as e'
  euclid_apply Space.pull_point f π as f'
  euclid_apply Space.pull_point g π as g'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply Space.pull_line BC π as BC'
  euclid_apply Space.pull_line CA π as CA'
  have h := quarter a' b' c' e' f' g' AB' BC' CA' (by euclid_finish)
  euclid_finish

/-- The middles of the sides of a pyramid, as 12.3 takes them. -/
theorem mids {a b c d : Space.Point} (S : SolidAngle d a b c) :
    SolidAngle d a b c ∧
    Space.between a (mid a b) b ∧ Space.dist a (mid a b) = Space.dist (mid a b) b ∧
    Space.between b (mid b c) c ∧ Space.dist b (mid b c) = Space.dist (mid b c) c ∧
    Space.between a (mid a c) c ∧ Space.dist a (mid a c) = Space.dist (mid a c) c ∧
    Space.between a (mid a d) d ∧ Space.dist a (mid a d) = Space.dist (mid a d) d ∧
    Space.between b (mid b d) d ∧ Space.dist b (mid b d) = Space.dist (mid b d) d ∧
    Space.between c (mid c d) d ∧ Space.dist c (mid c d) = Space.dist (mid c d) d := by
  have n₁ : a ≠ b := S.swap₀.swap₁.ne
  have n₂ : b ≠ c := S.swap₀.swap₁.swap₀.swap₂.swap₁.ne
  have n₃ : a ≠ c := S.swap₀.swap₁.swap₂.swap₁.ne
  have n₄ : a ≠ d := S.ne.symm
  have n₅ : b ≠ d := S.swap₁.ne.symm
  have n₆ : c ≠ d := S.swap₂.swap₁.ne.symm
  exact ⟨S, (mid_spec n₁).1, (mid_spec n₁).2, (mid_spec n₂).1, (mid_spec n₂).2,
    (mid_spec n₃).1, (mid_spec n₃).2, (mid_spec n₄).1, (mid_spec n₄).2, (mid_spec n₅).1,
    (mid_spec n₅).2, (mid_spec n₆).1, (mid_spec n₆).2⟩

/-- The two prisms of 12.3 in the pyramid `abcd`, together. -/
noncomputable def prisms₁ (a b c d : Space.Point) : ℝ :=
  size (prism (mid b d) (mid b c) b (mid a d) (mid a c) (mid a b)) +
    size (prism (mid a c) (mid b c) c (mid a d) (mid b d) (mid c d))

/-- All the prisms in the pyramid `abcd` cut `n` times as 12.3 cuts it. The two pyramids
left by a cut are equal and similar (12.3) and are cut alike: the prisms of the pyramid
at `d` are counted with those of the pyramid at `a`, twice. -/
noncomputable def prismsIn : ℕ → Space.Point → Space.Point → Space.Point → Space.Point → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, a, b, c, d => prisms₁ a b c d + 2 * prismsIn n a (mid a b) (mid a c) (mid a d)

/-- All the prisms in a pyramid cut `n` times, as a figure: a volume. -/
structure Prisms where
  n : ℕ
  a : Space.Point
  b : Space.Point
  c : Space.Point
  d : Space.Point

/-- The prisms in the pyramid `abcd` cut `n` times. -/
abbrev prisms (n : ℕ) (a b c d : Space.Point) : Prisms := ⟨n, a, b, c, d⟩

noncomputable instance : Figure Prisms Volume := ⟨fun p => prismsIn p.n p.a p.b p.c p.d⟩

/-- A magnitude of a given size, as a figure: for the sums of Prop. 5.12. -/
structure Sized (K : Type) where
  val : ℝ

instance {K : Type} [Magnitude K] [Kind K] : Figure (Sized K) K := ⟨Sized.val⟩

set_option maxHeartbeats 1000000 in
/--
Lemma to 12.4: for two pyramids of the same height cut as in 12.3, as base is to base, so
are the two prisms of one to the two prisms of the other. The prisms of each are a
parallelepiped on half the base, of half the height (`cut_solid`, `half_height`), and
parallelepipeds of the same height are as their bases [Prop. 11.32].
-/
theorem proposition_4_lemma : ∀ (a b c d a' b' c' d' : Space.Point) (π π' : Space.Plane)
    (t : ℝ), SolidAngle d a b c ∧ SolidAngle d' a' b' c' ∧
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a'.onPlane π' ∧ b'.onPlane π' ∧
    c'.onPlane π' ∧ ApexHeight d π t ∧ ApexHeight d' π' t →
    tri a b c ∶ tri a' b' c' ∷ prisms 1 a b c d ∶ prisms 1 a' b' c' d' := by
  rintro a b c d a' b' c' d' π π' t ⟨S, S', ha, hb, hc, ha', hb', hc', H, H'⟩
  have key : ∀ (a b c d : Space.Point) (π : Space.Plane), SolidAngle d a b c →
      a.onPlane π → b.onPlane π → c.onPlane π → ApexHeight d π t →
      ∃ (m : Space.Point) (π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
        Parallelepiped (mid a c) c (mid b c) (mid a b) (mid a d) (mid c d) (mid b d) m
          π π₂ σ₁ σ₂ τ₁ τ₂ ∧ Height π₂ π (t / 2) ∧
        size (solid (mid a c) c (mid b c) (mid a b) (mid a d) (mid c d) (mid b d) m) =
          size (prisms 1 a b c d) ∧
        size (tri a b c) = size (pgram (mid a c) c (mid b c) (mid a b)) +
          size (pgram (mid a c) c (mid b c) (mid a b)) := by
    intro a b c d π S ha hb hc H
    have M := mids S
    obtain ⟨-, he, he', hf, hf', hg, hg', hh, hh', hk, hk', hl, hl'⟩ := mids S
    obtain ⟨m, π₁, π₂, σ₁, σ₂, τ₁, τ₂, P, ha₁, hb₁, hc₁, hsz⟩ :=
      cut_solid a b c d _ _ _ _ _ _ M
    obtain ⟨AB, BC, CA, AD, BD, CD, T₁, -, -, -⟩ := pyramid_faces a b c d S
    have e : π₁ = π := Space.plane_unique a b c AB π₁ π ⟨T₁.2.2.1, T₁.1, T₁.2.1,
      fun h => T₁.2.2.2.2.2.2.2.2.2 (Space.line_unique a c CA AB
        ⟨S.swap₀.swap₁.swap₂.swap₁.ne, T₁.2.2.2.2.2.2.1, T₁.2.2.2.2.2.1, T₁.1, h⟩),
      ha₁, hb₁, hc₁, ha, hb, hc⟩
    subst e
    obtain ⟨q, R, hq⟩ := half_height a d (mid a d) π₁ t ⟨H, ha, hh, hh'⟩
    obtain ⟨-, -, -, -, -, -, -, ar, -, -, -⟩ :=
      face_midpoints a b c _ _ _ AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
    have qu := face_quarter a b c _ _ _ AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
    refine ⟨m, π₂, σ₁, σ₂, τ₁, τ₂, P, ⟨mid a d, q, P.2.2.2.2.2.2.2.1, R, hq⟩, ?_, ?_⟩
    · rw [hsz]
      show _ = prisms₁ a b c d + 2 * 0
      unfold prisms₁
      ring
    · show Space.area a b c = _
      rw [size_pgram, qu]
      have s₁ := Space.area_symm_2 (mid a c) c (mid b c)
      have s₂ := Space.area_symm_1 (mid a b) (mid b c) (mid a c)
      have s₃ := Space.area_symm_1 (mid b c) (mid a c) (mid a b)
      have s₄ := Space.area_symm_2 (mid a c) (mid b c) (mid a b)
      linarith
  obtain ⟨m, π₂, σ₁, σ₂, τ₁, τ₂, P, Ht, hsz, har⟩ := key a b c d π S ha hb hc H
  obtain ⟨m', π₂', σ₁', σ₂', τ₁', τ₂', P', Ht', hsz', har'⟩ :=
    key a' b' c' d' π' S' ha' hb' hc' H'
  have h₃₂ := proposition_32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π π₂ σ₁ σ₂ τ₁ τ₂ π' π₂' σ₁'
    σ₂' τ₁' τ₂' (t / 2) ⟨P, P', Ht, Ht'⟩
  have r := Proportional.of_double h₃₂.1 h₃₂.2.1 har har'
  exact Proportional.of_size (r.symm.trans h₃₂) rfl rfl hsz hsz'

section
variable {X Y X' Y' : Type} {K : Type} [Magnitude K] [Kind K] [Figure X K] [Figure Y K]
  [Figure X' K] [Figure Y' K]

/-- Parts have the same ratio as their quadruples [Prop. 5.15]. -/
theorem Proportional.of_quadruple {p : X} {q : Y} {p' : X'} {q' : Y'} (hp : 0 < size p)
    (hq : 0 < size q) (h₁ : size p' = size p + size p + size p + size p)
    (h₂ : size q' = size q + size q + size q + size q) : p ∶ q ∷ p' ∶ q' := by
  have r₁ : p ∶ q ∷ (⟨size p + size p⟩ : Sized K) ∶ (⟨size q + size q⟩ : Sized K) :=
    Proportional.of_double hp hq rfl rfl
  have r₂ : (⟨size p + size p⟩ : Sized K) ∶ (⟨size q + size q⟩ : Sized K) ∷ p' ∶ q' :=
    Proportional.of_double r₁.2.2.1 r₁.2.2.2.1
      (by show size p' = (size p + size p) + (size p + size p); linarith)
      (by show size q' = (size q + size q) + (size q + size q); linarith)
  exact r₁.trans r₂

end

/--
If there are two pyramids of the same height, with triangles as bases, and each is
divided into two pyramids equal to one another and similar to the whole, and into two
equal prisms, then as the base of the one pyramid is to the base of the other, so are all
the prisms in the one pyramid to all the prisms, equal in number, in the other: for the
pyramids `abcd`, `a'b'c'd'` cut `n + 1` times. The pyramids left at `a`, `a'` have bases
a fourth of the bases, in the same ratio [Prop. 5.15], and the same height
(`half_height`): "similarly" is induction on the number of cuts, and all the leading are
to all the following as one to one [Prop. 5.12].
-/
theorem proposition_4 : ∀ (n : ℕ) (a b c d a' b' c' d' : Space.Point)
    (π π' : Space.Plane) (t : ℝ), SolidAngle d a b c ∧ SolidAngle d' a' b' c' ∧
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a'.onPlane π' ∧ b'.onPlane π' ∧
    c'.onPlane π' ∧ ApexHeight d π t ∧ ApexHeight d' π' t →
    tri a b c ∶ tri a' b' c' ∷ prisms (n + 1) a b c d ∶ prisms (n + 1) a' b' c' d' := by
  intro n
  induction n with
  | zero => exact proposition_4_lemma
  | succ n ih =>
    rintro a b c d a' b' c' d' π π' t ⟨S, S', ha, hb, hc, ha', hb', hc', H, H'⟩
    -- the prisms of the first cut
    have base := proposition_4_lemma a b c d a' b' c' d' π π' t
      ⟨S, S', ha, hb, hc, ha', hb', hc', H, H'⟩
    obtain ⟨-, he, he', hf, hf', hg, hg', hh, hh', -⟩ := mids S
    obtain ⟨-, je, je', jf, jf', jg, jg', jh, jh', -⟩ := mids S'
    obtain ⟨AB, BC, CA, -, -, -, T₁, -⟩ := pyramid_faces a b c d S
    obtain ⟨AB', BC', CA', -, -, -, T₁', -⟩ := pyramid_faces a' b' c' d' S'
    -- the pyramids left at `a`, `a'`: of the same height, on a fourth of the bases
    have corner := ih a (mid a b) (mid a c) (mid a d) a' (mid a' b') (mid a' c')
      (mid a' d') π π' (t / 2) ⟨corner_solid a b c d _ _ _ ⟨S, he, hg, hh⟩,
        corner_solid a' b' c' d' _ _ _ ⟨S', je, jg, jh⟩, ha,
        Space.between_on_plane a _ b π ⟨he, ha, hb⟩,
        Space.between_on_plane a _ c π ⟨hg, ha, hc⟩, ha',
        Space.between_on_plane a' _ b' π' ⟨je, ha', hb'⟩,
        Space.between_on_plane a' _ c' π' ⟨jg, ha', hc'⟩,
        half_height a d _ π t ⟨H, ha, hh, hh'⟩,
        half_height a' d' _ π' t ⟨H', ha', jh, jh'⟩⟩
    obtain ⟨-, -, -, -, -, -, -, -, ar, -⟩ :=
      face_midpoints a b c _ _ _ AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
    obtain ⟨-, -, -, -, -, -, -, -, ar', -⟩ :=
      face_midpoints a' b' c' _ _ _ AB' BC' CA' ⟨T₁', je, je', jf, jf', jg, jg'⟩
    have qu := face_quarter a b c _ _ _ AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
    have qu' := face_quarter a' b' c' _ _ _ AB' BC' CA' ⟨T₁', je, je', jf, jf', jg, jg'⟩
    have pos : 0 < Space.area a b c := base.1
    have pos' : 0 < Space.area a' b' c' := base.2.1
    have fourth : tri a (mid a b) (mid a c) ∶ tri a' (mid a' b') (mid a' c') ∷
        tri a b c ∶ tri a' b' c' :=
      Proportional.of_quadruple
        (by show 0 < Space.area a (mid a b) (mid a c); linarith)
        (by show 0 < Space.area a' (mid a' b') (mid a' c'); linarith)
        (by simp only [size_tri]; linarith) (by simp only [size_tri]; linarith)
    have c₁ := fourth.symm.trans corner
    -- all the prisms: those of the first cut, and those of the two pyramids left
    have s₁ : tri a b c ∶ tri a' b' c' ∷
        (⟨size (prisms 1 a b c d) +
          size (prisms (n + 1) a (mid a b) (mid a c) (mid a d))⟩ : Sized Volume) ∶
        (⟨size (prisms 1 a' b' c' d') +
          size (prisms (n + 1) a' (mid a' b') (mid a' c') (mid a' d'))⟩ : Sized Volume) :=
      (Proportional.add base.symm c₁.symm rfl rfl).symm
    refine (Proportional.add s₁.symm c₁.symm ?_ ?_).symm
    · show prisms₁ a b c d + 2 * prismsIn (n + 1) _ _ _ _ =
        (prisms₁ a b c d + 2 * 0) + prismsIn (n + 1) _ _ _ _ + prismsIn (n + 1) _ _ _ _
      ring
    · show prisms₁ a' b' c' d' + 2 * prismsIn (n + 1) _ _ _ _ =
        (prisms₁ a' b' c' d' + 2 * 0) + prismsIn (n + 1) _ _ _ _ +
          prismsIn (n + 1) _ _ _ _
      ring

end Elements.Book12
