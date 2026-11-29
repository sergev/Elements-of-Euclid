import Elements.Book12.Prop02

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! The sides of a triangle cut in half -/

/-- The straight lines joining the middles `e`, `f`, `g` of the sides `ab`, `bc`, `ca`
of a triangle are parallel to the sides [Prop. 6.2] and equal to their halves [Prop.
1.34], and the four triangles are equal [Prop. 1.8]; `af` and `eg` cut one another. -/
theorem midpoints : ∀ (a b c e f g : Point) (AB BC CA : Line),
    formTriangle a b c AB BC CA ∧ between a e b ∧ |(a─e)| = |(e─b)| ∧ between b f c ∧
    |(b─f)| = |(f─c)| ∧ between a g c ∧ |(a─g)| = |(g─c)| →
    |(e─g)| = |(b─f)| ∧ |(e─f)| = |(a─g)| ∧ |(f─g)| = |(a─e)| ∧
    ∠ a:e:g = ∠ a:b:c ∧ ∠ a:g:e = ∠ a:c:b ∧ ∠ e:a:g = ∠ b:a:c ∧
    Triangle.area △e:b:f = Triangle.area △g:f:c ∧
    Triangle.area △e:f:g = Triangle.area △g:f:c ∧
    Triangle.area △a:e:g = Triangle.area △g:f:c ∧
    (∀ M : Line, f.onLine M → g.onLine M → ¬ e.onLine M) ∧
    ∃ o : Point, between a o f ∧ between e o g := by
  rintro a b c e f g AB BC CA ⟨T, he, he', hf, hf', hg, hg'⟩
  obtain ⟨EG, hEG⟩ := line_from_points e g (by euclid_finish)
  obtain ⟨EF, hEF⟩ := line_from_points e f (by euclid_finish)
  obtain ⟨FG, hFG⟩ := line_from_points f g (by euclid_finish)
  have pos : ∀ x y : Point, x ≠ y → 0 < size (x─y) := fun x y h => size_segment_pos.mpr h
  -- the sides are cut proportionally: the joins are parallel to the sides [Prop. 6.2]
  have p₁ : ¬ EG.intersectsLine BC := proposition_2' a b c e g AB BC CA EG
    ⟨T, he, hg, hEG.1, hEG.2, Proportional.of_equals (pos b e (by euclid_finish))
      (pos c g (by euclid_finish)) (by show |(b─e)| = |(e─a)|; euclid_finish)
      (by show |(c─g)| = |(g─a)|; euclid_finish)⟩
  have p₂ : ¬ EF.intersectsLine CA := proposition_2' b a c e f AB CA BC EF
    ⟨by euclid_finish, by euclid_finish, hf, hEF.1, hEF.2,
      Proportional.of_equals (pos a e (by euclid_finish))
      (pos c f (by euclid_finish)) (by show |(a─e)| = |(e─b)|; euclid_finish)
      (by show |(c─f)| = |(f─b)|; euclid_finish)⟩
  have p₃ : ¬ FG.intersectsLine AB := proposition_2' c a b g f CA AB BC FG
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, hFG.2, hFG.1,
      Proportional.of_equals (pos a g (by euclid_finish))
      (pos b f (by euclid_finish)) (by show |(a─g)| = |(g─c)|; euclid_finish)
      (by show |(b─f)| = |(f─c)|; euclid_finish)⟩
  -- `ebfg`, `aefg` are parallelograms [Prop. 1.34]
  have q₁ := Elements.Book1.proposition_34' e b g f AB FG EG BC (by euclid_finish)
  have q₂ := Elements.Book1.proposition_34' a e g f AB FG CA EF (by euclid_finish)
  -- so the triangles have equal sides, and are equal [Props. 1.8, 1.4]
  have T₁ : formTriangle e a g AB CA EG := by euclid_finish
  have T₂ : formTriangle b e f AB EF BC := by euclid_finish
  have T₃ : formTriangle g a e CA AB EG := by euclid_finish
  have T₄ : formTriangle c g f CA FG BC := by euclid_finish
  have T₅ : formTriangle e f g EF FG EG := by euclid_finish
  have t₁ := Elements.Book1.proposition_8 e a g b e f AB CA EG AB EF BC
    (by euclid_finish)
  have t₁' := Elements.Book1.proposition_4 e a g b e f AB CA EG AB EF BC
    (by euclid_finish)
  have t₂ := Elements.Book1.proposition_8 g a e c g f CA AB EG CA FG BC
    (by euclid_finish)
  have t₂' := Elements.Book1.proposition_4 g a e c g f CA AB EG CA FG BC
    (by euclid_finish)
  have t₃ := Elements.Book1.proposition_8 e f g g a e EF FG EG CA AB EG
    (by euclid_finish)
  have t₃' := Elements.Book1.proposition_4 e f g g a e EF FG EG CA AB EG
    (by euclid_finish)
  obtain ⟨o, ho⟩ := pgram_cross a e g f AB FG CA EF (by euclid_finish)
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, ?_, ?_, ?_, ?_, ?_, ?_,
    fun M h₁ h₂ h₃ => by euclid_finish, o, ho⟩
  · euclid_apply (equal_angles b e a f c AB BC)
    euclid_finish
  · euclid_apply (equal_angles c g a f b CA BC)
    euclid_finish
  · euclid_apply (equal_angles a e b g c AB CA)
    euclid_finish
  · euclid_finish
  · euclid_finish
  · euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `midpoints` for a triangle in space. -/
theorem face_midpoints : ∀ (a b c e f g : Space.Point) (AB BC CA : Space.Line),
    Space.formTriangle a b c AB BC CA ∧ Space.between a e b ∧
    Space.dist a e = Space.dist e b ∧ Space.between b f c ∧
    Space.dist b f = Space.dist f c ∧ Space.between a g c ∧
    Space.dist a g = Space.dist g c →
    Space.dist e g = Space.dist b f ∧ Space.dist e f = Space.dist a g ∧
    Space.dist f g = Space.dist a e ∧ Space.angle a e g = Space.angle a b c ∧
    Space.angle a g e = Space.angle a c b ∧ Space.angle e a g = Space.angle b a c ∧
    Space.area e b f = Space.area g f c ∧ Space.area e f g = Space.area g f c ∧
    Space.area a e g = Space.area g f c ∧
    (∀ M : Space.Line, f.onLine M → g.onLine M → ¬ e.onLine M) ∧
    ∃ o : Space.Point, Space.between a o f ∧ Space.between e o g := by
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
  have h := midpoints a' b' c' e' f' g' AB' BC' CA' (by euclid_finish)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hne, o', ho₁, ho₂⟩ := h
  obtain ⟨o, oo⟩ := Space.push_point o' π
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, ?_, o, by euclid_finish, by euclid_finish⟩
  intro M hf hg he
  have hM : M.inPlane π := by euclid_finish
  obtain ⟨M', oM⟩ := Space.pull_line M π hM
  exact hne M' (by euclid_finish) (by euclid_finish) (by euclid_finish)

/-- A straight line of space is its parts together [C.N. 2, as System E's `between_if`].
-/
theorem dist_between : ∀ (a b c : Space.Point), Space.between a b c →
    Space.dist a b + Space.dist b c = Space.dist a c := by
  intro a b c h
  obtain ⟨L, ha, hc⟩ := Space.line_from_points a c (by euclid_finish)
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_point a π as a'
  euclid_apply Space.pull_point b π as b'
  euclid_apply Space.pull_point c π as c'
  euclid_apply between_if a' b' c'
  euclid_finish

section
variable {X Y X' Y' : Type} {K : Type} [Magnitude K] [Kind K] [Figure X K] [Figure Y K]
  [Figure X' K] [Figure Y' K]

/-- Parts have the same ratio as their doubles [Prop. 5.15]. -/
theorem Proportional.of_double {p : X} {q : Y} {p' : X'} {q' : Y'} (hp : 0 < size p)
    (hq : 0 < size q) (h₁ : size p' = size p + size p) (h₂ : size q' = size q + size q) :
    p ∶ q ∷ p' ∶ q' :=
  (Proportional.add (Proportional.refl hp hq) (Proportional.refl hp hq) h₁ h₂).symm

end

/-- Triangles of space with equal angles, the sides of one double those of the other,
are similar [Def. 6.1, Prop. 5.15]. -/
theorem similarTri_of_halves : ∀ (a b c d e f : Space.Point), a ≠ b → b ≠ c → c ≠ a →
    Space.angle b a c = Space.angle e d f → Space.angle a b c = Space.angle d e f →
    Space.angle a c b = Space.angle d f e →
    Space.dist d e = Space.dist a b + Space.dist a b →
    Space.dist e f = Space.dist b c + Space.dist b c →
    Space.dist f d = Space.dist c a + Space.dist c a → SimilarTri a b c d e f := by
  intro a b c d e f hab hbc hca h₁ h₂ h₃ k₁ k₂ k₃
  have p₁ : 0 < size (seg a b) := dist_pos hab
  have p₂ : 0 < size (seg b c) := dist_pos hbc
  have p₃ : 0 < size (seg c a) := dist_pos hca
  exact ⟨h₁, h₂, h₃, Proportional.of_double p₁ p₂ k₁ k₂,
    Proportional.of_double p₂ p₃ k₂ k₃,
    Proportional.of_double p₃ p₁ k₃ k₁⟩

/-- The triangle cut off at an angle `x` of a triangle of space by the straight line
joining the middles `p`, `r` of the sides about it is similar to the whole. -/
theorem corner_similar : ∀ (x y z p q r : Space.Point) (XY YZ ZX : Space.Line),
    Space.formTriangle x y z XY YZ ZX ∧ Space.between x p y ∧
    Space.dist x p = Space.dist p y ∧ Space.between y q z ∧
    Space.dist y q = Space.dist q z ∧ Space.between x r z ∧
    Space.dist x r = Space.dist r z → SimilarTri x p r x y z := by
  rintro x y z p q r XY YZ ZX ⟨T, hp, hp', hq, hq', hr, hr'⟩
  obtain ⟨d₁, d₂, d₃, a₁, a₂, a₃, -, -, -, -, -⟩ :=
    face_midpoints x y z p q r XY YZ ZX ⟨T, hp, hp', hq, hq', hr, hr'⟩
  have s₁ := dist_between x p y hp
  have s₂ := dist_between y q z hq
  have s₃ := dist_between x r z hr
  have e₁ := Space.dist_symm r x
  have e₂ := Space.dist_symm z x
  refine similarTri_of_halves x p r x y z (by euclid_finish) (by euclid_finish)
    (by euclid_finish) a₃ a₁ a₂ (by linarith) (by linarith) (by linarith)

theorem ne_of_dist_pos {a b : Space.Point} (h : 0 < Space.dist a b) : a ≠ b := by
  intro e
  subst e
  linarith [Space.dist_self a]

/-- Similar triangles, read from the next angle. -/
theorem SimilarTri.rot {a b c d e f : Space.Point} (h : SimilarTri a b c d e f) :
    SimilarTri b c a e f d := by
  obtain ⟨h₁, h₂, h₃, r₁, r₂, r₃⟩ := h
  have hab : a ≠ b := ne_of_dist_pos r₁.1
  have hbc : b ≠ c := ne_of_dist_pos r₁.2.1
  have hca : c ≠ a := ne_of_dist_pos r₂.2.1
  have hde : d ≠ e := ne_of_dist_pos r₁.2.2.1
  have hef : e ≠ f := ne_of_dist_pos r₁.2.2.2.1
  have hfd : f ≠ d := ne_of_dist_pos r₂.2.2.2.1
  refine ⟨?_, ?_, h₁, r₂, r₃, r₁⟩
  · rw [Space.angle_symm c b a ⟨hbc.symm, hab⟩, Space.angle_symm f e d ⟨hef.symm, hde⟩]
    exact h₂
  · rw [Space.angle_symm b c a ⟨hbc, hca.symm⟩, Space.angle_symm e f d ⟨hef, hfd.symm⟩]
    exact h₃

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A triangle with its sides equal to those of a triangle similar to a third is similar
to the third [Prop. 1.8]. -/
theorem SimilarTri.of_congr : ∀ (p q r p' q' r' x y z : Space.Point)
    (PQ QR RP PQ' QR' RP' : Space.Line),
    Space.formTriangle p q r PQ QR RP ∧ Space.formTriangle p' q' r' PQ' QR' RP' ∧
    Space.dist p' q' = Space.dist p q ∧ Space.dist q' r' = Space.dist q r ∧
    Space.dist r' p' = Space.dist r p ∧ SimilarTri p q r x y z →
    SimilarTri p' q' r' x y z := by
  rintro p q r p' q' r' x y z PQ QR RP PQ' QR' RP'
    ⟨T, T', e₁, e₂, e₃, h₁, h₂, h₃, r₁, r₂, r₃⟩
  have e₃' : Space.dist p' r' = Space.dist p r := by
    rw [Space.dist_symm p' r', Space.dist_symm p r]; exact e₃
  have e₁' : Space.dist q' p' = Space.dist q p := by
    rw [Space.dist_symm q' p', Space.dist_symm q p]; exact e₁
  have e₂' : Space.dist r' q' = Space.dist r q := by
    rw [Space.dist_symm r' q', Space.dist_symm r q]; exact e₂
  have a₁ := proposition_1_8 p' q' r' p q r PQ' QR' RP' PQ QR RP ⟨T', T, e₁, e₃', e₂⟩
  have a₂ := proposition_1_8 q' p' r' q p r PQ' RP' QR' PQ RP QR
    ⟨by euclid_finish, by euclid_finish, e₁', e₂, e₃'⟩
  have a₃ := proposition_1_8 r' p' q' r p q RP' PQ' QR' RP PQ QR
    ⟨by euclid_finish, by euclid_finish, e₃, e₂', e₁⟩
  exact ⟨a₁.trans h₁, a₂.trans h₂, a₃.trans h₃,
    Proportional.of_size r₁ e₁.symm e₂.symm rfl rfl,
    Proportional.of_size r₂ e₂.symm e₃.symm rfl rfl,
    Proportional.of_size r₃ e₃.symm e₁.symm rfl rfl⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The faces of a pyramid `abcd`: its angles are not in one plane. -/
theorem pyramid_faces : ∀ (a b c d : Space.Point), SolidAngle d a b c →
    ∃ AB BC CA AD BD CD : Space.Line,
      Space.formTriangle a b c AB BC CA ∧ Space.formTriangle a b d AB BD AD ∧
      Space.formTriangle a c d CA CD AD ∧ Space.formTriangle b c d BC CD BD := by
  intro a b c d S
  have n₁ : a ≠ b := S.swap₀.swap₁.ne
  have n₂ : b ≠ c := S.swap₀.swap₁.swap₀.swap₂.swap₁.ne
  have n₃ : a ≠ c := S.swap₀.swap₁.swap₂.swap₁.ne
  have n₄ : d ≠ a := S.ne
  have n₅ : d ≠ b := S.swap₁.ne
  have n₆ : d ≠ c := S.swap₂.swap₁.ne
  obtain ⟨AB, h₁, h₂⟩ := Space.line_from_points a b n₁
  obtain ⟨BC, h₃, h₄⟩ := Space.line_from_points b c n₂
  obtain ⟨CA, h₅, h₆⟩ := Space.line_from_points c a n₃.symm
  obtain ⟨AD, h₇, h₈⟩ := Space.line_from_points a d n₄.symm
  obtain ⟨BD, h₉, h₁₀⟩ := Space.line_from_points b d n₅.symm
  obtain ⟨CD, h₁₁, h₁₂⟩ := Space.line_from_points c d n₆.symm
  have o₁ : ¬ c.onLine AB := S.swap₀.swap₁.swap₂.off_line AB h₁ h₂
  have o₂ : ¬ d.onLine AB := S.swap₀.swap₁.off_line AB h₁ h₂
  have o₃ : ¬ d.onLine CA := S.swap₀.swap₁.swap₂.swap₁.swap₂.off_line CA h₆ h₅
  have o₄ : ¬ d.onLine BC := S.swap₀.swap₁.swap₀.swap₂.swap₁.swap₂.off_line BC h₃ h₄
  exact ⟨AB, BC, CA, AD, BD, CD, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Points `e`, `g`, `h` on the three straight lines from the angle `a` of a pyramid are
not on one straight line. -/
theorem mid_triangle : ∀ (a b c d e g h : Space.Point), SolidAngle a b c d ∧
    Space.between a e b ∧ Space.between a g c ∧ Space.between a h d →
    ∃ EG GH HE : Space.Line, Space.formTriangle e g h EG GH HE := by
  rintro a b c d e g h ⟨S, he, hg, hh⟩
  have key : ∀ M : Space.Line, e.onLine M → g.onLine M → ¬ h.onLine M := by
    intro M h₁ h₂ h₃
    obtain ⟨ψ, hM, ha⟩ := Space.plane_from_line M a
    have hb : b.onPlane ψ := by
      obtain ⟨N, n₁, n₂⟩ := Space.line_from_points a e (by euclid_finish)
      have := Space.line_in_plane a e N ψ (by euclid_finish)
      euclid_finish
    have hc : c.onPlane ψ := by
      obtain ⟨N, n₁, n₂⟩ := Space.line_from_points a g (by euclid_finish)
      have := Space.line_in_plane a g N ψ (by euclid_finish)
      euclid_finish
    have hd : d.onPlane ψ := by
      obtain ⟨N, n₁, n₂⟩ := Space.line_from_points a h (by euclid_finish)
      have := Space.line_in_plane a h N ψ (by euclid_finish)
      euclid_finish
    exact S ψ ha hb hc hd
  have heg : e ≠ g := by
    intro h'
    subst h'
    obtain ⟨M, m₁, m₂⟩ := Space.line_from_points e h (by
      intro h''
      subst h''
      obtain ⟨M, m₁, m₂⟩ := Space.line_from_points a e (by euclid_finish)
      exact S.swap₂.off_line M m₁ (by euclid_finish) (by euclid_finish))
    exact key M m₁ m₁ m₂
  obtain ⟨EG, m₁, m₂⟩ := Space.line_from_points e g heg
  have hgh : g ≠ h := fun h' => key EG m₁ m₂ (h' ▸ m₂)
  have hhe : h ≠ e := fun h' => key EG m₁ m₂ (h' ▸ m₁)
  obtain ⟨GH, m₃, m₄⟩ := Space.line_from_points g h hgh
  obtain ⟨HE, m₅, m₆⟩ := Space.line_from_points h e hhe
  have := key EG m₁ m₂
  exact ⟨EG, GH, HE, by euclid_finish⟩


theorem tri_swap {a b c : Space.Point} {AB BC CA : Space.Line}
    (h : Space.formTriangle a b c AB BC CA) : Space.formTriangle b a c AB CA BC := by
  euclid_finish

theorem tri_rot {a b c : Space.Point} {AB BC CA : Space.Line}
    (h : Space.formTriangle a b c AB BC CA) : Space.formTriangle b c a BC CA AB := by
  euclid_finish

/-- The triangle cut off at the angle `x` by a straight line across the sides about it. -/
theorem corner_triangle : ∀ (x y z p r : Space.Point) (XY YZ ZX : Space.Line),
    Space.formTriangle x y z XY YZ ZX ∧ Space.between x p y ∧ Space.between x r z →
    ∃ PR : Space.Line, Space.formTriangle x p r XY PR ZX := by
  rintro x y z p r XY YZ ZX ⟨T, hp, hr⟩
  obtain ⟨PR, h₁, h₂⟩ := Space.line_from_points p r (by euclid_finish)
  exact ⟨PR, by euclid_finish⟩

/-- The pyramid cut by the planes through the middles of its sides: the whole is the two
pyramids at `a` and `d`, and the six pyramids of the two prisms [C.N. 2]. The pyramid is
cut through its sides [`Space.volume_split`], and pyramids on the two diameters of a
parallelogram are exchanged [`flip22`], the diameters crossing at `o₁`, …, `o₄`. -/
theorem cut_volume : ∀ (a b c d e f g h k l o₁ o₂ o₃ o₄ : Space.Point),
    Space.between a e b ∧ Space.between b f c ∧ Space.between a g c ∧
    Space.between a h d ∧ Space.between b k d ∧ Space.between c l d ∧
    Space.between b o₁ g ∧ Space.between e o₁ f ∧ Space.between d o₂ g ∧
    Space.between h o₂ l ∧ Space.between b o₃ h ∧ Space.between e o₃ k ∧
    Space.between b o₄ l ∧ Space.between f o₄ k →
    Space.volume a b c d = Space.volume a e g h + Space.volume h k l d +
      (Space.volume k f b e + Space.volume k f g e + Space.volume k h g e) +
      (Space.volume g f c l + Space.volume g f k l + Space.volume g h k l) := by
  rintro a b c d e f g h k l o₁ o₂ o₃ o₄
    ⟨he, hf, hg, hh, hk, hl, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄⟩
  have s₁ := Space.volume_split a b d c g hg
  have s₂ := Space.volume_split a b g d h hh
  have s₃ := Space.volume_split a g h b e he
  have s₄ := Space.volume_split b h g d k hk
  have f₁ := flip22 g b e h k o₃ ⟨p₃, q₃⟩
  have s₅ := Space.volume_split c b g d l hl
  have s₆ := Space.volume_split b g l c f hf
  have s₇ := Space.volume_split b l g d k hk
  have f₂ := flip22 g b f l k o₄ ⟨p₄, q₄⟩
  have f₃ := flip22 k b e g f o₁ ⟨p₁, q₁⟩
  have f₄ := flip22 k d h g l o₂ ⟨p₂, q₂⟩
  simp only [Space.volume_symm_1, Space.volume_symm_2, Space.volume_symm_3] at *
  linarith


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The pyramid on the middles `e`, `f`, `g` of the sides of the base, with its apex the
middle `k` of a side to the apex `d`, is a solid: `k` is off the plane of the base. -/
theorem inner_pyramid_pos : ∀ (a b c d e f g k : Space.Point) (FG : Space.Line),
    SolidAngle d a b c ∧ Space.between a e b ∧ Space.between b f c ∧ Space.between a g c ∧
    Space.between b k d ∧ f ≠ g ∧ f.onLine FG ∧ g.onLine FG ∧ ¬ e.onLine FG →
    0 < Space.volume f g e k := by
  rintro a b c d e f g k FG ⟨S, he, hf, hg, hk, hfg, hfL, hgL, heL⟩
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  have hd : ¬ d.onPlane π := fun h => S π h ha hb hc
  have hk' : ¬ k.onPlane π := by
    intro h
    obtain ⟨N, n₁, n₂⟩ := Space.line_from_points b k (by euclid_finish)
    have := Space.line_in_plane b k N π (by euclid_finish)
    euclid_finish
  exact Space.volume_pos f g e k FG π ⟨hfg, hfL, hgL, heL, by euclid_finish,
    by euclid_finish, by euclid_finish, hk'⟩

/--
Any pyramid on a triangular base is divided into two pyramids, equal and similar to one
another and to the whole, and into two equal prisms; and the two prisms are greater than
half the whole pyramid. The pyramid `abcd` has the base `abc` and the apex `d`; its sides
are cut in half at `e`, `f`, `g`, `h`, `k`, `l`. The pyramids are `aegh`, `hkld`; the
prisms have the triangles `kfb`, `hge` and `gfc`, `hkl` opposite.

Euclid shows the prisms equal by Prop. 11.39. Here each is three pyramids, as Book 11's
prisms are, and they are equal each to each, having equal sides [Def. 11.10]: every side
is half a side of the whole (`face_midpoints`).
-/
theorem proposition_3 : ∀ (a b c d e f g h k l : Space.Point), SolidAngle d a b c ∧
    Space.between a e b ∧ Space.dist a e = Space.dist e b ∧
    Space.between b f c ∧ Space.dist b f = Space.dist f c ∧
    Space.between a g c ∧ Space.dist a g = Space.dist g c ∧
    Space.between a h d ∧ Space.dist a h = Space.dist h d ∧
    Space.between b k d ∧ Space.dist b k = Space.dist k d ∧
    Space.between c l d ∧ Space.dist c l = Space.dist l d →
    size (pyramid a e g h) = size (pyramid h k l d) ∧
    SimilarPyramids a e g h a b c d ∧ SimilarPyramids h k l d a b c d ∧
    size (prism k f b h g e) = size (prism g f c h k l) ∧
    size (pyramid a b c d) = size (pyramid a e g h) + size (pyramid h k l d) +
      size (prism k f b h g e) + size (prism g f c h k l) ∧
    size (pyramid a b c d) <
      2 * (size (prism k f b h g e) + size (prism g f c h k l)) := by
  rintro a b c d e f g h k l ⟨S, he, he', hf, hf', hg, hg', hh, hh', hk, hk', hl, hl'⟩
  obtain ⟨AB, BC, CA, AD, BD, CD, T₁, T₂, T₃, T₄⟩ := pyramid_faces a b c d S
  -- the sides read from either end
  have he_s := (Space.between_symm a e b he).1
  have hh_s := (Space.between_symm a h d hh).1
  have hk_s := (Space.between_symm b k d hk).1
  have hl_s := (Space.between_symm c l d hl).1
  have he'_s : Space.dist b e = Space.dist e a := by
    rw [Space.dist_symm b e, Space.dist_symm e a]; exact he'.symm
  have hh'_s : Space.dist d h = Space.dist h a := by
    rw [Space.dist_symm d h, Space.dist_symm h a]; exact hh'.symm
  have hk'_s : Space.dist d k = Space.dist k b := by
    rw [Space.dist_symm d k, Space.dist_symm k b]; exact hk'.symm
  have hl'_s : Space.dist d l = Space.dist l c := by
    rw [Space.dist_symm d l, Space.dist_symm l c]; exact hl'.symm
  -- in each face the straight lines joining the middles are halves of the sides
  -- [Props. 6.2, 1.34]
  obtain ⟨x₁, x₂, x₃, -, -, -, -, -, -, ne₁, -⟩ :=
    face_midpoints a b c e f g AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
  obtain ⟨y₁, y₂, y₃, -⟩ :=
    face_midpoints a b d e k h AB BD AD ⟨T₂, he, he', hk, hk', hh, hh'⟩
  obtain ⟨z₁, z₂, z₃, -⟩ :=
    face_midpoints a c d g l h CA CD AD ⟨T₃, hg, hg', hl, hl', hh, hh'⟩
  obtain ⟨w₁, w₂, w₃, -, -, -, -, -, -, -, o₄, p₄, q₄⟩ :=
    face_midpoints b c d f l k BC CD BD ⟨T₄, hf, hf', hl, hl', hk, hk'⟩
  -- and the diameters of the parallelograms cut one another
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o₁, p₁, q₁⟩ :=
    face_midpoints b a c e g f AB CA BC ⟨tri_swap T₁, he_s, he'_s, hg, hg', hf, hf'⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o₃, p₃, q₃⟩ :=
    face_midpoints b a d e h k AB AD BD ⟨tri_swap T₂, he_s, he'_s, hh, hh', hk, hk'⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o₂, p₂, q₂⟩ :=
    face_midpoints d a c h g l AD CA CD
      ⟨tri_rot (tri_rot T₃), hh_s, hh'_s, hg, hg', hl_s, hl'_s⟩
  have sy : ∀ x y : Space.Point, Space.dist x y = Space.dist y x := Space.dist_symm
  -- the pyramids `aegh`, `hkld`, `ebfk`, `gfcl` have equal sides: they are equal
  -- [Def. 11.10]
  have v₁ : Space.volume a e g h = Space.volume h k l d :=
    Space.volume_congr a e g h h k l d ⟨by linarith [sy h k], by linarith [sy h l], hh',
      by linarith [sy k l], by linarith, by linarith⟩
  have v₂ : Space.volume a e g h = Space.volume e b f k :=
    Space.volume_congr a e g h e b f k ⟨he', by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  have v₃ : Space.volume k f b e = Space.volume l c f g :=
    Space.volume_congr k f b e l c f g ⟨by linarith [sy k f, sy l c],
      by linarith [sy k b, sy l f], by linarith [sy k e, sy l g],
      by linarith [sy f b, sy c f], by linarith [sy f e, sy c g],
      by linarith [sy b e]⟩
  -- and so the pyramids of the prisms
  have v₄ : Space.volume k f g e = Space.volume g h k l :=
    Space.volume_congr k f g e g h k l ⟨by linarith [sy k f], sy k g,
      by linarith [sy k e], by linarith [sy h k], by linarith [sy f e, sy h l],
      by linarith [sy g e, sy k l]⟩
  have v₅ : Space.volume k h g e = Space.volume g f k l :=
    Space.volume_congr k h g e g f k l ⟨by linarith [sy g f], sy k g,
      by linarith [sy k e], by linarith [sy h g], by linarith [sy h e],
      by linarith [sy g e, sy k l]⟩
  -- the whole is the two pyramids and the two prisms
  have cut := cut_volume a b c d e f g h k l o₁ o₂ o₃ o₄
    ⟨he, hf, hg, hh, hk, hl, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄⟩
  -- one pyramid of a prism is a solid
  have hfg : f ≠ g := ne_of_dist_pos (by
    rw [x₃]; exact dist_pos (Space.between_symm a e b he).2.1)
  obtain ⟨FG, m₁, m₂⟩ := Space.line_from_points f g hfg
  have pos := inner_pyramid_pos a b c d e f g k FG
    ⟨S, he, hf, hg, hk, hfg, m₁, m₂, ne₁ FG m₁ m₂⟩
  have nn := Space.volume_nonneg k h g e
  have e₁ : size (prism k f b h g e) =
      Space.volume k f b e + Space.volume k f g e + Space.volume k h g e := rfl
  have e₂ : size (prism g f c h k l) =
      Space.volume g f c l + Space.volume g f k l + Space.volume g h k l := rfl
  have e₃ : Space.volume l c f g = Space.volume g f c l := by
    simp only [Space.volume_symm_1, Space.volume_symm_2, Space.volume_symm_3]
  have e₄ : Space.volume e b f k = Space.volume k f b e := by
    simp only [Space.volume_symm_1, Space.volume_symm_2, Space.volume_symm_3]
  have e₅ : Space.volume f g e k = Space.volume k f g e := by
    simp only [Space.volume_symm_1, Space.volume_symm_2, Space.volume_symm_3]
  -- the similar triangles
  have Sa : SolidAngle a b c d := S.swap₀.swap₁.swap₂
  have s₁ := corner_similar a b c e f g AB BC CA ⟨T₁, he, he', hf, hf', hg, hg'⟩
  have s₂ := corner_similar a b d e k h AB BD AD ⟨T₂, he, he', hk, hk', hh, hh'⟩
  have s₄ := corner_similar a c d g l h CA CD AD ⟨T₃, hg, hg', hl, hl', hh, hh'⟩
  have s₅ := corner_similar b c d f l k BC CD BD ⟨T₄, hf, hf', hl, hl', hk, hk'⟩
  have c₁ := corner_similar d a b h e k AD AB BD
    ⟨tri_rot (tri_rot T₂), hh_s, hh'_s, he, he', hk_s, hk'_s⟩
  have c₂ := corner_similar d b c k f l BD BC CD
    ⟨tri_rot (tri_rot T₄), hk_s, hk'_s, hf, hf', hl_s, hl'_s⟩
  have c₃ := corner_similar d a c h g l AD CA CD
    ⟨tri_rot (tri_rot T₃), hh_s, hh'_s, hg, hg', hl_s, hl'_s⟩
  obtain ⟨EG, GH, HE, T₅⟩ := mid_triangle a b c d e g h ⟨Sa, he, hg, hh⟩
  obtain ⟨HK, KL, LH, T₆⟩ := mid_triangle d a b c h k l ⟨S, hh_s, hk_s, hl_s⟩
  obtain ⟨FK, T₇⟩ := corner_triangle b c d f k BC CD BD ⟨T₄, hf, hk⟩
  obtain ⟨EG', T₈⟩ := corner_triangle a b c e g AB BC CA ⟨T₁, he, hg⟩
  have s₃ : SimilarTri e g h b c d := SimilarTri.of_congr b f k e g h b c d BC FK BD EG GH
    HE ⟨T₇, T₅, x₁, by linarith, by linarith [sy h e, sy k b], s₅⟩
  have s₆ : SimilarTri h k l a b c := SimilarTri.of_congr a e g h k l a b c AB EG' CA HK
    KL LH ⟨T₈, T₆, by linarith [sy h k], by linarith [sy k l], by linarith [sy g a], s₁⟩
  refine ⟨v₁, ⟨s₁, s₂, s₃, s₄⟩, ⟨s₆, c₁.rot, c₂.rot, c₃.rot⟩, ?_, ?_, ?_⟩
  · rw [e₁, e₂]; linarith
  · show Space.volume a b c d = Space.volume a e g h + Space.volume h k l d + _ + _
    rw [e₁, e₂]; linarith
  · show Space.volume a b c d < _
    rw [e₁, e₂]; linarith

end Elements.Book12
