import Elements.Book13.Definitions
import Elements.Book6.Prop17
import Elements.Book2

/-
Lemmas for Book 13: the bridge from System E's figures to Book 10's lengths, and the cube
on a right angle (for 13.15, 13.17).
-/

namespace Elements.Book13

open Elements.Book5 Elements.Book6 Elements.Book10 Elements.Book11

/-! The bridge -/

/-- `ab` cut at `c` in extreme and mean ratio is so cut as lengths [Def. 6.3,
Prop. 6.17]. -/
theorem cut_of_extremeMeanRatio : ∀ (a b c : Point) (hab : a ≠ b) (hac : a ≠ c),
    extremeMeanRatio a b c → CutExtremeMean (Length.of a b hab) (Length.of a c hac) := by
  intro a b c hab hac ⟨hb, hp⟩
  have hcb : c ≠ b := by euclid_finish
  exact ⟨Length.of c b hcb, Length.of_add hb hac hcb hab,
    Subtype.ext (Elements.Book6.proposition_17 a b a c c b hp)⟩

/-- The square on `Length.of a b` is the product of the figure. -/
theorem sq_of (a b : Point) (h : a ≠ b) :
    (sq (Length.of a b h)).val = |(a─b)| * |(a─b)| :=
  rfl

/-- The rectangle on `Length.of a b`, `Length.of c d` is the product of the figure. -/
theorem rect_of (a b c d : Point) (h : a ≠ b) (h' : c ≠ d) :
    (rect (Length.of a b h) (Length.of c d h')).val = |(a─b)| * |(c─d)| :=
  rfl

/-- A multiple of an area, `n • A`, is the real `n * A`. -/
theorem Area.mult_val (n : ℕ+) (A : Area) : (n • A).val = n * A.val :=
  Positive.mult_val n A

/-! Angles and circumferences -/

/-- Angles as a model of magnitudes, as Book 10's lengths: positive reals. -/
noncomputable instance : Model AngleSize where
  val a := a.1
  pos a := a.2
  val_mult := Positive.mult_val
  val_lt := Iff.rfl
  val_inj := Subtype.ext_iff.symm
  val_add := Positive.coe_add

/-- Circumferences, likewise. -/
noncomputable instance : Model ArcSize where
  val a := a.1
  pos a := a.2
  val_mult := Positive.mult_val
  val_lt := Iff.rfl
  val_inj := Subtype.ext_iff.symm
  val_add := Positive.coe_add

/-- As an angle is to an angle, so a circumference to a circumference (Prop. 6.33): if the
one circumference is `n` times the other, so is the one angle the other. -/
theorem angle_eq_mul_of_arc {p q : Angle} {r s : Arc} (h : p ∶ q ∷ r ∶ s) {n : ℝ}
    (hn : size r = n * size s) : size p = n * size q := by
  obtain ⟨hp, hq, hr, hs, P⟩ := h
  have h₁ : size p * size s = size q * size r := proportion_iff_mul.mp P
  rw [hn] at h₁
  apply mul_right_cancel₀ (ne_of_gt hs)
  linear_combination h₁

/-! Figures -/

open Elements.Book1 in
/-- The figure of Prop. 2.2: the square `deab` on `ab`, cut by the parallel `cf` through
`c`, into the rectangles `dfac` on `ac` and `fecb` on `cb`, with the height `ab`. -/
theorem square_cut : ∀ (a b c : Point), between a c b →
    ∃ d e f : Point, ▱ d:e:a:b = |(a─b)| * |(a─b)| ∧ ▱ d:f:a:c = |(a─b)| * |(a─c)| ∧
      ▱ f:e:c:b = |(a─b)| * |(c─b)| ∧ ▱ d:e:a:b = ▱ d:f:a:c + ▱ f:e:c:b := by
  euclid_intros
  euclid_apply (line_from_points a b) as AB
  euclid_apply (proposition_46 a b AB) as (d, e, DE, AD, BE)
  euclid_apply (proposition_31 c a d AD) as CF
  euclid_apply (intersection_lines CF DE) as f
  -- Missed by Euclid.
  euclid_apply (proposition_30 CF BE AD)
  euclid_apply (proposition_29_interior d f a c AD CF AB)
  euclid_apply (proposition_34' d f a c DE AB AD CF)
  euclid_apply (proposition_34' f e c b DE AB CF BE)
  euclid_apply (rectangle_area d e a b DE AB AD BE)
  euclid_apply (rectangle_area d f a c DE AB AD CF)
  euclid_apply (rectangle_area f e c b DE AB CF BE)
  euclid_apply (sum_parallelograms_area d e a b f c DE AB AD BE)
  use d, e, f
  euclid_finish

set_option maxHeartbeats 1000000 in
/-- Prop. 4.14 with the centre placed: the circle `α` about an equilateral and equiangular
pentagon, its centre `f` within the pentagon, on the side of each side towards the other
vertices (Prop. 4.13's centre). -/
theorem pentagon_circle : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e →
    ∃ (f : Point) (α : Circle), f.isCentre α ∧ inscribedPentagon a b c d e α ∧
      f.sameSide c AB ∧ f.sameSide a BC ∧ f.sameSide b CD ∧ f.sameSide c DE ∧
      f.sameSide d EA ∧ f.sameSide d AB ∧ f.sameSide e BC ∧ f.sameSide a CD ∧
      f.sameSide b DE ∧ f.sameSide c EA := by
  euclid_intros
  euclid_apply (Elements.Book4.proposition_13_centre a b c d e AB BC CD DE EA) as f
  euclid_apply (line_from_points f a) as FA
  euclid_apply (line_from_points f b) as FB
  euclid_apply (line_from_points f c) as FC
  euclid_apply (line_from_points f d) as FD
  euclid_apply (line_from_points f e) as FE
  euclid_apply (Elements.Book1.proposition_6 f c d FC CD FD)
  euclid_apply (Elements.Book1.proposition_6 f b c FB BC FC)
  euclid_apply (Elements.Book1.proposition_6 f a b FA AB FB)
  euclid_apply (Elements.Book1.proposition_6 f e a FE EA FA)
  euclid_apply (circle_from_points f a) as α
  euclid_apply (point_on_circle_if f a b α)
  euclid_apply (point_on_circle_if f a c α)
  euclid_apply (point_on_circle_if f a d α)
  euclid_apply (point_on_circle_if f a e α)
  use f, α

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The perpendicular `fh` from the centre to the chord `ab`, drawn across to `k` on the
circle, bisects the chord, the angle `afb` and the circumference `ab` [Props. 1.12, 1.5,
1.26, 3.26]; and the chords `ak`, `kb` are equal [Prop. 3.29]. -/
theorem bisect_arc : ∀ (a b f : Point) (AB : Line) (α : Circle),
    f.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ distinctPointsOnLine a b AB ∧
    ¬ f.onLine AB →
    ∃ h k : Point, between a h b ∧ |(a─h)| = |(h─b)| ∧ ∠ a:h:f = ∟ ∧ ∠ b:h:f = ∟ ∧
      k.onCircle α ∧ between f h k ∧ ∠ a:f:k = ∠ k:f:b ∧
      ∠ a:f:b = ∠ a:f:k + ∠ k:f:b ∧ α.arc a k f = α.arc k b f ∧
      α.arc a b f = α.arc a k f + α.arc k b f ∧ |(a─k)| = |(k─b)| := by
  euclid_intros
  euclid_apply line_from_points f a as FA
  euclid_apply line_from_points f b as FB
  -- the angles at `a`, `b` are equal [Prop. 1.5], so less than right angles [Prop. 1.32]
  euclid_apply Elements.Book1.proposition_5' f a b FA AB FB
  euclid_apply extend_point AB a b as x
  euclid_apply Elements.Book1.proposition_32 f a b x FA AB FB
  -- the perpendicular `fh` [Prop. 1.12]
  euclid_apply Elements.Book4.foot_between a b f AB as h
  euclid_apply line_from_points f h as FH
  -- `ah` is equal to `hb`, `afh` to `hfb` [Prop. 1.26]
  euclid_apply Elements.Book1.proposition_26 f a h f b h FA AB FH FB AB FH
  -- `fh` drawn across to `k`
  euclid_apply intersection_circle_line_extending_points α FH h f as k
  euclid_apply line_from_points a k as AK
  euclid_apply line_from_points k b as KB
  euclid_apply Elements.Book3.center_add f a k b FA FH α
  -- the circumferences `ak`, `kb` are equal [Prop. 3.26], and so the chords [Prop. 3.29]
  euclid_apply Elements.Book3.proposition_26' a k k b f f AK KB α α
  euclid_apply Elements.Book3.proposition_29 a k k b f f AK KB α α
  use h, k
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- In an equilateral pentagon inscribed in a circle, the angles at `b` and `c` are equal:
`bac` is equal to `bca` [Prop. 1.5], and to `bdc`, in the same segment [Prop. 3.21], and
`bdc` to `cbd` [Prop. 1.5]; the triangles `bca`, `cbd` have two angles and the side `bc`
equal [Prop. 1.26]. -/
theorem inscribed_angle_eq : ∀ (a b c d e f : Point) (AB BC CD DE EA : Line) (α : Circle),
    pentagon a b c d e AB BC CD DE EA ∧ f.isCentre α ∧ inscribedPentagon a b c d e α ∧
    |(a─b)| = |(b─c)| ∧ |(b─c)| = |(c─d)| → ∠ a:b:c = ∠ b:c:d := by
  euclid_intros
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points b d as BD
  euclid_apply Elements.Book1.proposition_5' b a c AB AC BC
  euclid_apply Elements.Book1.proposition_5' c b d BC BD CD
  euclid_apply Elements.Book3.proposition_21 a b c d f BC α
  euclid_apply Elements.Book1.proposition_26 b c a c b d BC AC AB BC BD CD
  euclid_finish

/-- An equilateral pentagon inscribed in a circle is equiangular. Missed by Euclid, who
takes the pentagon of 13.10 as regular. -/
theorem pentagon_equiangular : ∀ (a b c d e f : Point) (AB BC CD DE EA : Line)
    (α : Circle), pentagon a b c d e AB BC CD DE EA ∧ f.isCentre α ∧
    inscribedPentagon a b c d e α ∧ equilateralPentagon a b c d e →
    equiangularPentagon a b c d e := by
  rintro a b c d e f AB BC CD DE EA α ⟨hP, hf, hI, h₁, h₂, h₃, h₄⟩
  have t₁ := inscribed_angle_eq a b c d e f AB BC CD DE EA α ⟨hP, hf, hI, h₁, h₂⟩
  have t₂ := inscribed_angle_eq b c d e a f BC CD DE EA AB α
    ⟨by euclid_finish, hf, by euclid_finish, h₂, h₃⟩
  have t₃ := inscribed_angle_eq c d e a b f CD DE EA AB BC α
    ⟨by euclid_finish, hf, by euclid_finish, h₃, h₄⟩
  have t₄ := inscribed_angle_eq e a b c d f EA AB BC CD DE α
    ⟨by euclid_finish, hf, by euclid_finish, by euclid_finish, h₁⟩
  exact ⟨t₄, t₁, t₂, t₃⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The circumferences on the sides of a pentagon inscribed in a circle, away from the
centre within it, make the whole circle (C.N. 2): the diagonals `ac`, `ad` cut off
`b` and `e`. -/
theorem pentagon_arcs : ∀ (a b c d e f : Point) (AB BC CD DE EA : Line) (α : Circle),
    pentagon a b c d e AB BC CD DE EA ∧ inscribedPentagon a b c d e α ∧
    f.sameSide c AB ∧ f.sameSide a BC ∧ f.sameSide a CD ∧ f.sameSide a DE ∧
    f.sameSide d EA →
    α.arc a b f + α.arc b c f + α.arc c d f + α.arc d e f + α.arc e a f =
      α.circumference := by
  euclid_intros
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points a d as AD
  euclid_apply exists_point_opposite AB c as s
  euclid_apply Elements.Book3.arc_whole a b c s AB α
  euclid_apply Elements.Book3.arc_add a b c s AB α
  euclid_apply Elements.Book3.arc_add a c d b AC α
  euclid_apply Elements.Book3.arc_add a d e c AD α
  euclid_apply Elements.Book3.arc_side a b c f AB α
  euclid_apply Elements.Book3.arc_side c b a f BC α
  euclid_apply Elements.Book3.arc_side d c a f CD α
  euclid_apply Elements.Book3.arc_side e d a f DE α
  euclid_apply Elements.Book3.arc_side a e d f EA α
  rw [Elements.Book3.arc_symm b c f α, Elements.Book3.arc_symm c d f α,
    Elements.Book3.arc_symm d e f α, Elements.Book3.arc_symm e a f α]
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The angles of a pentagon are six right angles: the diagonals `ac`, `ad` divide it into
three triangles [Prop. 1.32]. -/
theorem pentagon_angles : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA →
    ∠ e:a:b + ∠ a:b:c + ∠ b:c:d + ∠ c:d:e + ∠ d:e:a = 6 * ∟ := by
  euclid_intros
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points a d as AD
  euclid_apply extend_point BC b c as x
  euclid_apply Elements.Book1.proposition_32 a b c x AB BC AC
  euclid_apply extend_point CD c d as y
  euclid_apply Elements.Book1.proposition_32 a c d y AC CD AD
  euclid_apply extend_point DE d e as z
  euclid_apply Elements.Book1.proposition_32 a d e z AD DE EA
  euclid_apply sum_angles_onlyif c b d a BC CD
  euclid_apply sum_angles_onlyif d c e a CD DE
  euclid_apply sum_angles_onlyif a e c d EA AC
  euclid_apply sum_angles_onlyif a e b c EA AB
  euclid_finish

/-! Spheres -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If the angle `kpg` is right, `p` is on the circle on the diameter `kg`: the
semicircle on `kg` passes through `p`. Else let `mp` meet the circle at `q`; the angle at
`q` is right [Prop. 3.31], and `p` within the triangle `kqg`, or `q` within `kpg`, would
make one of them greater [Prop. 1.21]. -/
theorem on_semicircle : ∀ (k p g m : Point) (KG : Line),
    distinctPointsOnLine k g KG ∧ between k m g ∧ |(k─m)| = |(m─g)| ∧ ¬ p.onLine KG ∧
    ∠ k:p:g = ∟ → |(m─p)| = |(m─k)| := by
  euclid_intros
  euclid_apply circle_from_points m k as α
  euclid_apply line_from_points m p as MP
  euclid_apply extend_point MP p m as y
  euclid_apply intersection_circle_line_extending_points α MP m y as q
  euclid_apply Elements.Book3.proposition_31 q k g m KG α
  euclid_apply line_from_points k q as KQ
  euclid_apply line_from_points q g as QG
  euclid_apply line_from_points k p as KP
  euclid_apply line_from_points p g as PG
  rcases lt_trichotomy |(m─p)| |(m─q)| with h | h | h
  · exfalso
    have : between m p q := by euclid_finish
    euclid_apply Elements.Book1.proposition_21 q k g p KQ KG QG KP PG
    linarith
  · euclid_finish
  · exfalso
    have : between m q p := by euclid_finish
    euclid_apply Elements.Book1.proposition_21 p k g q KP KG PG KQ QG
    linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- `on_semicircle` in space: if the angle `kpg` is right, `p` is on the sphere about the
middle `o` of `kg`, in the plane of `k`, `p`, `g`. -/
theorem on_sphere : ∀ (k p g o : Space.Point) (KG : Space.Line),
    k.onLine KG ∧ g.onLine KG ∧ k ≠ g ∧ Space.between k o g ∧
    Space.dist k o = Space.dist o g ∧ ¬ p.onLine KG ∧ Space.angle k p g = ∟ →
    Space.dist o p = Space.dist o k := by
  euclid_intros
  obtain ⟨σ, hk, hp, hg⟩ := Space.plane_from_points k p g
  have hKG : KG.inPlane σ := Space.line_in_plane k g KG σ ⟨‹_›, ‹_›, ‹_›, hk, hg⟩
  have ho : o.onPlane σ := Space.between_on_plane k o g σ ⟨‹_›, hk, hg⟩
  euclid_apply Space.pull_point k σ as k'
  euclid_apply Space.pull_point p σ as p'
  euclid_apply Space.pull_point g σ as g'
  euclid_apply Space.pull_point o σ as o'
  euclid_apply Space.pull_line KG σ as KG'
  have := on_semicircle k' p' g' o' KG' (by euclid_finish)
  have e₁ : Space.dist o p = |(o'─p')| := by euclid_finish
  have e₂ : Space.dist o k = |(o'─k')| := by euclid_finish
  have e₃ : |(o'─k')| = |(k'─o')| := segment_symmetric o' k'
  rw [e₁, e₂, e₃]
  have e₄ : |(o'─p')| = |(p'─o')| := segment_symmetric o' p'
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The semicircle on `ab`, and the perpendicular `cd` from `c` on `ab` to it: the angle
`adb` is right [Prop. 3.31], and `bd`, `ad`, `cd` are mean proportionals [Prop. 6.8],
as rectangles. -/
theorem semicircle_mean : ∀ (a b c : Point) (AB : Line),
    distinctPointsOnLine a b AB ∧ between a c b →
    ∃ d : Point, ¬ d.onLine AB ∧ ∠ a:c:d = ∟ ∧ ∠ a:d:b = ∟ ∧
      |(b─d)| * |(b─d)| = |(a─b)| * |(b─c)| ∧ |(a─d)| * |(a─d)| = |(a─b)| * |(a─c)| ∧
      |(c─d)| * |(c─d)| = |(a─c)| * |(c─b)| := by
  euclid_intros
  euclid_apply Elements.Book1.proposition_10 a b AB as e
  euclid_apply circle_from_points e a as α
  euclid_apply point_on_circle_if e a b α
  euclid_apply circle_points_between a b c α
  euclid_apply Elements.Book1.proposition_11 a b c AB as x
  euclid_apply line_from_points c x as CD
  euclid_apply intersection_circle_line_extending_points α CD c x as d
  euclid_apply line_from_points a d as AD
  euclid_apply line_from_points b d as BD
  euclid_apply Elements.Book3.proposition_31 d a b e AB α
  euclid_apply Elements.Book1.proposition_13 a c x d AB CD
  euclid_apply Elements.Book1.proposition_13 d c b a CD AB
  euclid_apply Elements.Book6.proposition_8 d a b c AD AB BD CD
  have r₁ := Elements.Book6.proposition_16 d a a b c a a d
    ‹(d─a) ∶ (a─b) ∷ (c─a) ∶ (a─d)›
  have r₂ := Elements.Book6.proposition_16 a b b d d b b c
    ‹(a─b) ∶ (b─d) ∷ (d─b) ∶ (b─c)›
  have r₃ := Elements.Book6.proposition_16 d c c a b c c d
    ‹(d─c) ∶ (c─a) ∷ (b─c) ∶ (c─d)›
  have q₁ : |(d─a)| = |(a─d)| := segment_symmetric d a
  have q₂ : |(c─a)| = |(a─c)| := segment_symmetric c a
  have q₃ : |(d─b)| = |(b─d)| := segment_symmetric d b
  have q₄ : |(d─c)| = |(c─d)| := segment_symmetric d c
  have q₅ : |(b─c)| = |(c─b)| := segment_symmetric b c
  refine ⟨d, by euclid_finish, by euclid_finish, by euclid_finish, ?_, ?_, ?_⟩
  · rw [q₃] at r₂; linarith
  · rw [q₁, q₂] at r₁; linarith
  · rw [q₄, q₂, q₅] at r₃; linarith

open Elements.Book5 Elements.Book6 in
/-- `ab` cut at `c`, `cb` the `n`th part of `ab` [Prop. 6.9]. -/
theorem cut_part (n : ℕ+) (hn : 1 < n) : ∀ (a b : Point) (AB : Line),
    distinctPointsOnLine a b AB → ∃ c : Point, between a c b ∧ n * |(c─b)| = |(a─b)| := by
  intro a b AB hab
  obtain ⟨c, hc, hb, hcL, hbc, he⟩ := Elements.Book6.proposition_9 n b a AB
    ⟨hab.2.1, hab.1, Ne.symm hab.2.2⟩
  have hv : (n : ℝ) * |(b─c)| = |(b─a)| := by
    have := congrArg Elements.Book10.Model.val he
    rw [Elements.Book10.Model.val_mult] at this
    exact this
  have q₁ : |(b─c)| = |(c─b)| := segment_symmetric b c
  have q₂ : |(b─a)| = |(a─b)| := segment_symmetric b a
  rcases hbc with h | h
  · exact ⟨c, by euclid_finish, by rw [← q₁, ← q₂]; exact hv⟩
  · exfalso
    subst h
    have : (1 : ℝ) < n := by exact_mod_cast hn
    have : 0 < |(b─c)| := hc
    nlinarith

/-! The cube -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The face `abcd` of a parallelepiped with equal sides `ab`, `ad` at a right angle is a
square [Props. 11.24, 1.34, 1.29]. -/
theorem _root_.Elements.Book11.Parallelepiped.square {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) {s : ℝ}
    (hab : Space.dist a b = s) (had : Space.dist a d = s)
    (hR : Space.angle d a b = ∟) :
    Space.dist b c = s ∧ Space.dist c d = s ∧ Space.angle a b c = ∟ ∧
      Space.angle b c d = ∟ ∧ Space.angle c d a = ∟ := by
  obtain ⟨h₁, h₂⟩ := P.face
  obtain ⟨h₃, h₄, h₅⟩ := P.base_angles
  have := Space.dist_symm c d
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The square face of the cube, from the face of the parallelepiped. -/
theorem squareFace_of (v : ℕ → Space.Point) (s : ℝ) (i j k l : ℕ) (π : Space.Plane)
    (hi : (v i).onPlane π) (hj : (v j).onPlane π) (hk : (v k).onPlane π)
    (hl : (v l).onPlane π) (h₁ : Space.dist (v i) (v j) = s)
    (h₂ : Space.dist (v i) (v l) = s) (h₃ : Space.angle (v l) (v i) (v j) = ∟)
    (h : Space.dist (v j) (v k) = s ∧ Space.dist (v k) (v l) = s ∧
      Space.angle (v i) (v j) (v k) = ∟ ∧ Space.angle (v j) (v k) (v l) = ∟ ∧
      Space.angle (v k) (v l) (v i) = ∟) :
    SquareFace v s (i, j, k, l) := by
  have := Space.dist_symm (v i) (v l)
  exact ⟨⟨π, hi, hj, hk, hl⟩, h₁, h.1, h.2.1, by linarith, h₃, h.2.2⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A cube on `ab` in the plane `π`, its upper face on the side of `p` [Def. 11.25]: the
square on `ab` [Prop. 1.46], `ae` equal to it at right angles to the plane [Props. 11.12,
1.3], and the solid on `ab`, `ad`, `ae` completed [Prop. 11.27]; its faces are squares,
each with a right angle at a corner [Def. 11.3, Prop. 11.10]. `v 0 = a`, `v 1 = b`, the
lower face `v 0`–`v 3` in `π`. -/
theorem exists_cube : ∀ (a b p : Space.Point) (π : Space.Plane),
    a ≠ b ∧ a.onPlane π ∧ b.onPlane π ∧ ¬ p.onPlane π →
    ∃ v : ℕ → Space.Point, Cube v (Space.dist a b) ∧ v 0 = a ∧ v 1 = b ∧
      (∀ i < 4, (v i).onPlane π) ∧ (∀ i, 4 ≤ i → i < 8 → (v i).sameSide p π) := by
  rintro a b p π ⟨hab, ha, hb, hp⟩
  -- the square on `ab` in `π`: its side `ad` at right angles [Prop. 1.46]
  obtain ⟨a', oa⟩ := Space.pull_point a π ha
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hab' : a' ≠ b' := fun h => hab (Space.over_unique π a' a b ⟨oa, h ▸ ob⟩)
  euclid_apply line_from_points a' b' as AB'
  euclid_apply (Elements.Book1.proposition_46 a' b' AB') as (d', e', DE', AD', BE')
  obtain ⟨d, od⟩ := Space.push_point d' π
  have hd := Space.over_on_plane π d' d od
  obtain ⟨AB, oAB⟩ := Space.push_line AB' π
  have aAB := Space.over_on_line π a' AB' a AB ⟨oa, oAB, by euclid_finish⟩
  have bAB := Space.over_on_line π b' AB' b AB ⟨ob, oAB, by euclid_finish⟩
  have dAB : ¬ d.onLine AB := fun h =>
    (by euclid_finish : ¬ d'.onLine AB') (Space.over_on_line' π d' AB' d AB ⟨od, oAB, h⟩)
  have hd₁ : Space.dist a d = Space.dist a b := by
    rw [Space.over_dist π a' d' a d ⟨oa, od⟩, Space.over_dist π a' b' a b ⟨oa, ob⟩]
    euclid_finish
  have hd₂ : Space.angle d a b = ∟ := by
    rw [Space.over_angle π d' a' b' d a b ⟨od, oa, ob⟩]
    euclid_finish
  have had : a ≠ d := fun h => dAB (h ▸ aAB)
  -- `ae` at right angles to `π` on the side of `p`, equal to `ab` [Props. 11.12, 1.3]
  obtain ⟨x, R, hx⟩ := Elements.Book11.perp_on_side a p π ⟨ha, hp⟩
  have hxa : x ≠ a := fun h => R.2.1 (h ▸ ha)
  obtain ⟨AX, aX, xX⟩ := Space.line_from_points a x hxa.symm
  obtain ⟨e, eX, hea, hnb, hae⟩ :=
    Elements.Book11.lay_space a x a b AX ⟨aX, xX, hxa.symm, hab⟩
  have Re := RightToPlane.of_on_line x a e AX π ⟨R, xX, aX, eX, hea⟩
  have hep : e.sameSide p π := Space.same_side_trans e x p π
    ⟨same_side_on_ray e a x AX π ⟨ha, R.2.1, aX, xX, eX, hea, hnb⟩, hx⟩
  have hS : SolidAngle a b d e := fun ψ haψ hbψ hdψ heψ => Re.2.1 (by
    have :=
      Space.plane_unique a b d AB ψ π ⟨hab, aAB, bAB, dAB, haψ, hbψ, hdψ, ha, hb, hd⟩
    exact this ▸ heψ)
  -- the solid completed [Prop. 11.27]
  obtain ⟨c, f, g, h, π₁, π₂, σ₁, σ₂, τ₁, τ₂, P⟩ := complete_solid a b d e hS
  have P₁ := P
  obtain ⟨hπ, -, -, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ,
    aτ, dτ, hτ, eτ, bτ, cτ, gτ, fτ⟩ := P₁
  have hπ₁ : π = π₁ :=
    Space.plane_unique a b d AB π π₁ ⟨hab, aAB, bAB, dAB, ha, hb, hd, a₁, b₁, d₁⟩
  subst hπ₁
  -- the sides and right angles at `a` [Def. 11.3]
  have hea' : Space.angle e a b = ∟ := Re.2.2 b hb (Ne.symm hab)
  have hed : Space.angle e a d = ∟ := Re.2.2 d hd (Ne.symm had)
  -- the opposite sides of the faces are equal [Prop. 11.24], and the angles at `e`, `d`,
  -- `b` of the faces opposite those at `a` equal to them [Prop. 11.10]
  obtain ⟨s₁, s₂⟩ := P.face
  obtain ⟨s₃, s₄⟩ := P.turn₁.face
  obtain ⟨s₅, s₆⟩ := P.turn₂.turn₁.face
  have t₁ := P.top_angle
  have t₂ := P.turn₁.top_angle
  have t₃ := P.turn₂.turn₁.top_angle
  -- each face a square
  have F₀ := P.square rfl hd₁ hd₂
  have F₂ := P.turn₁.square rfl hae hea'
  have F₄ := P.turn₂.turn₁.square hd₁ hae hed
  have u₁ : Space.dist e f = Space.dist a b := by linarith
  have u₂ : Space.dist e h = Space.dist a b := by linarith
  have u₃ : Space.angle h e f = ∟ := by linarith
  have u₄ : Space.dist d c = Space.dist a b := by linarith
  have u₅ : Space.dist d h = Space.dist a b := by linarith
  have u₆ : Space.angle h d c = ∟ := by linarith
  have u₇ : Space.dist b c = Space.dist a b := by linarith
  have u₈ : Space.dist b f = Space.dist a b := by linarith
  have u₉ : Space.angle f b c = ∟ := by linarith
  have F₁ := P.flip.square u₁ u₂ u₃
  have F₅ := P.turn₁.flip.square u₄ u₅ u₆
  have F₃ := P.turn₂.turn₁.flip.square u₇ u₈ u₉
  let v : ℕ → Space.Point := fun n => match n with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  refine ⟨v, ⟨Elements.Book11.dist_pos hab, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro F hF
    simp only [cubeFaces, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact squareFace_of v _ 0 1 2 3 π a₁ b₁ c₁ d₁ rfl hd₁ hd₂ F₀
    · exact squareFace_of v _ 4 5 6 7 π₂ e₂ f₂ g₂ h₂ u₁ u₂ u₃ F₁
    · exact squareFace_of v _ 0 1 5 4 σ₁ aσ bσ fσ eσ rfl hae hea' F₂
    · exact squareFace_of v _ 1 2 6 5 τ₂ bτ cτ gτ fτ u₇ u₈ u₉ F₃
    · exact squareFace_of v _ 3 2 6 7 σ₂ dσ cσ gσ hσ u₄ u₅ u₆ F₅
    · exact squareFace_of v _ 0 3 7 4 τ₁ aτ dτ hτ eτ hd₁ hae hed F₄
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact c₁
    · exact hd
  · -- the upper face is in a plane parallel to `π` [Def. 11.8]
    have side : ∀ q : Space.Point, q.onPlane π₂ → q.sameSide p π := fun q hq =>
      Space.same_side_trans q e p π ⟨same_side_of_parallel q e π π₂ ⟨hπ, hq, e₂⟩, hep⟩
    intro i h₄ h₈
    rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl
    · exact side e e₂
    · exact side f f₂
    · exact side g g₂
    · exact side h h₂

end Elements.Book13
