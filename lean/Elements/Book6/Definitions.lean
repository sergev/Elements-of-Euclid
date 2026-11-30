import SystemE
import Elements.Book5.Plane
import Elements.Book3.Axioms

/-
Book 6's definitions with ratios: lines and figures as magnitudes, their proportion, and
Def. 6.1, Def. 6.2, the squared and the compounded ratio in the figure.
-/

namespace Elements.Book6

open Elements.Book5

/-- A kind of magnitude in the plane, `Length`, `Area`, `AngleSize` or `ArcSize`: a
positive real is one. -/
class Kind (K : Type) [Magnitude K] where
  of : (x : ℝ) → 0 < x → K
  of_inj {x y : ℝ} {hx : 0 < x} {hy : 0 < y} : of x hx = of y hy ↔ x = y
  of_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    of x hx + of y hy = of (x + y) (by positivity)
  of_lt {x y : ℝ} {hx : 0 < x} {hy : 0 < y} : of x hx < of y hy ↔ x < y

noncomputable instance : Kind Length where
  of x h := ⟨x, h⟩
  of_inj := Subtype.mk_eq_mk
  of_add _ _ := Subtype.ext (Positive.coe_add _ _)
  of_lt := Iff.rfl

noncomputable instance : Kind Area where
  of x h := ⟨x, h⟩
  of_inj := Subtype.mk_eq_mk
  of_add _ _ := Subtype.ext (Positive.coe_add _ _)
  of_lt := Iff.rfl

/-- Angles, a kind of magnitude for Prop. 6.33: System E measures an angle by a real. -/
def AngleSize := {x : ℝ // 0 < x}

noncomputable instance : Magnitude AngleSize := inferInstanceAs (Magnitude {x : ℝ // 0 < x})

/-- Circumferences, another kind: Book 3 measures them by reals. -/
def ArcSize := {x : ℝ // 0 < x}

noncomputable instance : Magnitude ArcSize := inferInstanceAs (Magnitude {x : ℝ // 0 < x})

noncomputable instance : Kind AngleSize where
  of x h := ⟨x, h⟩
  of_inj := Subtype.mk_eq_mk
  of_add _ _ := Subtype.ext (Positive.coe_add _ _)
  of_lt := Iff.rfl

noncomputable instance : Kind ArcSize where
  of x h := ⟨x, h⟩
  of_inj := Subtype.mk_eq_mk
  of_add _ _ := Subtype.ext (Positive.coe_add _ _)
  of_lt := Iff.rfl

/-- The circumference of `circle` from `b` to `c`, away from `s` (`Circle.arc`). -/
structure Arc where
  circle : Circle
  b : Point
  c : Point
  s : Point

/-- The angle `abc` as a figure. -/
notation:71 "∡" a ":" b ":" c:72 => Angle.ofPoints a b c

/-- The circumference of `α` from `b` to `c`, away from `s`, as a figure. -/
notation:71 "⌒" α ":" b ":" c ":" s:72 => Arc.mk α b c s

/--
A figure of System E that is a magnitude of kind `K`: a straight line `(a─b)` a length,
a triangle `△a:b:c`, quadrilateral `□a:b:c:d` or pentagon `⬠a:b:c:d:e` an area, an angle
`∡a:b:c` or a circumference `⌒α:b:c:s` a magnitude of its own kind. `size` is System E's
measure of it, a real; when it is positive, the figure is a magnitude.
-/
class Figure (X : Type) (K : outParam Type) [Magnitude K] [Kind K] where
  size : X → ℝ

export Figure (size)

instance : Figure Segment Length := ⟨Segment.length⟩
instance : Figure Triangle Area := ⟨Triangle.area⟩
instance : Figure Quadrilateral Area := ⟨Quadrilateral.area⟩
instance : Figure Pentagon Area := ⟨Pentagon.area⟩
instance : Figure Angle AngleSize := ⟨Angle.degree⟩
instance : Figure Arc ArcSize := ⟨fun p => p.circle.arc p.b p.c p.s⟩

variable {X Y Z W U V : Type} {K L : Type} [Magnitude K] [Kind K] [Magnitude L] [Kind L]
  [Figure X K] [Figure Y K] [Figure Z L] [Figure W L] [Figure U K] [Figure V K]

/-- The figure `p` as a magnitude, when it is not degenerate. -/
noncomputable def mag (p : X) (h : 0 < size p) : K := Kind.of (size p) h

/--
`p ∶ q ∷ r ∶ s`, "as `p` is to `q`, so is `r` to `s`": four figures, none degenerate, and
proportional (Def. 5.5). `p`, `q` are of one kind, `r`, `s` of one kind, the same or
another. The positivity of each is part of the statement, so that the proportion of
lines `(a─b) ∶ (c─d) ∷ …` says that their ends are distinct.
-/
def Proportional (p : X) (q : Y) (r : Z) (s : W) : Prop :=
  ∃ (hp : 0 < size p) (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s),
    Proportion (mag p hp) (mag q hq) (mag r hr) (mag s hs)

@[inherit_doc] notation:50 p:51 " ∶ " q:51 " ∷ " r:51 " ∶ " s:51 => Proportional p q r s

/-- `p ∶ q` is greater than `r ∶ s` (Def. 5.7), the four figures not degenerate. -/
def GreaterRatio' (p : X) (q : Y) (r : Z) (s : W) : Prop :=
  ∃ (hp : 0 < size p) (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s),
    GreaterRatio (mag p hp) (mag q hq) (mag r hr) (mag s hs)

/-- `p ∶ q` is the squared ratio of `r ∶ s` (Def. 5.9). -/
def SquaredRatio' (p : X) (q : Y) (r : Z) (s : W) : Prop :=
  ∃ (hp : 0 < size p) (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s),
    SquaredRatio (mag p hp) (mag q hq) (mag r hr) (mag s hs)

/--
The compounded ratio, used by Prop. 6.23 and not defined in Book 5. Euclid takes a
magnitude `k`, makes `k : l` the same as the first ratio and `l : m` as the second
(Prop. 6.12), and says that `k : m` is compounded of `k : l` and `l : m`.
`CompoundRatio a b c d e f`: `a : b` is compounded of `c : d` and `e : f`, being the same
as such a `k : m`, with `k`, `l`, `m` of the kind of `c`, `d`.
-/
def CompoundRatio {M N P : Type} [Magnitude M] [Magnitude N] [Magnitude P]
    (a b : N) (c d : M) (e f : P) : Prop :=
  ∃ k l m : M, Proportion c d k l ∧ Proportion e f l m ∧ Proportion a b k m

/-- `p ∶ q` is compounded of `r ∶ s` and `u ∶ v`, the six figures not degenerate. -/
def CompoundRatio' (p : X) (q : Y) (r : Z) (s : W) (u : U) (v : V) : Prop :=
  ∃ (hp : 0 < size p) (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s)
    (hu : 0 < size u) (hv : 0 < size v),
    CompoundRatio (mag p hp) (mag q hq) (mag r hr) (mag s hs) (mag u hu) (mag v hv)

/-! Bridge lemmas: figures as magnitudes. -/

/-- Figures of equal size are equal magnitudes. -/
theorem mag_congr {p : X} {q : Y} {hp : 0 < size p} {hq : 0 < size q}
    (h : size p = size q) : mag p hp = mag q hq :=
  Kind.of_inj.mpr h

theorem mag_inj {p : X} {q : Y} {hp : 0 < size p} {hq : 0 < size q} :
    mag p hp = mag q hq ↔ size p = size q :=
  Kind.of_inj

/-- Two figures together make a third when their sizes add up. -/
theorem mag_add {p : X} {q : Y} {r : U} {hp : 0 < size p} {hq : 0 < size q}
    {hr : 0 < size r} (h : size p + size q = size r) :
    mag p hp + mag q hq = mag r hr := by
  unfold mag
  rw [Kind.of_add]
  exact Kind.of_inj.mpr h

theorem mag_lt {p : X} {q : Y} {hp : 0 < size p} {hq : 0 < size q} :
    mag p hp < mag q hq ↔ size p < size q :=
  Kind.of_lt

theorem size_segment (a b : Point) : size (a─b) = |(a─b)| := rfl
theorem size_angle (a b c : Point) : size (∡a:b:c) = ∠ a:b:c := rfl
theorem size_arc (α : Circle) (b c s : Point) : size (⌒α:b:c:s) = α.arc b c s := rfl
theorem size_triangle (a b c : Point) : size (△a:b:c) = Triangle.area △a:b:c := rfl
theorem size_quadrilateral (a b c d : Point) :
    size (□a:b:c:d) = Triangle.area △a:b:c + Triangle.area △a:c:d := rfl
theorem size_pentagon (a b c d e : Point) : size (⬠a:b:c:d:e) =
    Triangle.area △a:b:c + Triangle.area △a:c:d + Triangle.area △a:d:e := rfl

/-- A straight line is a magnitude when its ends are distinct. -/
theorem size_segment_pos {a b : Point} : 0 < size (a─b) ↔ a ≠ b :=
  ⟨fun h h' => (ne_of_gt h) (zero_segment_onlyif a b h'),
   fun h => lt_of_le_of_ne (segment_gte_zero _) fun h' => h (zero_segment_if a b h'.symm)⟩

/-- A triangle is a magnitude when its vertex is off its base. -/
theorem size_triangle_pos {a b c : Point} {L : Line} (h : distinctPointsOnLine a b L)
    (hc : ¬ c.onLine L) : 0 < size (△a:b:c) :=
  lt_of_le_of_ne (area_gte_zero _) fun h' => hc (degenerated_area_if a b c L ⟨h, h'.symm⟩)

/-- `(a─b)` is `(b─a)`. -/
theorem size_segment_symm (a b : Point) : size (a─b) = size (b─a) :=
  segment_symmetric a b

/-- A triangle doesn't depend on the order of its vertices. -/
theorem size_triangle_rot (a b c : Point) : size (△a:b:c) = size (△b:c:a) :=
  (area_symm_1 b c a).symm

theorem size_triangle_swap (a b c : Point) : size (△a:b:c) = size (△a:c:b) :=
  area_symm_2 a b c

/-- A triangle is a magnitude when its vertex is off its base: the vertex first. -/
theorem size_triangle_pos' {a b c : Point} {L : Line} (h : distinctPointsOnLine b c L)
    (ha : ¬ a.onLine L) : 0 < size (△a:b:c) := by
  rw [size_triangle_rot]
  exact size_triangle_pos h ha

/-- `size p = size q` for the same straight line with its ends either way, or the same
triangle with its vertices in any order. -/
macro "size_perm" : tactic => `(tactic| first
  | rfl
  | exact size_segment_symm _ _
  | exact size_triangle_rot _ _ _
  | exact (size_triangle_rot _ _ _).symm
  | exact size_triangle_swap _ _ _
  | exact (size_triangle_swap _ _ _).trans (size_triangle_rot _ _ _)
  | exact (size_triangle_rot _ _ _).trans (size_triangle_swap _ _ _))

/-- `size p = size q`: the same figure (`size_perm`), or equal by the figure. -/
macro "size_eq" : tactic => `(tactic| first
  | size_perm
  | (simp only [size_segment, size_angle, size_triangle]; euclid_finish))

namespace Proportional

theorem intro {p : X} {q : Y} {r : Z} {s : W} (hp : 0 < size p) (hq : 0 < size q)
    (hr : 0 < size r) (hs : 0 < size s)
    (h : Proportion (mag p hp) (mag q hq) (mag r hr) (mag s hs)) : p ∶ q ∷ r ∶ s :=
  ⟨hp, hq, hr, hs, h⟩

/-- The proportion of the magnitudes, whichever proofs of positivity are given. -/
theorem elim {p : X} {q : Y} {r : Z} {s : W} (h : p ∶ q ∷ r ∶ s) (hp : 0 < size p)
    (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s) :
    Proportion (mag p hp) (mag q hq) (mag r hr) (mag s hs) :=
  let ⟨_, _, _, _, h⟩ := h; h

/-- Figures of equal sizes are proportional alike. The equalities not given are found:
the same figure with its points in another order, or equal by the figure (`size_eq`). -/
theorem congr {p p' : X} {q q' : Y} {r r' : Z} {s s' : W} (h : p ∶ q ∷ r ∶ s)
    (hp : size p = size p' := by size_eq) (hq : size q = size q' := by size_eq)
    (hr : size r = size r' := by size_eq) (hs : size s = size s' := by size_eq) :
    p' ∶ q' ∷ r' ∶ s' := by
  obtain ⟨hp₀, hq₀, hr₀, hs₀, h⟩ := h
  refine ⟨hp ▸ hp₀, hq ▸ hq₀, hr ▸ hr₀, hs ▸ hs₀, ?_⟩
  rwa [mag_congr hp.symm, mag_congr hq.symm, mag_congr hr.symm, mag_congr hs.symm]

end Proportional

/-! Def. 6.1: similar figures. -/

/--
Def. 6.1 for triangles: `abc` and `def` are similar, with the vertices in corresponding
order: equal angles, and the sides about the equal angles proportional.
-/
@[simp]
abbrev similarTriangles (a b c d e f : Point) : Prop :=
  equiangularTriangles a b c d e f ∧
  (a─b) ∶ (b─c) ∷ (d─e) ∶ (e─f) ∧ (b─c) ∶ (c─a) ∷ (e─f) ∶ (f─d) ∧
  (c─a) ∶ (a─b) ∷ (f─d) ∶ (d─e)

/-- Def. 6.1 for quadrilaterals `abcd` and `efgh`, similarly laid down. -/
@[simp]
abbrev similarQuadrilaterals (a b c d e f g h : Point) : Prop :=
  equiangularQuadrilaterals a b c d e f g h ∧
  (d─a) ∶ (a─b) ∷ (h─e) ∶ (e─f) ∧ (a─b) ∶ (b─c) ∷ (e─f) ∶ (f─g) ∧
  (b─c) ∶ (c─d) ∷ (f─g) ∶ (g─h) ∧ (c─d) ∶ (d─a) ∷ (g─h) ∶ (h─e)

/-- Def. 6.1 for pentagons `abcde` and `fghkl`, similarly laid down. -/
@[simp]
abbrev similarPentagons (a b c d e f g h k l : Point) : Prop :=
  equiangularPentagons a b c d e f g h k l ∧
  (e─a) ∶ (a─b) ∷ (l─f) ∶ (f─g) ∧ (a─b) ∶ (b─c) ∷ (f─g) ∶ (g─h) ∧
  (b─c) ∶ (c─d) ∷ (g─h) ∶ (h─k) ∧ (c─d) ∶ (d─e) ∷ (h─k) ∶ (k─l) ∧
  (d─e) ∶ (e─a) ∷ (k─l) ∶ (l─f)

/-- Def. 6.2: `ab` is cut at `c` in extreme and mean ratio, `ac` the greater segment: as
the whole is to the greater segment, so the greater is to the lesser. Book 13 cites it as
Def. 6.3, Heath's number, who has the reciprocal figures of Def. 6.2 that Fitzpatrick
omits. -/
@[simp]
abbrev extremeMeanRatio (a b c : Point) : Prop :=
  between a c b ∧ (a─b) ∶ (a─c) ∷ (a─c) ∶ (c─b)

end Elements.Book6
