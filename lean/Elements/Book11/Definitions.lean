import SystemE.Space
import Elements.Book1
import Elements.Book3
import Elements.Book4
import Elements.Book6

/-
Book 11's definitions, over the points, lines and planes of space (`SystemE/Space.lean`).
-/

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- Def. 11.3: the straight line `ab` is at right angles to the plane `π` at `b`: it
makes right angles with every straight line joined to it in the plane. -/
@[simp] abbrev RightToPlane (a b : Space.Point) (π : Space.Plane) : Prop :=
  b.onPlane π ∧ ¬ a.onPlane π ∧
    ∀ c : Space.Point, c.onPlane π → c ≠ b → Space.angle a b c = ∟

/-- Def. 11.4: the plane `π` is at right angles to `σ`: the straight lines drawn in `π` at
right angles to the common section are at right angles to `σ`. -/
@[simp] abbrev PlaneRightToPlane (π σ : Space.Plane) : Prop :=
  π ≠ σ ∧ ∀ a b c : Space.Point, a.onPlane π → b.onPlane π → b.onPlane σ →
    c.onPlane π → c.onPlane σ → b ≠ c → ¬ a.onPlane σ → Space.angle a b c = ∟ →
    RightToPlane a b σ

/-- Def. 11.8: parallel planes do not meet. -/
@[simp] abbrev ParallelPlanes (π σ : Space.Plane) : Prop :=
  ∀ p : Space.Point, p.onPlane π → ¬ p.onPlane σ

/-- Parallel straight lines in space (Def. 1.23): in one plane, and not meeting. -/
def Parallel (L M : Space.Line) : Prop :=
  ∃ π : Space.Plane, L.inPlane π ∧ M.inPlane π ∧
    ∀ p : Space.Point, p.onLine L → ¬ p.onLine M

/-- Straight lines that do not meet. -/
@[simp] abbrev Apart (L M : Space.Line) : Prop :=
  ∀ p : Space.Point, p.onLine L → ¬ p.onLine M

/-- Def. 11.11, for three plane angles: the solid angle at `a` contained by the angles
`bac`, `cad`, `dab`, the straight lines `ab`, `ac`, `ad` not in one plane. -/
def SolidAngle (a b c d : Space.Point) : Prop :=
  ∀ π : Space.Plane, a.onPlane π → b.onPlane π → c.onPlane π → ¬ d.onPlane π

/-- Volumes are a kind of magnitude, as lengths and areas are (Book 6's `Kind`). -/
noncomputable instance : Kind Volume where
  of x h := ⟨x, h⟩
  of_inj := Subtype.mk_eq_mk
  of_add _ _ := Subtype.ext (Positive.coe_add _ _)
  of_lt := Iff.rfl

/-- A straight line of space, as a figure: a length (Book 6's `Figure`), so that Book 6's
proportions `p ∶ q ∷ r ∶ s` take lines in space with lines of System E's plane. -/
structure Seg where
  a : Space.Point
  b : Space.Point

/-- The straight line `ab` of space. -/
abbrev seg (a b : Space.Point) : Seg := ⟨a, b⟩

instance : Figure Seg Length := ⟨fun s => Space.dist s.a s.b⟩

theorem size_seg (a b : Space.Point) : size (seg a b) = Space.dist a b := rfl

/-- A parallelogram `abcd` in space: `ab` parallel to `dc`, and `ad` to `bc`. -/
def IsPgram (a b c d : Space.Point) : Prop :=
  ∃ AB DC AD BC : Space.Line, a.onLine AB ∧ b.onLine AB ∧ d.onLine DC ∧ c.onLine DC ∧
    a.onLine AD ∧ d.onLine AD ∧ b.onLine BC ∧ c.onLine BC ∧ Parallel AB DC ∧
      Parallel AD BC

/-- A parallelogram `abcd` in a plane `π`, with the straight lines of its sides: what
Prop. 1.34 asks. -/
@[simp] abbrev PgramIn (a b c d : Space.Point) (AB DC AD BC : Space.Line)
    (π : Space.Plane) : Prop :=
  a.onLine AB ∧ b.onLine AB ∧ d.onLine DC ∧ c.onLine DC ∧ a.onLine AD ∧ d.onLine AD ∧
  b.onLine BC ∧ c.onLine BC ∧ a ≠ b ∧ a ≠ d ∧ AB.inPlane π ∧ DC.inPlane π ∧
  AD.inPlane π ∧ BC.inPlane π ∧ Apart AB DC ∧ Apart AD BC

/-- A solid contained by parallel planes (11.24), the parallelepiped `abcd`-`efgh`: the
base `abcd` on `π₁`, and `e`, `f`, `g`, `h` over `a`, `b`, `c`, `d` on `π₂`; the faces
`abfe`, `dcgh` on `σ₁`, `σ₂`, and `adhe`, `bcgf` on `τ₁`, `τ₂`. -/
@[simp] abbrev Parallelepiped (a b c d e f g h : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane) : Prop :=
  ParallelPlanes π₁ π₂ ∧ ParallelPlanes σ₁ σ₂ ∧ ParallelPlanes τ₁ τ₂ ∧
  a.onPlane π₁ ∧ b.onPlane π₁ ∧ c.onPlane π₁ ∧ d.onPlane π₁ ∧
  e.onPlane π₂ ∧ f.onPlane π₂ ∧ g.onPlane π₂ ∧ h.onPlane π₂ ∧
  a.onPlane σ₁ ∧ b.onPlane σ₁ ∧ f.onPlane σ₁ ∧ e.onPlane σ₁ ∧
  d.onPlane σ₂ ∧ c.onPlane σ₂ ∧ g.onPlane σ₂ ∧ h.onPlane σ₂ ∧
  a.onPlane τ₁ ∧ d.onPlane τ₁ ∧ h.onPlane τ₁ ∧ e.onPlane τ₁ ∧
  b.onPlane τ₂ ∧ c.onPlane τ₂ ∧ g.onPlane τ₂ ∧ f.onPlane τ₂

/-- The twelve edges of the parallelepiped `abcd`-`efgh`: each on its straight line, each
line in the planes of its two faces, and each vertex off the planes opposite. Taken from
`Parallelepiped.edges`, it is the figure saturation works in. -/
@[simp] abbrev Edges (a b c d e f g h : Space.Point)
    (AB DC EF HG AD BC EH FG AE BF CG DH : Space.Line)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane) : Prop :=
  a.onLine AB ∧ b.onLine AB ∧ d.onLine DC ∧ c.onLine DC ∧ e.onLine EF ∧ f.onLine EF ∧
  h.onLine HG ∧ g.onLine HG ∧ a.onLine AD ∧ d.onLine AD ∧ b.onLine BC ∧ c.onLine BC ∧
  e.onLine EH ∧ h.onLine EH ∧ f.onLine FG ∧ g.onLine FG ∧ a.onLine AE ∧ e.onLine AE ∧
  b.onLine BF ∧ f.onLine BF ∧ c.onLine CG ∧ g.onLine CG ∧ d.onLine DH ∧ h.onLine DH ∧
  AB.inPlane π₁ ∧ AB.inPlane σ₁ ∧ DC.inPlane π₁ ∧ DC.inPlane σ₂ ∧ EF.inPlane π₂ ∧
  EF.inPlane σ₁ ∧ HG.inPlane π₂ ∧ HG.inPlane σ₂ ∧ AD.inPlane π₁ ∧ AD.inPlane τ₁ ∧
  BC.inPlane π₁ ∧ BC.inPlane τ₂ ∧ EH.inPlane π₂ ∧ EH.inPlane τ₁ ∧ FG.inPlane π₂ ∧
  FG.inPlane τ₂ ∧ AE.inPlane σ₁ ∧ AE.inPlane τ₁ ∧ BF.inPlane σ₁ ∧ BF.inPlane τ₂ ∧
  CG.inPlane σ₂ ∧ CG.inPlane τ₂ ∧ DH.inPlane σ₂ ∧ DH.inPlane τ₁ ∧ ¬ a.onPlane π₂ ∧
  ¬ a.onPlane σ₂ ∧ ¬ a.onPlane τ₂ ∧ ¬ b.onPlane π₂ ∧ ¬ b.onPlane σ₂ ∧ ¬ b.onPlane τ₁ ∧
  ¬ c.onPlane π₂ ∧ ¬ c.onPlane σ₁ ∧ ¬ c.onPlane τ₁ ∧ ¬ d.onPlane π₂ ∧ ¬ d.onPlane σ₁ ∧
  ¬ d.onPlane τ₂ ∧ ¬ e.onPlane π₁ ∧ ¬ e.onPlane σ₂ ∧ ¬ e.onPlane τ₂ ∧ ¬ f.onPlane π₁ ∧
  ¬ f.onPlane σ₂ ∧ ¬ f.onPlane τ₁ ∧ ¬ g.onPlane π₁ ∧ ¬ g.onPlane σ₁ ∧ ¬ g.onPlane τ₁ ∧
  ¬ h.onPlane π₁ ∧ ¬ h.onPlane σ₁ ∧ ¬ h.onPlane τ₂

/-- The parallelogram `abcd` of space, as a figure: an area, the triangles `abc`, `acd`.
-/
structure Pgram where
  a : Space.Point
  b : Space.Point
  c : Space.Point
  d : Space.Point

abbrev pgram (a b c d : Space.Point) : Pgram := ⟨a, b, c, d⟩

instance : Figure Pgram Area := ⟨fun p => Space.area p.a p.b p.c + Space.area p.a p.c p.d⟩

theorem size_pgram (a b c d : Space.Point) :
    size (pgram a b c d) = Space.area a b c + Space.area a c d := rfl

/-- The prism on the triangle `abc` with the opposite triangle `def` (`d`, `e`, `f` over
`a`, `b`, `c`), as a figure: a volume, the tetrahedra `abcf`, `abef`, `adef`. -/
structure Prism where
  a : Space.Point
  b : Space.Point
  c : Space.Point
  d : Space.Point
  e : Space.Point
  f : Space.Point

abbrev prism (a b c d e f : Space.Point) : Prism := ⟨a, b, c, d, e, f⟩

instance : Figure Prism Volume := ⟨fun p => Space.volume p.a p.b p.c p.f +
  Space.volume p.a p.b p.e p.f + Space.volume p.a p.d p.e p.f⟩

theorem size_prism (a b c d e f : Space.Point) : size (prism a b c d e f) =
    Space.volume a b c f + Space.volume a b e f + Space.volume a d e f := rfl

/-- The parallelepiped `abcd`-`efgh` as a figure: a volume, the two prisms `abc`-`efg`,
`adc`-`ehg` cut off by the plane through the diagonals `ac`, `eg` (11.28), the six
tetrahedra about the diagonal `ag`. -/
structure Solid where
  a : Space.Point
  b : Space.Point
  c : Space.Point
  d : Space.Point
  e : Space.Point
  f : Space.Point
  g : Space.Point
  h : Space.Point

abbrev solid (a b c d e f g h : Space.Point) : Solid := ⟨a, b, c, d, e, f, g, h⟩

instance : Figure Solid Volume := ⟨fun s => size (prism s.a s.b s.c s.e s.f s.g) +
  size (prism s.a s.d s.c s.e s.h s.g)⟩

theorem size_solid (a b c d e f g h : Space.Point) : size (solid a b c d e f g h) =
    size (prism a b c e f g) + size (prism a d c e h g) := rfl

/-- Def. 6.1 for the parallelograms `abcd`, `efgh` of space: equal angles in order, and
the sides about the equal angles proportional. -/
def SimilarPgrams (a b c d e f g h : Space.Point) : Prop :=
  Space.angle d a b = Space.angle h e f ∧ Space.angle a b c = Space.angle e f g ∧
  Space.angle b c d = Space.angle f g h ∧ Space.angle c d a = Space.angle g h e ∧
  seg d a ∶ seg a b ∷ seg h e ∶ seg e f ∧ seg a b ∶ seg b c ∷ seg e f ∶ seg f g ∧
  seg b c ∶ seg c d ∷ seg f g ∶ seg g h ∧ seg c d ∶ seg d a ∷ seg g h ∶ seg h e

/-- Def. 11.9 for parallelepipeds: similar solid figures are contained by similar planes
equal in number; the faces of `abcd`-`efgh`, `a'b'c'd'`-`e'f'g'h'` similar in order. -/
def SimilarSolids (a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point) : Prop :=
  SimilarPgrams a b c d a' b' c' d' ∧ SimilarPgrams e f g h e' f' g' h' ∧
  SimilarPgrams a b f e a' b' f' e' ∧ SimilarPgrams d c g h d' c' g' h' ∧
  SimilarPgrams a d h e a' d' h' e' ∧ SimilarPgrams b c g f b' c' g' f'

/-- The height of the plane `σ` above the plane `π`: the perpendicular `pq` from a point
`p` of `σ` to `π` is `t`. -/
def Height (σ π : Space.Plane) (t : ℝ) : Prop :=
  ∃ p q : Space.Point, p.onPlane σ ∧ RightToPlane p q π ∧ Space.dist p q = t

/-- Def. 5.10: when four magnitudes are continuously proportional, the first has to the
fourth the cubed ratio of that it has to the second. `CubedRatio c d a b`: `c : d` is the
cubed ratio of `a : b`, `c`, `x`, `y`, `d` continuously proportional in that ratio (Book
8's `CubedRatio`, for magnitudes). -/
def CubedRatio {M N : Type} [Magnitude M] [Magnitude N] (c d : N) (a b : M) : Prop :=
  ∃ x y : N, Proportion c x a b ∧ Proportion x y a b ∧ Proportion y d a b

/-- `p : q` is the cubed ratio of `r : s`, the four figures not degenerate. -/
def CubedRatio' {X Y Z W K L : Type} [Magnitude K] [Kind K] [Magnitude L] [Kind L]
    [Figure X K] [Figure Y K] [Figure Z L] [Figure W L] (p : X) (q : Y) (r : Z) (s : W) :
    Prop :=
  ∃ (hp : 0 < size p) (hq : 0 < size q) (hr : 0 < size r) (hs : 0 < size s),
    CubedRatio (mag p hp) (mag q hq) (mag r hr) (mag s hs)

end Elements.Book11
