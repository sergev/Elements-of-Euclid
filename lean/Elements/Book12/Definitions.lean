import Elements.Book10
import Elements.Book11

/-
Book 12's definitions: figures as sets of points with an area or a volume, the cone,
cylinder and sphere of Book 11's definitions, polygons of any number of sides, pyramids
and polyhedra.
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! Figures of the plane -/

/-- The area of a figure, the set of its points. -/
opaque areaOf : Set Point → ℝ

/-- Def. 1.15: the circle `α` with what it contains. -/
def disc (α : Circle) : Set Point := {p | p.insideCircle α ∨ p.onCircle α}

/-- The straight line `L` with its side on which `s` is. -/
def halfPlane (L : Line) (s : Point) : Set Point := {p | p.onLine L ∨ p.sameSide s L}

/-- The triangle `abc` with what it contains. -/
def triangle (a b c : Point) (AB BC CA : Line) : Set Point :=
  halfPlane AB c ∩ halfPlane BC a ∩ halfPlane CA b

/-- The quadrilateral `abcd` with what it contains. -/
def quadrangle (a b c d : Point) (AB BC CD DA : Line) : Set Point :=
  halfPlane AB c ∩ halfPlane BC d ∩ halfPlane CD a ∩ halfPlane DA b

/-- Def. 3.6: the segment of `α` cut off by `L` on the side of `s`. -/
def segment (α : Circle) (L : Line) (s : Point) : Set Point := disc α ∩ halfPlane L s

/-- A figure is bounded: some circle about a centre contains it. -/
def Bounded (S : Set Point) : Prop := ∃ (α : Circle) (o : Point), o.isCentre α ∧ S ⊆ disc α

instance : Figure (Set Point) Area := ⟨areaOf⟩

/-! Figures of space -/

/-- The volume of a solid, the set of its points. -/
opaque volumeOf : Set Space.Point → ℝ

/-- The plane `π` with its side on which `s` is. -/
def halfSpace (π : Space.Plane) (s : Space.Point) : Set Space.Point :=
  {p | p.onPlane π ∨ p.sameSide s π}

/-- Def. 11.14: the sphere about `o` with the radius `r`, with what it contains. Euclid's
is a semicircle carried round its diameter: here, the points at most `r` from `o`. -/
def sphere (o : Space.Point) (r : ℝ) : Set Space.Point := {p | Space.dist o p ≤ r}

/-- A solid is bounded: some sphere contains it. -/
def SBounded (S : Set Space.Point) : Prop := ∃ o r, S ⊆ sphere o r

/-- The pyramid `abcd` with what it contains: `π₁`, …, `π₄` are the planes of the faces
opposite `a`, …, `d`. -/
def tetrahedron (a b c d : Space.Point) (π₁ π₂ π₃ π₄ : Space.Plane) : Set Space.Point :=
  halfSpace π₁ a ∩ halfSpace π₂ b ∩ halfSpace π₃ c ∩ halfSpace π₄ d

instance : Figure (Set Space.Point) Volume := ⟨volumeOf⟩

/-- An area as a figure: Euclid's "some area `S`", to which the circle has a ratio
(12.2). -/
instance : Figure Area Area := ⟨fun x => x.val⟩

/-- A volume as a figure: "some solid" (12.5). -/
instance : Figure Volume Volume := ⟨fun x => x.val⟩

theorem mag_area (S : Area) (h : 0 < size S) : mag S h = S := rfl

theorem mag_volume (S : Volume) (h : 0 < size S) : mag S h = S := rfl

/-- The figure `R` of System E's plane, placed on the plane `π` (`π.over`). -/
def placed (π : Space.Plane) (R : Set Point) : Set Space.Point :=
  {q | ∃ q' ∈ R, π.over q' q}

/-- The solid with the base `R` on `π` and the apex `t`: the straight lines from `t` to
the base. -/
def coneOver (t : Space.Point) (π : Space.Plane) (R : Set Point) : Set Space.Point :=
  {p | p = t ∨ ∃ q ∈ placed π R, p = q ∨ Space.between t p q}

/-- The upright solid on the base `R` on `π`, on the side of `s`, of the height `h`: the
perpendiculars to `π` from the base. -/
def columnOver (π : Space.Plane) (s : Space.Point) (h : ℝ) (R : Set Point) :
    Set Space.Point :=
  {p | ∃ q ∈ placed π R, p = q ∨
    (RightToPlane p q π ∧ p.sameSide s π ∧ Space.dist p q ≤ h)}

/-- Defs. 11.18–11.20: a cone with the apex `t` and the base `α` on `π`: `o'`, the
centre of `α`, is `o` on `π`, and the axis `to` is at right angles to the base. Euclid's
is a right-angled triangle carried round a side. -/
def Cone (t o : Space.Point) (π : Space.Plane) (o' : Point) (α : Circle) : Prop :=
  o'.isCentre α ∧ π.over o' o ∧ RightToPlane t o π

/-- The cone with the apex `t` on the circle `α` of `π`, with what it contains. -/
def cone (t : Space.Point) (π : Space.Plane) (α : Circle) : Set Space.Point :=
  coneOver t π (disc α)

/-- Defs. 11.21–11.23: the cylinder on the circle `α` of `π` with the axis `ot`, with
what it contains. Euclid's is a rectangle carried round a side. -/
def cylinder (t o : Space.Point) (π : Space.Plane) (α : Circle) : Set Space.Point :=
  columnOver π t (Space.dist t o) (disc α)

/-- Def. 11.24: similar cones and cylinders have their axes and the diameters of their
bases proportional: the axes `to`, `t₁o₁`, the diameters `bd`, `fh`. -/
def SimilarCones (t o : Space.Point) (b d : Point) (t₁ o₁ : Space.Point) (f h : Point) :
    Prop :=
  seg t o ∶ (b─d) ∷ seg t₁ o₁ ∶ (f─h)

/-! Polygons of any number of sides -/

/-- A polygon of `n + 3` sides, `v 0`, …, `v (n + 2)`, the vertices going round:
`v (i + (n + 3)) = v i`. It is convex, with its sides on `L i`: the other vertices are
on one side of each. -/
def ConvexPolygon (n : ℕ) (v : ℕ → Point) (L : ℕ → Line) : Prop :=
  (∀ i, v (i + (n + 3)) = v i) ∧ (∀ i, L (i + (n + 3)) = L i) ∧
  (∀ i, distinctPointsOnLine (v i) (v (i + 1)) (L i)) ∧
  ∀ i j, j < n + 1 → (v (i + 2 + j)).sameSide (v (i + 2)) (L i)

/-- The triangles `v 0`, `v (i + 1)`, `v (i + 2)`, `i < k`, together. -/
noncomputable def fan (v : ℕ → Point) : ℕ → ℝ
  | 0 => 0
  | k + 1 => fan v k + Triangle.area △ v 0 : v (k + 1) : v (k + 2)

/-- A polygon as a figure: an area, the triangles about `v 0`. -/
structure Polygon where
  n : ℕ
  v : ℕ → Point

/-- The polygon `v 0`, …, `v (n + 2)`. -/
abbrev polygon (n : ℕ) (v : ℕ → Point) : Polygon := ⟨n, v⟩

noncomputable instance : Figure Polygon Area := ⟨fun P => fan P.v (P.n + 1)⟩

theorem size_polygon (n : ℕ) (v : ℕ → Point) : size (polygon n v) = fan v (n + 1) := rfl

/-- Def. 6.1 for polygons: the angles equal in order, and the sides about the equal
angles proportional. -/
def SimilarPolygons (v w : ℕ → Point) : Prop :=
  ∀ i, ∠ v i : v (i + 1) : v (i + 2) = ∠ w i : w (i + 1) : w (i + 2) ∧
    (v i─v (i + 1)) ∶ (v (i + 1)─v (i + 2)) ∷ (w i─w (i + 1)) ∶ (w (i + 1)─w (i + 2))

/-- Def. 4.3: the polygon is inscribed in the circle `α`. -/
def Inscribed (n : ℕ) (v : ℕ → Point) (L : ℕ → Line) (α : Circle) : Prop :=
  ConvexPolygon n v L ∧ ∀ i, (v i).onCircle α

/-! Pyramids -/

/-- A pyramid on a triangle as a figure: a volume, Book 11's tetrahedron. -/
structure Pyramid where
  a : Space.Point
  b : Space.Point
  c : Space.Point
  d : Space.Point

/-- The pyramid with the base `abc` and the apex `d`. -/
abbrev pyramid (a b c d : Space.Point) : Pyramid := ⟨a, b, c, d⟩

instance : Figure Pyramid Volume := ⟨fun p => Space.volume p.a p.b p.c p.d⟩

theorem size_pyramid (a b c d : Space.Point) :
    size (pyramid a b c d) = Space.volume a b c d := rfl

/-- A triangle of space as a figure: an area. -/
structure Tri where
  a : Space.Point
  b : Space.Point
  c : Space.Point

/-- The triangle `abc` of space. -/
abbrev tri (a b c : Space.Point) : Tri := ⟨a, b, c⟩

instance : Figure Tri Area := ⟨fun p => Space.area p.a p.b p.c⟩

theorem size_tri (a b c : Space.Point) : size (tri a b c) = Space.area a b c := rfl

/-- Def. 6.1 for the triangles `abc`, `def` of space. -/
def SimilarTri (a b c d e f : Space.Point) : Prop :=
  Space.angle b a c = Space.angle e d f ∧ Space.angle a b c = Space.angle d e f ∧
  Space.angle a c b = Space.angle d f e ∧
  seg a b ∶ seg b c ∷ seg d e ∶ seg e f ∧ seg b c ∶ seg c a ∷ seg e f ∶ seg f d ∧
  seg c a ∶ seg a b ∷ seg f d ∶ seg d e

/-- Def. 11.9 for pyramids: similar solid figures are contained by similar planes equal
in number; the faces of `abcd`, `efgh` similar in order. -/
def SimilarPyramids (a b c d e f g h : Space.Point) : Prop :=
  SimilarTri a b c e f g ∧ SimilarTri a b d e f h ∧ SimilarTri b c d f g h ∧
  SimilarTri a c d e g h

/-- The height of the apex `t` above the plane `π` of the base: the perpendicular from
`t` to `π` is `h`. -/
def ApexHeight (t : Space.Point) (π : Space.Plane) (h : ℝ) : Prop :=
  ∃ q, RightToPlane t q π ∧ Space.dist t q = h

/-- The polygon `v` of the plane `π`: the convex polygon `v'` of System E's plane,
placed on `π`. -/
def PolygonOn (π : Space.Plane) (n : ℕ) (v : ℕ → Space.Point) (v' : ℕ → Point)
    (L : ℕ → Line) : Prop :=
  ConvexPolygon n v' L ∧ ∀ i, π.over (v' i) (v i)

/-- The pyramids `v 0`, `v (i + 1)`, `v (i + 2)`, `t`, `i < k`, together. -/
noncomputable def sfan (t : Space.Point) (v : ℕ → Space.Point) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sfan t v k + Space.volume (v 0) (v (k + 1)) (v (k + 2)) t

/-- A pyramid on a polygon as a figure: a volume, the pyramids on the triangles about
`v 0`. -/
structure PyramidOn where
  t : Space.Point
  n : ℕ
  v : ℕ → Space.Point

/-- The pyramid with the apex `t` on the polygon `v 0`, …, `v (n + 2)`. -/
abbrev pyramidOn (t : Space.Point) (n : ℕ) (v : ℕ → Space.Point) : PyramidOn := ⟨t, n, v⟩

noncomputable instance : Figure PyramidOn Volume := ⟨fun P => sfan P.t P.v (P.n + 1)⟩

theorem size_pyramidOn (t : Space.Point) (n : ℕ) (v : ℕ → Space.Point) :
    size (pyramidOn t n v) = sfan t v (n + 1) := rfl

/-- Def. 11.9 for pyramids on polygons: the bases similar, and the triangles about the
apexes `t`, `u` similar in order. -/
def SimilarPyramidsOn (t : Space.Point) (v : ℕ → Space.Point) (v' : ℕ → Point)
    (u : Space.Point) (w : ℕ → Space.Point) (w' : ℕ → Point) : Prop :=
  SimilarPolygons v' w' ∧ ∀ i, SimilarTri (v i) (v (i + 1)) t (w i) (w (i + 1)) u

/-- Def. 11.13: a prism `abc`-`def` on the plane `π`: the triangles `abc`, `def`
opposite, the other faces parallelograms; `d` is not in the plane of `abc`. -/
def IsPrism (a b c d e f : Space.Point) (π : Space.Plane) : Prop :=
  IsPgram a b e d ∧ IsPgram b c f e ∧ IsPgram a c f d ∧
  a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ SolidAngle d a b c

/-! Polyhedra about a centre -/

/-- A polyhedron about `o`, for 12.17: the pyramids from `o` on its faces, the triangles
`a i`, `b i`, `c i`, `i ≤ m`. -/
structure Polyhedron where
  o : Space.Point
  m : ℕ
  a : ℕ → Space.Point
  b : ℕ → Space.Point
  c : ℕ → Space.Point

/-- The pyramids on the faces before the `k`th, together. -/
noncomputable def Polyhedron.sum (P : Polyhedron) : ℕ → ℝ
  | 0 => 0
  | k + 1 => P.sum k + Space.volume (P.a k) (P.b k) (P.c k) P.o

noncomputable instance : Figure Polyhedron Volume := ⟨fun P => P.sum (P.m + 1)⟩

/-- The polyhedron is inscribed in the sphere about its centre with the radius `r`. -/
def Polyhedron.InscribedIn (P : Polyhedron) (r : ℝ) : Prop :=
  ∀ i ≤ P.m, Space.dist P.o (P.a i) = r ∧ Space.dist P.o (P.b i) = r ∧
    Space.dist P.o (P.c i) = r

/-- The polyhedron doesn't touch the sphere about its centre with the radius `r`: the
plane of each face is further off. -/
def Polyhedron.Clear (P : Polyhedron) (r : ℝ) : Prop :=
  ∀ i ≤ P.m, ∀ π : Space.Plane, (P.a i).onPlane π → (P.b i).onPlane π →
    (P.c i).onPlane π → ∀ p : Space.Point, p.onPlane π → r < Space.dist P.o p

/-- Def. 11.9 for polyhedra about their centres: the pyramids similar, each to each. -/
def Polyhedron.Similar (P Q : Polyhedron) : Prop :=
  P.m = Q.m ∧ ∀ i ≤ P.m, SimilarPyramids (P.a i) (P.b i) (P.c i) P.o (Q.a i) (Q.b i)
    (Q.c i) Q.o

end Elements.Book12
