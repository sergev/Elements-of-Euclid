import Elements.Book10
import Elements.Book11
import Elements.Book12

/-
Book 13's definitions: the line cut in extreme and mean ratio as lengths, the side of the
decagon, and the regular solids of Defs. 11.12, 11.25–11.28 enclosed in a sphere.
-/

namespace Elements.Book13

open Elements.Book5 Elements.Book10

/-- Def. 6.3 for lengths: `l` cut in extreme and mean ratio, `x` the greater piece: the
rest `y` with `x` makes `l`, and the rectangle on `l`, `y` is the square on `x`
[Prop. 6.17]. -/
def CutExtremeMean (l x : Length) : Prop := ∃ y, x + y = l ∧ rect l y = sq x

/-- `bc`, on the line `BC`, is the side of the equilateral decagon inscribed in `α`, about
the centre `g`: the circumference `bc` away from `g` is a tenth of the circle. -/
def DecagonSide (α : Circle) (g b c : Point) (BC : Line) : Prop :=
  b.onCircle α ∧ c.onCircle α ∧ distinctPointsOnLine b c BC ∧ ¬ g.onLine BC ∧
    10 * α.arc b c g = α.circumference

/-! The regular solids

A solid is its vertices `v 0`, `v 1`, …, numbered after Euclid's letters, and its faces,
listed once as tuples of vertex numbers going round. All faces have the side `s`, and so
are equal [Props. 1.4, 1.8]. Not asserted: that the faces enclose the solid (convexity),
or that vertices not joined by a side are distinct; Euclid shows neither. -/

/-- A triangular face `abc` of `v`: in a plane, equilateral with side `s`. -/
def TriFace (v : ℕ → Space.Point) (s : ℝ) : ℕ × ℕ × ℕ → Prop
  | (a, b, c) =>
    (∃ π : Space.Plane, (v a).onPlane π ∧ (v b).onPlane π ∧ (v c).onPlane π) ∧
    Space.dist (v a) (v b) = s ∧ Space.dist (v b) (v c) = s ∧ Space.dist (v c) (v a) = s

/-- Three points with the sides `s` are a face: they are in a plane [Prop. 11.2]. -/
theorem TriFace.of {v : ℕ → Space.Point} {s : ℝ} {a b c : ℕ} (h₁ : Space.dist (v a) (v b) = s)
    (h₂ : Space.dist (v b) (v c) = s) (h₃ : Space.dist (v c) (v a) = s) : TriFace v s (a, b, c) :=
  ⟨Space.plane_from_points _ _ _, h₁, h₂, h₃⟩

/-- A square face `abcd` of `v` (Def. 1.22): in a plane, equilateral with side `s`, and
right-angled. -/
def SquareFace (v : ℕ → Space.Point) (s : ℝ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (a, b, c, d) =>
    (∃ π : Space.Plane, (v a).onPlane π ∧ (v b).onPlane π ∧ (v c).onPlane π ∧
      (v d).onPlane π) ∧
    Space.dist (v a) (v b) = s ∧ Space.dist (v b) (v c) = s ∧
    Space.dist (v c) (v d) = s ∧ Space.dist (v d) (v a) = s ∧
    Space.angle (v d) (v a) (v b) = ∟ ∧ Space.angle (v a) (v b) (v c) = ∟ ∧
    Space.angle (v b) (v c) (v d) = ∟ ∧ Space.angle (v c) (v d) (v a) = ∟

/-- A pentagonal face `abcde` of `v`: in a plane, equilateral with side `s`, and its
angles `θ`. -/
def PentaFace (v : ℕ → Space.Point) (s θ : ℝ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (a, b, c, d, e) =>
    (∃ π : Space.Plane, (v a).onPlane π ∧ (v b).onPlane π ∧ (v c).onPlane π ∧
      (v d).onPlane π ∧ (v e).onPlane π) ∧
    Space.dist (v a) (v b) = s ∧ Space.dist (v b) (v c) = s ∧
    Space.dist (v c) (v d) = s ∧ Space.dist (v d) (v e) = s ∧
    Space.dist (v e) (v a) = s ∧
    Space.angle (v e) (v a) (v b) = θ ∧ Space.angle (v a) (v b) (v c) = θ ∧
    Space.angle (v b) (v c) (v d) = θ ∧ Space.angle (v c) (v d) (v e) = θ ∧
    Space.angle (v d) (v e) (v a) = θ

/-- The faces of 13.13's pyramid `EFGK`: the base `EFG` (`0`, `1`, `2`), the apex `K`
(`3`). -/
def pyramidFaces : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 1, 3), (1, 2, 3), (2, 0, 3)]

/-- The pyramid of 13.13 (Def. 11.12): contained by four equal equilateral triangles. -/
def RegularPyramid (v : ℕ → Space.Point) (s : ℝ) : Prop :=
  0 < s ∧ ∀ f ∈ pyramidFaces, TriFace v s f

/-- The faces of 13.14's octahedron: the square `EFGH` (`0`–`3`), the apexes `L` (`4`)
and `M` (`5`) on either side. -/
def octahedronFaces : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4), (0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 0, 5)]

/-- Def. 11.26: an octahedron, contained by eight equal equilateral triangles. -/
def Octahedron (v : ℕ → Space.Point) (s : ℝ) : Prop :=
  0 < s ∧ ∀ f ∈ octahedronFaces, TriFace v s f

/-- The faces of 13.15's cube: the square `EFGH` (`0`–`3`), and `KLMN` (`4`–`7`) over
`E`, `F`, `G`, `H`; each face begins at a corner and goes round as the bases of Book 11's
parallelepiped turned (`Parallelepiped.turn₁`, `.turn₂`, `.flip`). -/
def cubeFaces : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 3), (4, 5, 6, 7), (0, 1, 5, 4), (1, 2, 6, 5), (3, 2, 6, 7), (0, 3, 7, 4)]

/-- Def. 11.25: a cube, contained by six equal squares. -/
def Cube (v : ℕ → Space.Point) (s : ℝ) : Prop := 0 < s ∧ ∀ f ∈ cubeFaces, SquareFace v s f

/-- The faces of 13.16's icosahedron: the pole `Z` (`0`), the pentagon `QRSTU` (`1`–`5`),
the pentagon `LMNOP` (`6`–`10`), `L` between `Q` and `R`, and the pole `X` (`11`). -/
def icosahedronFaces : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
   (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
   (1, 6, 10), (6, 2, 7), (7, 3, 8), (8, 4, 9), (9, 5, 10),
   (11, 6, 7), (11, 7, 8), (11, 8, 9), (11, 9, 10), (11, 10, 6)]

/-- Def. 11.27: an icosahedron, contained by twenty equal equilateral triangles. -/
def Icosahedron (v : ℕ → Space.Point) (s : ℝ) : Prop :=
  0 < s ∧ ∀ f ∈ icosahedronFaces, TriFace v s f

/-- The faces of 13.17's dodecahedron: the cube of `cubeFaces` (`0`–`7`), and the ridge
over its `k`th face, `8 + 2 k` and `9 + 2 k`. Each face is Euclid's `BWCVU`: a side `BC`
of the cube, `W` an end of the ridge over one face at `BC`, and the ridge `VU` over the
other. -/
def dodecahedronFaces : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 8, 1, 13, 12), (0, 18, 3, 9, 8), (0, 12, 4, 19, 18), (2, 14, 1, 8, 9),
   (5, 13, 1, 14, 15), (2, 9, 3, 16, 17), (2, 17, 6, 15, 14), (7, 16, 3, 18, 19),
   (5, 10, 4, 12, 13), (7, 19, 4, 10, 11), (5, 15, 6, 11, 10), (7, 11, 6, 17, 16)]

/-- Def. 11.28: a dodecahedron, contained by twelve equal, equilateral, and equiangular
pentagons. -/
def Dodecahedron (v : ℕ → Space.Point) (s : ℝ) : Prop :=
  0 < s ∧ ∃ θ, ∀ f ∈ dodecahedronFaces, PentaFace v s θ f

/-- The solid with the `n` vertices `v` is enclosed in the sphere about `o` with the
radius `r`: its vertices are on the surface (Def. 11.14, Book 12's `sphere o r`). -/
def Enclosed (n : ℕ) (v : ℕ → Space.Point) (o : Space.Point) (r : ℝ) : Prop :=
  ∀ i < n, Space.dist o (v i) = r

theorem Enclosed.zero {v : ℕ → Space.Point} {o : Space.Point} {r : ℝ} : Enclosed 0 v o r :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

/-- One vertex more on the sphere. -/
theorem Enclosed.succ {n : ℕ} {v : ℕ → Space.Point} {o : Space.Point} {r : ℝ}
    (h : Enclosed n v o r) (hn : Space.dist o (v n) = r) : Enclosed (n + 1) v o r :=
  fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact h i h'
    · exact hn

end Elements.Book13
