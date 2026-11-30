import Elements.Book12.Definitions
import Elements.Book12.Axioms
import Elements.Book12.Lemmas
import Elements.Book12.Pyramid
import Elements.Book12.Slice
import Elements.Book12.Prop01
import Elements.Book12.Prop02
import Elements.Book12.Prop03
import Elements.Book12.Prop04
import Elements.Book12.Prop05
import Elements.Book12.Prop06
import Elements.Book12.Prop07
import Elements.Book12.Prop08
import Elements.Book12.Prop09
import Elements.Book12.Solids
import Elements.Book12.Prop10
import Elements.Book12.Prop11
import Elements.Book12.Prop12
import Elements.Book12.Prop13
import Elements.Book12.Prop14
import Elements.Book12.Prop15
import Elements.Book12.Prop16
import Elements.Book12.Above
import Elements.Book12.Section
import Elements.Book12.Globe
import Elements.Book12.Polyhedron
import Elements.Book12.Prop17
import Elements.Book12.Prop18

/-
Book 12: proportional stereometry by the method of exhaustion. Design note; the
propositions are imported above as they are written.

## Curved figures: regions

A figure is the set of its points: `Set Point` in System E's plane, `Set Space.Point` in
space, with `areaOf : Set Point → ℝ` and `volumeOf : Set Space.Point → ℝ`, both opaque.
The other choice, a primitive magnitude for each curved figure (`circleArea`,
`segmentArea`, `cylinderVolume`, …) with an axiom for each comparison and each cut that
Euclid makes, needs some fifteen axioms, and each containment (the inscribed square in
the circle, the prism in the cylinder) is assumed. With regions there are three axioms in
the plane and three in space, the same three, and every containment is proved.

The figures are closed, and are built from two kinds of piece, so that a cut is an
intersection:
- `disc α`: the points inside or on `α` (Def. 1.15, the circle with what it contains);
- `halfPlane L s`: the points of `L` and those on the side of `s`;
- `triangle a b c AB BC CA`: the three half-planes; `segment α L s` (Def. 3.6):
  `disc α ∩ halfPlane L s`; an inscribed polygon: the circle with its segments cut off;
- in space `halfSpace π s`, `sphere o r` (below), and the solids on a figure of a plane
  (`coneOver`, `columnOver`, below).

## Axioms (`Elements/Book12/Axioms.lean`)

In the plane, with `Bounded S`: `S` is inside some circle.
- `area_mono`: `S ⊆ T`, `T` bounded, gives `areaOf S ≤ areaOf T`. Euclid: the whole is
  greater than the part (C.N. 5), "for it is enclosed by it".
- `area_cut`: a bounded `S` cut by a straight line `L` is the parts together,
  `areaOf S = areaOf (S ∩ halfPlane L s) + areaOf (S ∩ halfPlane L t)`, `s` and `t` on
  opposite sides. Euclid: the circle is the polygon and the segments (C.N. 2).
- `area_triangle`: `areaOf (triangle a b c AB BC CA) = Triangle.area △a:b:c`.

In space the same: `volume_mono`, `volume_cut` (by a plane), and `volume_pyramid`,
`volumeOf (coneOver t π (triangle a' b' c' AB BC CA)) = Space.volume a b c t`: the pyramid
"constructed from one plane to one point" (Def. 11.12), the straight lines from the apex
to the triangle. (The note first had the pyramid as four half-spaces; that the two are
one figure is not proved.) And `sphere_less`, for 12.18: a solid less than a sphere is a
sphere about the same centre, Euclid's "some sphere less than `DEF`".

Each is true in ℝ², ℝ³ of the outer Lebesgue measure: it is monotone, a half-plane is
measurable (Carathéodory: it cuts every set additively), and a line is null, so that the
two closed halves may share it. An unbounded set would have no real area, hence
`Bounded`; its area is not used. No general additivity is assumed: Euclid cuts only by
straight lines and planes.

Not axioms, proved from these in `Lemmas.lean`: an area is not negative; a bounded
figure on a straight line has no area (cut by the line, it is twice itself: tried, four
lines). So closed pieces that share a side add up, and nothing is
said of open figures.

No axiom for the fourth proportional: `Area.fourth` (`Positive.fourth`) is a fact of the
model, as in 6.31, and the same for volumes (`Contrived`, in `Lemmas.lean`). Euclid's
"let it be contrived that as `S` is to the circle `ABCD`, so the circle `EFGH` to `T`" is
that, with a comment where it is used (12.2, 12.5, 12.10–12.12, 12.18). No other axiom for curved solids: they are regions (below), and `solid_cut` of
Book 11 remains the only other axiom.

## Magnitudes and ratios

`instance : Figure (Set Point) Area := ⟨areaOf⟩` and
`instance : Figure (Set Space.Point) Volume := ⟨volumeOf⟩`: a region is a figure of Book
6, a magnitude when its size is positive, and ratios are `p ∶ q ∷ r ∶ s`, mixing regions
with System E's and Book 11's figures: `disc α ∶ disc β ∷ □b:d:x:y ∶ □f:h:z:u`. Nothing
of Book 5 or Book 6 changes. An `Area` or a `Volume` is itself a figure, for Euclid's
"some area `S`". The squares on the diameters are quadrilaterals given in
the hypotheses (Book 4's `square`), as 6.22 takes its figures.

## Definitions (`Elements/Book12/Definitions.lean`)

Curved solids stand on a region of System E's plane, carried to a plane `π` of space by
Book 11's `π.over`: `placed π R`. Two solids on it:
- `coneOver t π R`: `t`, and the points of the straight lines from `t` to `placed π R`;
- `columnOver π s h R`: the points at most `h` above `placed π R` on the side of `s`,
  on the perpendiculars to `π`.

Both are monotone in `R` and take a cut of `R` by a line to a cut by a plane (through
`t`, or at right angles to `π`). So every containment and cut of 12.10–12.15 is the
planar one of 12.2, lifted: the lemmas are `coneOver_mono`, `coneOver_cut`,
`columnOver_mono`, `columnOver_cut`. Then
- Defs. 11.18–11.20: `cone t π α := coneOver t π (disc α)`, with
  `Cone t o π o' α`: `o'` the centre of `α`, over `o`, and the axis `to` at right angles
  to `π`;
- Defs. 11.21–11.23: `cylinder t o π α := columnOver π t (Space.dist t o) (disc α)`;
- Def. 11.24: `SimilarCones`, axes and diameters of the bases proportional;
- Def. 11.14: `sphere o r`: the points at most `r` from `o`; Def. 11.17, its diameter: a
  straight line `ab` with `Space.dist a b = r + r`.

Euclid defines these by revolution (a right-angled triangle, a rectangle, a semicircle
carried round); they are stated by their points, which the doc comments say.

Pyramids need no regions (12.3–12.9 are Book 11's volumes throughout):
- `pyramid a b c d`, a `Figure` of size `Space.volume a b c d`; `tri a b c`, its base,
  of size `Space.area a b c`;
- on a polygon: `pyramidOn t n v`, the fan of tetrahedra `v 0`, `v (i + 1)`,
  `v (i + 2)`, `t`; its base is a polygon of System E on the plane (`PolygonOn`);
- prisms are Book 11's `prism`; `IsPrism a b c d e f π` says the three faces are
  parallelograms, and `d` is off the plane of `abc`; its three pyramids are Euclid's of
  12.7 with the triangles exchanged;
- of the same height: `ApexHeight t π h`, the perpendicular from `t` to `π` is `h`;
- Def. 11.9: `SimilarPyramids`, the four faces similar triangles (`SimilarTri`, Def. 6.1
  with `Space.angle` and `seg`), as `SimilarSolids` is for parallelepipeds; on polygons,
  `SimilarPyramidsOn`: the bases similar and the triangles about the apexes;
- 12.8, 12.9 complete the parallelepiped on the pyramid (`complete_solid`): it is six of
  the pyramid (`solid_six`: 11.28, 12.7's corollary), so 11.33 (from the solid angle
  alone, `proposition_33_corner`) and 11.34 carry over;
- 12.4's "cut again in the same way": `Space.mid a b` (chosen, 1.10 in space) and
  `prismsIn n a b c d`, the prisms of `n` cuts, by recursion on `n`.

The upright prism on a triangle is Book 11's `prism` (`Upright.volume`, in `Solids.lean`).
A pyramid is the part of space within its four planes: a point within them is on a
straight line from the apex to the base (`ray_inside`, `in_pyramid`: the crossbar, twice,
in the plane through the apex, an angle and the point), and the pyramid is in every
convex solid that has its angles (`pyramid_sub`); so a convex solid with the angles of a
pyramid, within its planes, has its volume (`tetra`, in `Pyramid.lean`). The prism is the
part of space within five planes: the base and the parallel plane through `def`
(`slab_eq`, from `Slice`), and the upright planes on the sides (`columnOver_inter`). The
planes through `a`, `b`, `f` and `a`, `e`, `f` cut it (`volume_cut`) into three parts,
each within the four planes of one of the pyramids `abcf`, `abef`, `adef`. 12.17's cells
are compared with their pyramids by the same lemmas (`cell`).

## Polygons of any number of sides

A polygon of `n + 3` sides is `v : ℕ → Point`, going round: `v (i + (n + 3)) = v i`, so
that the next vertex is always `v (i + 1)` and "similarly" is induction on `i`, as in
Book 8. (`ℕ →` with a period, not `Fin`: no arithmetic in `Fin`, and the doubling of
12.2 is `w (2 * i) = v i`.)
- `ConvexPolygon n v L`: sides on `L i`, the other vertices on one side of each (Book
  4's figures, for any number);
- `polygon n v`, a `Figure` of size `fan v (n + 1)`: the triangles `v 0`, `v (i + 1)`,
  `v (i + 2)` together, as `□` and `⬠` are in Book 6;
- `Inscribed n v L α` (Def. 4.3): convex, the vertices on `α`. Convexity is the order
  round the circle;
- `SimilarPolygons v w` (Def. 6.1): equal angles, and the sides about them
  proportional, for every `i`.

12.1 needs 6.20 for any number: the triangles of the two fans are similar, by induction
along the fan (6.6, and the angle at `v (i + 1)` cut by `v 0`, from convexity). Proved
in `Prop01.lean`.

12.17's polyhedron is a family of pyramids about the centre, which is all that the
corollary and 12.18 use: `Polyhedron` has the centre `o` and triangular faces `a i`,
`b i`, `c i`, `i ≤ m` (Euclid's quadrilaterals `KBOS` cut in two); its size is the
pyramids from `o` together. `P.InscribedIn r`: the vertices at `r` from `o`; `P.Clear s`:
the plane of each face is more than `s` from `o`; `P.Similar Q`: the pyramids similar,
each to each. Euclid's "enclosed, so less" is part of 12.17's conclusion (third example
below), proved from `volume_mono` and `volume_cut` by cutting each sphere with the
planes through the centre and the edges; in each piece the comparison is with one
pyramid. This is the heaviest use of the axioms, and the main risk of the book.

## Exhaustion

`Lemmas.lean` has, for a circle `α` about `o`:
- `Gon α o n θ v L`: a polygon of `n + 3` equal sides about the centre, each subtending
  the angle `θ` there, with the other vertices on the side of the centre from each side;
  `IsGon α o k v L`, the polygon of `4 · 2ᵏ` sides, is `Gon α o (gonN k) (∟ / 2 ^ k)`.
  `gon_base` (the square on two diameters at right angles, 4.6), `gon_double` (each
  circumference cut in half, 3.30: `w (2 * i) = v i`), `Gon.inscribed`, `Gon.similar`
  (two of the same `n`, `θ`, in two circles, are similar: 1.5, 1.32 on the triangles at
  the centres);
- `cap α o L`, the segment beyond `L` from the centre, and `cap_cut`: a segment is the
  triangle on its base to the middle of its circumference, and the two segments left
  (`area_cut` twice);
- `triangle_gt_half`: that triangle is more than half the segment (the parallelogram
  on the base, touching the circle, contains the segment: `area_mono`, and a corner of
  it is outside); `square_gt_half` the same for the inscribed square and the circle;
- `Stage`, `stages`: the polygons one after another, the circle being each polygon and
  the segments about it; `exists_gon` (each is less than the circle), and
  `exhaust_circle`: for any area `e` there is `k` and an `IsGon` with the circle less
  the polygon less than `e`: 10.1 (`Elements.Book10.proposition_1`) on the sequence of
  the circle and the remainders, the segments about the polygon of `4 · 2ᵏ` sides.

One half of 12.2. Let `sq BD : sq FH :: α : S` with `S` less than the circle `β`, and
`e` the excess of `β` over `S`. By `exhaust_circle` a polygon `w` in `β` leaves less
than `e`, so it is greater than `S`. The polygon `v` of the same `k` in `α` is similar
to it (`Gon.similar`), so `v : w :: sq BD : sq FH` [12.1] `:: α : S` [5.11], alternately
`α : v :: S : w` [5.16]; `α` is greater than `v` (`exists_gon`), so `S` is greater than
`w` [5.14]: but less. The other half is the first half with the circles exchanged, as in
Euclid.

Each proposition keeps its contriving of `S` and its first half (`proposition_N_less`),
with the citations of 12.1 (12.6, 12.8), 5.11, 5.14, 5.16; the double reductio, the same
in 12.2, 12.5, 12.11, 12.12, 12.18, is `reductio` (`Lemmas.lean`), and "doing this
continually" is in the lemmas.
12.5 exhausts with 12.3's prisms (`prismsIn`), 12.10–12.12 with the prisms and pyramids
on `Gon`s (`exhaust_cylinder`, `exhaust_cone`). These are not proved again: the lemmas of
the circle are stated of any `ar : Set Point → ℝ` with the three properties of the axioms
(`AreaLike ar`), and the cones on the figures of a plane, and the upright solids of one
height, have them (`areaLike_cone`, `areaLike_column`: `coneOver_cut`, `columnOver_cut`,
`volume_pyramid`, `Upright.volume`), measured by the ratio of a pyramid to its base
[12.5], as a number (`pyramid_kappa`, a fact of the model). The polygons are one sequence
for every such measure (`stages`), so the cylinder and the cone of 12.10 are compared on
the same polygon. A bounded figure is in a circle about a centre (`Bounded`), so that the
solids on it are bounded.

## Circumferences

12.16 halves a circumference continually. Book 6 already has circumferences as
magnitudes (`ArcSize`, `⌒α:b:c:s`, over Book 3's `α.arc` and its axioms), and 3.30 halves
one; so 12.16 cites 10.1 over `ArcSize`, as Euclid does, and 3.29 for the equal chords.
No new axiom, and no reals beyond those of 6.33.

## Statements

Tried in scratch with these definitions (12.1, 12.2 and its lemma, 12.3, 12.5–12.8,
12.10, 12.12, 12.13, 12.16–12.18): all are well-typed. Three of them:

theorem proposition_2 : ∀ (α β : Circle)
    (o b d x y p f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    o.isCentre α ∧ b.onCircle α ∧ d.onCircle α ∧ between b o d ∧
    p.isCentre β ∧ f.onCircle β ∧ h.onCircle β ∧ between f p h ∧
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF →
    disc α ∶ disc β ∷ □b:d:x:y ∶ □f:h:z:u

theorem proposition_10 : ∀ (t o : Space.Point) (π : Space.Plane) (o' : Point)
    (α : Circle), Cone t o π o' α →
    size (cylinder t o π α) = 3 * size (cone t π α)

theorem proposition_17 : ∀ (o : Space.Point) (r s : ℝ), 0 < s ∧ s < r →
    ∃ P : Polyhedron, P.o = o ∧ P.InscribedIn r ∧ P.Clear s ∧
      size (sphere o s) < size P ∧ size P < size (sphere o r)

12.13's parts are the cylinder cut by the plane, `cylinder t o π α ∩ halfSpace κ o` and
`… ∩ halfSpace κ t`, so their sum is `volume_cut` and no new axiom.

-/
