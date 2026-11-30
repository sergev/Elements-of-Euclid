import Elements.Book11.Definitions
import Elements.Book11.Axioms
import Elements.Book11.Lemmas
import Elements.Book11.Prop01
import Elements.Book11.Prop02
import Elements.Book11.Prop03
import Elements.Book11.Prop04
import Elements.Book11.Prop05
import Elements.Book11.Prop06
import Elements.Book11.Prop07
import Elements.Book11.Prop08
import Elements.Book11.Prop09
import Elements.Book11.Prop10
import Elements.Book11.Prop11
import Elements.Book11.Prop12
import Elements.Book11.Prop13
import Elements.Book11.Prop14
import Elements.Book11.Prop15
import Elements.Book11.Prop16
import Elements.Book11.Solid
import Elements.Book11.Prop17
import Elements.Book11.Prop18
import Elements.Book11.Prop19
import Elements.Book11.Prop20
import Elements.Book11.Prop21
import Elements.Book11.Prop22
import Elements.Book11.Prop23
import Elements.Book11.Prop24
import Elements.Book11.Prop25
import Elements.Book11.Prop26
import Elements.Book11.Prop27
import Elements.Book11.Prop28
import Elements.Book11.Prop29
import Elements.Book11.Prop30
import Elements.Book11.Prop31
import Elements.Book11.Prop32
import Elements.Book11.Prop33
import Elements.Book11.Prop34
import Elements.Book11.Prop35
import Elements.Book11.Prop36
import Elements.Book11.Prop37
import Elements.Book11.Prop38
import Elements.Book11.Prop39

/-
Book 11: elementary stereometry.

## Space

System E is one plane, with global sorts `Point`, `Line`, `Circle`. Space has its own, in
namespace `Space` (`SystemE/Theory/Sorts/Space.lean`): `Space.Point`, `Space.Line`,
`Space.Plane`; `p.onLine L`, `p.onPlane π`, `L.inPlane π`, `Space.between`,
`p.sameSide q π` (sides of a plane); the measures `Space.dist`, `Space.angle`,
`Space.area` (a triangle) and `Space.volume` (a tetrahedron), reals as in System E, the
right angle System E's `∟`. `SystemE/Space.lean` collects them; Books 1–10 don't import
it.

## Axioms

The rules (`SystemE/Theory/Inferences/Space.lean`) are in System E's form, so that
saturation uses them, and each is true in ℝ³; the constructions are in
`SystemE/Theory/Constructions/Space.lean`:
- incidence, Hilbert I.1–I.8: two points determine a line, three points not on a line a
  plane; a line with two points on a plane is in it; two planes with a common point have
  another; there is a plane, and a point off any plane;
- separation by a plane: two sides, a segment between them crosses it, a ray from it stays
  on one side;
- every plane carries System E's plane: `π.over a' a` (`a'` of System E is the point `a`
  of `π`) and `π.overLine L' L`, one-to-one both ways and onto, preserving incidence,
  `between`, length, angle and area. ℝ³: an isometry from ℝ² onto the plane;
- volume of a tetrahedron, as System E's area of a triangle: nonnegative, symmetric, zero
  on a plane and positive off it, additive when cut through an edge and a point of the
  opposite edge, and equal for tetrahedra with equal edges (Def. 11.10, "equal and
  similar", the solid counterpart of superposition). ℝ³: |det|/6.

One axiom of solids (`Elements/Book11/Axioms.lean`), `solid_cut`: a parallelepiped cut by
a plane parallel to two opposite faces is the two parallelepipeds together (C.N. 2, which
Euclid uses in 11.25). True in ℝ³; it follows in principle from the axioms of the
tetrahedron by re-triangulating the solid, which is not done.

Fitzpatrick's note to 11.1: Euclid's proofs of 11.1–11.3 are not rigorous, and they are
properly axioms. They are proved from the incidence axioms, and their doc comments say
that Euclid's argument is not followed.

## Saturation

The engine (`SaturateCore.lean`) takes its object sorts from its configuration;
`SystemE/Space.lean` adds space's, and the space versions of the lemmas it uses for
distinct points and lines. Space's measures are metric atoms, with their symmetries.
Because transport is a relation, saturation moves facts between space and a plane: pull
the points of a figure back (`Space.pull_point`, `Space.pull_line`), apply Book 1 or Book
6 to the System E figure with `euclid_apply`, and its conclusions come back through
`over_dist`, `over_angle`. Book 11 has no SMT (`systemE.smt` is off): every step is
saturation's, or a Lean term.

## Definitions (`Definitions.lean`)

- Def. 11.3, `RightToPlane a b π`: `ab` at right angles to `π` at `b`, with every line
  joined to it in the plane: `∀ c`, used by instantiating it.
- Def. 11.4, `PlaneRightToPlane π σ`; Def. 11.8, `ParallelPlanes π σ`; parallel lines in
  space, `Parallel L M` (Fitzpatrick's note to 11.6: in one plane, not meeting).
- Def. 11.9 for parallelepipeds, `SimilarSolids`: the six faces similar in order, each by
  Def. 6.1 (`SimilarPgrams`: equal angles, the sides about them proportional).
- Def. 11.11 for three plane angles, `SolidAngle a b c d`: `ab`, `ac`, `ad` not in a
  plane.
- The solid of 11.24, `Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂`: contained by
  three pairs of parallel planes, base `abcd`, `efgh` over it; `IsPgram` for its faces.
- Figures (Book 6's `Figure`): `seg a b` (a length), `pgram a b c d` (an area, the
  triangles `abc`, `acd`), `prism a b c d e f` (a volume, three tetrahedra) and
  `solid a b c d e f g h` (the two prisms cut off by the plane through `ac`, `eg` [11.28],
  six tetrahedra about the diagonal `ag`).

## Euclid's figures

Where a proof depends on the figure, the statement says what the figure shows: in 11.10
the parallels point the same way (`a`, `d` on one side of the plane of `bc`, `ef`); in
11.17 the points of section lie between the ends. Steps marked missed: 11.4 (the line set
up is off the plane), 11.10 (`a`, `c` on one side of the plane `def`), 11.22 (the angles
`abc`, `ghk` together not less than two right angles), 11.23 (`ab` greater than `lo` when
the centre is not within the triangle `lmn`: Euclid's proof covers only that case;
`fan_lt`), 11.26 (the angle `kal` equal to `gdc`: `angle_transfer`, `copy_point`), 11.25
(a greater base on the strip, a greater solid: Fitzpatrick's note, `Slabs.compare`), 11.28
(the diagonals of opposite faces in one plane: Fitzpatrick's note, `Parallelepiped.diag`),
11.34 (equal solids on equal bases have equal heights, and on unequal bases the lesser
base the greater height: Fitzpatrick's note, `proposition_34_heights`; the proof of 11.34
here compares by ratios and does not need them), 11.37 (equal ratios have equal cubed
ratios, and a solid equal and similar to another has equal sides: Fitzpatrick's note,
`CubedRatio'.same`, `CubedRatio'.eq`), 11.38 (the diameter meets the common section: its
midpoint is on it). 11.38 holds for any parallelepiped; the cube is not needed. In 11.39
the prisms are given as the halves of the solids Euclid completes (11.28).

Def. 11.10 for parallelepipeds in general (`solid_congr`, for 11.33): equal edges and
plane angles at a corner make equal bases, and equal heights (`raised_height`, 11.35's
corollary, proved in another way): the point at the height of one solid above the copy of
its foot (`copy_point`, as in 11.26) is the other's vertex, being at the same distances
from three points of the plane (`same_point`, from 11.5). 11.35 cites it for the point
`h` Euclid lays on `ag`, and the feet of points on a ray are on a ray (`feet_on_ray`,
11.6, 11.3).

## Magnitudes

`Volume` (positive reals, `Elements/Book5/Plane.lean`) is a Book 5 magnitude, with
`Length` and `Area`; `len a b h` is the length of a straight line in space. Ratios are
Book 5's `Proportion`, and Book 6's `p ∶ q ∷ r ∶ s` of figures.

11.25 follows Euclid, and 6.1: the parallelepiped is a tube along its edge `ab`, cut by
planes parallel to `adhe` (`Tube`, `section_exists`); equal slabs laid side by side are
equal (Def. 11.10: their tetrahedra have equal edges, from strips in the faces), and
together make the whole (`solid_cut`); of bases and solids alike, equal multiples are
compared (`Slabs.proportion`, Def. 5.5).

11.29 follows Euclid too: the solids are prisms along an edge (two tetrahedra-triples
each, `prism`), and the prism cut through a lateral edge is the two prisms
(`prism_split`), a consequence of the tetrahedron's axioms: the tetrahedra cut at the edge
points [`volume_split`] and turned about the crossing of the diagonals of a face
(`flip22`). The prisms cut off at either end are equal (Def. 11.10), the rest common
(`shear`); the points where diagonals cross are found in System E (`cross_strip`,
`pgram_cross`). 11.30 is 11.29 twice, through a third solid.

11.31 follows Euclid for solids standing at right angles to their bases
(`proposition_31_right`): the copy of one solid set beside the other (Def. 11.10 for right
solids, `right_congr`, from their edges), 11.29, 1.35 in the plane of the bases, 11.25
twice, and Book 5; any solid is equal to the one at right angles on its base with the same
upper plane (`to_right`, 11.30), where Euclid drops the perpendiculars from the upper
face. 11.31 and the rest use a solid seen from any of its corners: `size_solid_turn₁`,
`size_solid_turn₂` (the order of the edges at a corner, by definition) and
`Parallelepiped.size_mirror` (the corner `b` for `a`, by the flips of 11.29).
-/
