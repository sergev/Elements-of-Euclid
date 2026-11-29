import Elements.Book13.Definitions
import Elements.Book13.Lemmas
import Elements.Book13.Prop01
import Elements.Book13.Prop02
import Elements.Book13.Prop03
import Elements.Book13.Prop04
import Elements.Book13.Prop05
import Elements.Book13.Prop06
import Elements.Book13.Prop07
import Elements.Book13.Prop08
import Elements.Book13.Prop09
import Elements.Book13.Prop10
import Elements.Book13.Prop11
import Elements.Book13.Prop12
import Elements.Book13.Prop13
import Elements.Book13.Prop14
import Elements.Book13.Prop15
import Elements.Book13.Prop16
import Elements.Book13.Dodecahedron
import Elements.Book13.Prop17
import Elements.Book13.Prop18

/-
Book 13: the regular solids. Design note; the propositions are imported above as they
are written.

Three worlds meet. The golden section and the pentagon (13.1–13.5, 13.7–13.10, 13.12)
are planar System E, as Books 1–6. The kinds of irrational lines (13.6, 13.11, 13.16,
13.17) are Book 10's, over `Length` and `Area`. The solids (13.13–13.18) are Book 11's
space. Each proposition argues in the world Euclid argues in, and lines pass between them
by `Length.of a b h` (plane) and `⟨Space.dist a b, h⟩` (space): a `Length` is a positive
real, so both are the same number. Files set `systemE.smt false`.

## Extreme and mean ratio

Def. 6.3 (Fitzpatrick's Book 6 numbers it 6.2) is Book 6's `extremeMeanRatio a b c` on
System E points: `ab` cut at `c`, `ac` the greater piece. 13.1–13.5, 13.8 and 13.9 are
stated with it, and 13.1–13.5 are proved as Book 2 is: the squares and rectangles of
Euclid's figure (1.46, 1.43, 6.1, the gnomon), their areas `▱ …`, and the statement in
products of lengths. 6.17 turns the proportion into `|(a─b)| * |(c─b)| = |(a─c)| *
|(a─c)|`. The other choice, Book 10's `Length` with `x + y = l` and `rect l y = sq x`,
would state 13.1–13.5 as algebra, which Euclid doesn't do.

Multiples of squares are real coefficients, as Book 2's `2 * (…)`: "five times" is
`5 * (…)`, "three times" `3 * (…)`, "one and a half times" `3 / 2 * (…)`. `n •` stays
with the magnitudes of Books 5 and 10.

The bridge to Book 10, in `Elements/Book13/Lemmas.lean`:
- `CutExtremeMean l x` (`Definitions.lean`): Def. 6.3 for lengths, `∃ y, x + y = l ∧
  rect l y = sq x`, `x` the greater piece;
- `cut_of_extremeMeanRatio`: from `extremeMeanRatio a b c` to `CutExtremeMean
  (Length.of a b _) (Length.of a c _)`, by 6.17 and `Length.of_add`;
- `sq_of`, `rect_of`: `sq`/`rect` of `Length.of` are the products of the figure (`rfl`),
  and `Area.mult_val`: a real `5 * A` is `(5 : ℕ+) • A`, so 13.1's "five times" is
  10.6's "as a number to a number".
13.6, 13.11, 13.16, 13.17 and 13.18 cross by it; 13.17's corollary states the cut of the
cube's side with `CutExtremeMean`.

## Regular polygons

The pentagon is Book 4's (`pentagon`, `inscribedPentagon`, `equilateralPentagon`,
`equiangularPentagon`); the hexagon's side is the radius (4.15's corollary,
`proposition_15_corollary`), and no hexagon is needed. Of the decagon only its side,
since that is all 13.9–13.11 and 13.16 use:

  `DecagonSide α g b c BC`: `b`, `c` on `α`, the chord on the line `BC`, not through the
  centre `g`, and the circumference `bc` away from `g` a tenth of the circle,
  `10 * α.arc b c g = α.circumference`.

Not the chord bisecting the pentagon's circumference (the task's recommendation): 13.9
starts from a decagon's side, "circumference `ACB` five times `BC`", with no pentagon.
Where Euclid bisects the pentagon's circumference and says "`AK` is the side of the
decagon" (13.10), `bisect_arc` gives the half (the perpendicular from the centre,
[Props. 1.26, 3.26]) and `pentagon_arcs` that the five circumferences make the circle.

## Circumferences

Cited as Euclid has them. Book 3's `α.arc b c s` are reals with `arc_add`, `arc_whole`
and `center_add`, so "circumference `AC` is four times `CB`" is `α.arc a c g = 4 *
α.arc c b g`, by `linarith` from the arcs that make the circle. Angles follow by 6.33
(`Elements.Book6.proposition_33`): `angle_eq_mul_of_arc` in `Lemmas.lean`, from 6.33's
proportion with a multiple on one side (Def. 5.5 with `m = 1`): circumference `n` times
gives angle at the centre `n` times. In 13.8 the circumference `EDC` double `CB` is three
equal circumferences (3.28), and the angles on them equal (3.27), 6.33 for equal parts.
The centre of a regular pentagon's circle is placed by `pentagon_circle` (4.13's centre,
within the pentagon); 13.10's pentagon is only equilateral, and `pentagon_equiangular`
(3.21, 1.26) makes it regular first, missed by Euclid.

## The regular solids

Defs. 11.12 (the pyramid of 13.13, four equilateral triangles), 11.25–11.28, in
`Elements/Book13/Definitions.lean`. A solid is its vertices, numbered, `v : ℕ →
Space.Point` (as Book 12's polygons), and its faces, listed once as tuples of vertex
numbers going round:
- `TriFace v s (a, b, c)`: in a plane, the sides `s`;
- `SquareFace v s (a, b, c, d)`: in a plane, the sides `s`, the angles right (Def. 1.22);
- `PentaFace v s θ (a, b, c, d, e)`: in a plane, the sides `s`, the angles `θ`;
- `RegularPyramid v s := 0 < s ∧ ∀ f ∈ pyramidFaces, TriFace v s f`, and `Octahedron`,
  `Cube`, `Icosahedron`, `Dodecahedron` (`∃ θ`: equiangular, Def. 11.28; that `θ` is six
  fifths of a right angle is 13.18's lemma), with `pyramidFaces`, …, `dodecaFaces`.

One side `s` for all faces makes them equal (1.8, 1.4), as "contained by equal
equilateral triangles" asks. The vertices are numbered after Euclid's letters, with the
table in the doc comment. Lists of tuples, not `Fin 20 → Fin 3 → Fin 12`: Mathlib's
`![…]` is not imported, and `simp only [icosaFaces, List.forall_mem_cons]` splits the
condition into one goal per face, each closed by the face lemma with the labels turned:
that is Euclid's "similarly for the other faces". The definitions are plain `def`s, not
`@[simp] abbrev`s in `SystemE/`: saturation never needs to see through a face, which is
unfolded once where it is built, and `DecagonSide` is about Book 3's circumferences,
which System E doesn't import.

The cube is built once, in `Lemmas.lean` (`exists_cube`, for 13.15 and 13.17): the
square on `ab` in a plane, `ae` equal to it at right angles (11.12), and Book 11's
`complete_solid` (11.27); each face is the base of the parallelepiped turned
(`Parallelepiped.turn₁`, `.turn₂`, `.flip`), a square by `Parallelepiped.square` from
two sides and the angle at a corner, and `cubeFaces` lists them in that order.

  `Enclosed n v o r := ∀ i < n, Space.dist o (v i) = r`: the vertices on the surface of
  Book 12's `sphere o r` (the points at most `r` from `o`).

Not asserted: that the faces enclose the solid (convexity, as 12.17's `Clear`), or that
vertices not joined by a side are distinct. Euclid shows neither: he shows the faces
equal, equilateral (equiangular), in planes, and the vertices on the sphere, and so do
the statements. The doc comments say so.

## Statements of 13.13–13.17

The sphere is given by its diameter `ab`. Euclid builds the solid, encloses it in a
sphere of its own, and shows that sphere's diameter equal to `ab` ("`KG` is equal to the
diameter of the given sphere"); he never places the solid at the given sphere's centre.
So the statements give a centre `o` and a radius `r` with `r + r` the diameter:

  theorem proposition_13 : ∀ (a b : Space.Point), a ≠ b →
      ∃ (v : ℕ → Space.Point) (s : ℝ) (o : Space.Point) (r : ℝ), RegularPyramid v s ∧
        Enclosed 4 v o r ∧ r + r = Space.dist a b ∧
        Space.dist a b * Space.dist a b = 3 / 2 * (s * s)

13.14 has `2 * (s * s)`, 13.15 `3 * (s * s)`. 13.16 and 13.17 take a rational diameter
and give the kind of the side through the bridge:

  theorem proposition_16 : ∀ (ρ : Length) (a b : Space.Point)
      (hab : 0 < Space.dist a b), Rational ρ ⟨_, hab⟩ →
      ∃ (v : ℕ → Space.Point) (s : ℝ) (hs : 0 < s) (o : Space.Point) (r : ℝ),
        Icosahedron v s ∧ Enclosed 12 v o r ∧ r + r = Space.dist a b ∧ Minor ρ ⟨s, hs⟩

13.17 the same with `Dodecahedron`, `Enclosed 20` and `Apotome ρ ⟨s, hs⟩`. The
corollaries are about the solid constructed: 13.16's gives, with the icosahedron, the
circle of its pentagons (radius `t`, a copy `α` in System E's plane with a decagon side
`pq`), the diameter's square five times `t`'s, and the diameter `t + |(p─q)| + |(p─q)|`;
13.17's gives the cube of 13.15 and the dodecahedron on it, with `CutExtremeMean ⟨c, _⟩
⟨s, _⟩`. Not "any cube and any dodecahedron in the sphere": that needs their uniqueness,
which Euclid doesn't show.

The figures: planar steps are System E lemmas, moved into space with Book 11's
`Space.pull_point`/`pull_line` and brought back with `over_dist`, `over_angle`; the
perpendiculars are 11.11, 11.12 (`RightToPlane`), and 13.17's centre is the cube's. Euclid's
"the semicircle on `KG` passes through `E`" is `on_sphere` (3.31's converse, by 3.31 and
1.21): a corner seeing the diameter at a right angle is on the sphere about its middle.
The right angle at a corner comes from 11.4 and two right angles of the faces
(`right_from_face`, applied once per corner in `cube_enclosed`). The recurring
semicircle of 13.13–13.16 (`ab` cut at `c`, `cd` at right angles, `bd` a mean
proportional, 6.8) is `semicircle_mean`.

13.16's figure is built in two lemmas: `icosa_base` in the plane (the pentagon of 4.11,
the middles of its circumferences, 13.9, 13.10; that the middles are a pentagon's side
apart needs `bisector_side`, missed by Euclid), and `icosa_figure` in space, each of the
thirty sides one of three kinds (`edge_level`, `edge_slant`, `edge_apex`, by Book 12's
`above_sq`, `above_dist`). Its sphere's centre is the middle of `VW`, Euclid's `a`.

13.17's figure is `Ridged v h g` (`Dodecahedron.lean`): the cube with the side `2h`, and
over each face a ridge (`RidgeOver`, its facts `RidgeFacts`), its ends raised `g` over
points `g` from the face's centre, `g` the greater piece of `h`. One face, `(0, 8, 1, 13,
12)`, Euclid's `BWCVU`, is `face0`. Plane as Euclid has it: the plane `HPX` is at right
angles to `BC` (11.4), holds `W` (11.5), `W`, `H`, `X` are on one straight line by 6.32
(`ridge_straight`), and `UV`, at right angles to that plane too, is parallel to `BC`
(11.6, 11.8). Equilateral by 1.47 (Book 12's `above_dist`, `above_equal`, and
`above_opp` for points on opposite sides of a plane). Equiangular as Euclid: the angles
at `W`, `V`, `U` equal by 1.8, the other two by 13.7, on the face pulled into System E's
plane; 13.7 needs the pentagon convex, which `pentagon_of_axis` shows from the axis
`XHW` through the middles of `UV` and `BC` (1.31, 1.34). The other eleven faces are the
first with the labels turned: `turns` lists the twelve rotations that carry the ridges to
ridges (`CubeTurn`, `RidgeTurn`, checked by `decide`), and `Ridged.turn` carries the
figure; the ridges themselves are built over the base (`exists_ridge`) and carried to the
other faces by the same turns. The centre: `sphere0` raises a point over a face's centre,
inside, to half the side; it is the middle of a diagonal of the cube (`mid_unique`), so
the cube's centre, and the ends of the ridge over that face are on the sphere about it.

## Statement of 13.18

Two theorems. `proposition_18`: for a diameter `ab`, the five solids of 13.13–13.17 in
the sphere, with sides `s₁` (pyramid) … `s₅` (dodecahedron), and `s₅ < s₄ < s₃ < s₂ <
s₁`, as Euclid concludes from the figure (the semicircle on `ab`, the sides set out by
13.13–13.17's ratios). `proposition_18'`: with a rational diameter, the three squares
`s₁²`, `s₂²`, `s₃²` commensurable with the diameter's, and `s₄` minor, `s₅` an apotome.
The lemma, `proposition_18_lemma`, is planar: in an equilateral and equiangular pentagon,
`5 * ∠ e:a:b = 6 * ∟`, as Euclid: the circle about it (4.14), the five equal angles at
the centre four right angles, the base angles of a triangle the rest (1.32). System E has
no angles past two right angles, so the four right angles are shown by laying the five
angles round the circle with 6.33's `Wound` (`five_angles`), their circumferences filling
it. The order of the sides is read from their squares, not from Euclid's figure on the
semicircle.

## The closing claim

`proposition_18_corollary`, about the angles at a solid angle and the angle of a regular
polygon, as Euclid argues, not a classification of polyhedra:

  theorem proposition_18_corollary : ∀ (n k : ℕ) (θ : ℝ), 3 ≤ n → 3 ≤ k →
      n * θ + 4 * ∟ = n * (2 * ∟) → k * θ < 4 * ∟ →
      (n = 3 ∧ (k = 3 ∨ k = 4 ∨ k = 5)) ∨ (n = 4 ∧ k = 3) ∨ (n = 5 ∧ k = 3)

`θ` is the angle of the equilateral and equiangular `n`-gon (1.32's corollary: two thirds
of a right angle for the triangle, one for the square, six fifths for the pentagon by
13.18's lemma, four thirds for the hexagon), and `k` faces meet at the solid angle, their
angles less than four right angles (11.21). Book 11 proves 11.21 for three plane angles,
as Euclid does; for more, the hypothesis is what Euclid takes from it, and the doc
comment says so.

## Axioms

None. Book 13 uses System E, Book 3's circumferences, Book 11's space and the model of
lengths of Books 6 and 10 (`proportion_iff_mul`); Book 11's `solid_cut` and Book 12's
axioms are not expected to be needed.

## Statements tried

13.1, 13.6, 13.8–13.11, 13.13, 13.15, 13.16 and its corollary, 13.17's corollary, 13.18,
its lemma and the closing claim were written with these definitions and elaborate.
-/
