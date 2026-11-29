# Milestone 12 — Book 12: tasks

Book 12 is proportional stereometry by the method of exhaustion: 18 propositions, no definitions of its own, two lemmas (12.2, 12.4) and three corollaries (12.7, 12.8, 12.17).
- 12.1, 12.2: similar polygons in circles, and circles, are as the squares on the diameters.
- 12.3–12.9: pyramids: cut into two pyramids and two prisms, as their bases, a prism three pyramids, similar pyramids in the cubed ratio, reciprocal.
- 12.10–12.15: cones and cylinders: a cone the third of its cylinder, as their bases, the cubed ratio, cut by a plane, as their heights, reciprocal.
- 12.16–12.18: a polygon between two circles, a polyhedron between two spheres, spheres in the cubed ratio of their diameters.

Exhaustion (10.1) is cited by 12.2, 12.5, 12.10–12.12 and 12.16; the double reductio (neither less nor greater) is in 12.2, 12.5, 12.10–12.12 and 12.18.

The tasks run in order. The common rules in [Roadmap.md](Roadmap.md) apply throughout, and so does Milestone 12 there.

T1 ends with a design note for the user to review. Stop there: no proofs until the user has approved it.

## Routine for every task

- Each task ends with these steps:
  - `make check BOOK=12` and `make` pass;
  - `grep -r sorry lean/Elements/Book12` finds nothing;
  - `tools/gaps.sh 12` finds no failing steps, and `tools/SmtFree.lean` lists no Book 12 theorem with SMT;
  - commit, and remove the task from this file.
- The files are `lean/Elements/Book12/PropNN.lean`, two digits. The theorems are `proposition_1`, …, `proposition_18`, with `proposition_2_lemma`, `proposition_4_lemma`, `proposition_7_corollary`, `proposition_8_corollary`, `proposition_17_corollary`.
- A proposition's Lean file and its `#lean-proof(...)` line in `Book12/PropNN.typ` go in together.
- Inside `namespace Elements.Book12`, write `Elements.BookN.proposition_M` in full for other books' propositions.
- Keep Lean lines to 90 characters, so that they don't wrap in the PDF.
- Run every check under `systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0`. Never use `maxHeartbeats 0`; a finite limit is fine.
- Book 12 files set `systemE.smt false`, as Book 11's do.
- Large figures (12.3, 12.4, 12.8, 12.17): build the figure in a lemma, and argue in lemmas that take only the facts they need, as Books 4 and 11 do.

How Book 12 differs from the books before it:
- **Curved figures as magnitudes.** Circles, segments of circles, cylinders, cones and spheres have areas and volumes, compared and in ratio. Book 11 has volumes only for sums of tetrahedra, and System E areas only for sums of triangles. Book 12 needs magnitudes for curved figures, with the facts Euclid uses about them: a figure inside another is less, and a figure cut into parts is the parts together.
- **Exhaustion.** "Doing this continually" is 10.1 on a sequence of remainders (`Elements.Book10.proposition_1`, `proposition_1'` for halves), and the polygons and polyhedra it produces have 4·2ⁿ sides. They are indexed, not drawn one at a time, as Book 8's sequences are.
- **Fourth proportionals.** Euclid's "let it be contrived that as S is to circle ABCD, so circle EFGH is to area T" (12.2's lemma, and the same step in 12.5, 12.10–12.12, 12.18) assumes a fourth proportional to curved magnitudes. Like 6.31's area fourth proportional (`Positive.fourth`), it is a fact of the model, with a comment.

## T1. Design note (stop for review)

Write the design note as the header comment of `lean/Elements/Book12.lean` (not yet imported anywhere), commit it, and give the user a summary. Settle these choices, with the reasons:
- **Area and volume of curved figures.** Choose between:
  - regions: a figure is a set of points (of System E's plane, or of space), with an area (a volume) on regions, additive on regions that meet only at their boundary, monotone under inclusion, and equal to System E's area on a triangle (to `Space.volume` on a tetrahedron). Circles, segments, cylinders, cones and spheres are then sets, and "inside" is inclusion;
  - primitives: `circleArea α`, `segmentArea`, `cylinderVolume`, … as opaque magnitudes, with axioms for each comparison and cut Euclid makes (the inscribed square less than the circle, the circle less than the circumscribed square, a circle the inscribed polygon and the segments together, a segment the triangle and two segments, and the same for cylinders, cones and spheres).

  Recommended: the first. One set of axioms serves the plane and space, the containments are proved rather than assumed, and it is what the Roadmap asks: area and volume additive and monotone, in the spirit of Book 5, not Mathlib's measure theory. Say how a region's area becomes a Book 5 magnitude (`Area`, `Volume` in `Elements/Book5/Plane.lean`), and how it connects to Book 6's figures (`Figure`, `size`) so that ratios are `p ∶ q ∷ r ∶ s`.
- **Definitions.** Def. 11.14 (sphere), 11.17 (its diameter), 11.18–11.20 (cone, its axis and base), 11.21–11.23 (cylinder, its axis and bases), 11.24 (similar cones and cylinders), left by Book 11. Euclid's definitions are by revolution (a semicircle, a right triangle, a rectangle carried round); state them by their points (a sphere: the points at the radius from the centre; a cone: the segments from the apex to the base circle, in a plane at right angles to the axis), and say so in the doc comments. Pyramids: a triangular pyramid is a tetrahedron (Book 11's `Space.volume`); a pyramid on a polygonal base is the fan of tetrahedra from one vertex of the base. Prisms are Book 11's `prism`. "Of the same height": the apexes at equal distance from the planes of the bases (`Height σ π t`). Similar pyramids: Def. 11.9 (faces similar, as `SimilarSolids` for parallelepipeds).
- **Polygons and polyhedra of any number of sides.** 12.2, 12.10–12.12, 12.16 inscribe polygons of 4·2ⁿ sides, and 12.6 has a polygon base of any number; 12.17 a polyhedron of many faces. Book 4 writes figures out per number of sides; here they are `Fin n → Point`, with Euclid's "similarly" by induction as in Book 8. Decide how a polygon is inscribed in a circle (vertices on it, in order around it) and how its area is the sum of a fan of triangles. 12.17's polyhedron: decide whether it is a family of pyramids with apex at the centre, which is all that 12.18 and the corollary use.
- **Exhaustion.** Show how one of 12.2's halves goes: from 10.1 a polygon whose excess segments are less than the excess of the circle over `S`, then 12.1 and Book 5 for the contradiction. Decide what goes in `Lemmas.lean` (the bisection of the segments, the triangle on a segment more than half of it, the polygon of 4·2ⁿ sides) and what each proposition repeats, so that each still follows Euclid's double reductio.
- **Circumferences as magnitudes.** 12.16 halves a circumference "continually" and cites 10.1 for it. Book 3's circumferences are opaque (`α.arc b c s`), and 6.33 compares them as reals (`⌒α:b:c:s`, `Wound`); decide whether 12.16 uses that, or halves the chords and angles instead with a comment.
- **New axioms.** Only for what Euclid assumes: the curved magnitudes, and the fourth proportional of curved figures if it is not a fact of the model. Each true in ℝ² or ℝ³, one line each in the note, in `lean/Elements/Book12/Axioms.lean`.
- **Statements to try.** Before writing the note, write in scratch (`tmp/`, with `sorry`, not committed) the statements of 12.1, 12.2 and its lemma, 12.3, 12.5, 12.6, 12.7 and its corollary, 12.8, 12.10, 12.12, 12.13, 12.16, 12.17 and 12.18, and check that the definitions carry them. Put three of them in the note as examples.

Stop after the note. The user reviews it, and T2 starts only after that.

Risk: high. Every later task depends on these choices, and a wrong axiom is not caught by the kernel.

## T2. Axioms, definitions and scaffolding

- `lean/Elements/Book12/Axioms.lean`: the axioms approved in T1, each with a doc comment naming what Euclid assumes.
- `lean/Elements/Book12/Definitions.lean`: the definitions of T1 (Defs. 11.14, 11.17–11.24 and Def. 11.9 for pyramids, pyramids, inscribed polygons and polyhedra), each with its number. Put `@[simp] abbrev`s where saturation should see through them, as in Books 3, 4, 6 and 11.
- `lean/Elements/Book12/Lemmas.lean`: the containments (an inscribed polygon in its circle, a triangle in its segment, a prism in its cylinder, a pyramid in its cone), the fan area of a polygon, and the fourth proportional if it is a fact of the model.
- Typeset `Axioms.lean` and `Definitions.lean` at the start of `Book12/Book12.typ`, after the title, with `#lean-proof(..., title: [...])`. Any page break goes in the Lean edition only.
- `lean/Elements/Book12.lean` with the header comment of T1, imported in `lean/Elements.lean`. Add `12` to `lean-books` in `functions.typ`; the subtitle becomes "Books 1–12". Check that `ElementsEnglish.pdf` and `ElementsGreekEnglish.pdf` don't change (compare their `pdftotext` output). Add the Book 12 names to `lean/lean4.sublime-syntax`.
- Prove the first half of 12.2's argument end to end (the inscribed square more than half the circle, the triangle more than half its segment) as a test, before going on.

Risk: high.

## T3. Props. 12.1, 12.2: circles

- **12.1:** similar polygons in circles are as the squares on the diameters (3.27, 3.31, 1.32, 6.4, 6.6, 6.20, Def. 6.1). Planar, System E with Book 6's ratios. For polygons of any number of sides, as T1 decides; 6.20 for any number is needed, and is proved here if Book 6 has it only for a fixed number.
- **12.2:** circles are as the squares on their diameters (4.6, 1.47, 10.1, 12.1, 5.11, 5.14, 5.16), with the lemma (`S` greater than the circle `EFGH` gives a fourth proportional less than the circle `ABCD`). The first full double reductio: it is the template for 12.5, 12.10–12.12 and 12.18.

Risk: high for 12.2.

## T4. Props. 12.3–12.5: pyramids on triangular bases

- **12.3:** a pyramid is cut into two equal pyramids similar to the whole and two equal prisms, the prisms more than half the pyramid (1.4, 1.29, 1.34, 1.41, 6.2, 6.6, 11.10, 11.39, Defs. 6.1, 11.9, 11.10). Midpoints of the six edges; build the figure in a lemma.
- **12.4:** for two pyramids of the same height cut as in 12.3, as base to base so all the prisms to all the prisms (11.17, 11.28, 11.32, 5.12, 5.16, 6.22), with the lemma (the prisms of the first cut as their bases). "Cut again in the same way" is induction: state it for the pyramids cut `n` times.
- **12.5:** pyramids of the same height on triangular bases are as their bases (10.1, 12.3, 12.4, 5.11, 5.14, 5.16): the double reductio of 12.2 in space.

Risk: high for 12.4 and 12.5.

## T5. Props. 12.6–12.9: pyramids on polygons, prisms, similar pyramids

- **12.6:** pyramids of the same height on polygonal bases are as their bases (12.5, 5.18, 5.22). Euclid's bases are pentagons; state it for any number of sides, by the fan of 12.5's pyramids and induction.
- **12.7:** a prism on a triangle is three equal pyramids (1.34, 12.5), with the corollary (a pyramid is the third of the prism on its base with the same height). Book 11's `prism` is three tetrahedra; check that they are Euclid's three.
- **12.8:** similar pyramids are in the cubed ratio of corresponding sides (11.24, 11.28, 11.33, 5.12, Def. 11.9), by completing the parallelepipeds (`complete_solid`, `CubedRatio'`), with the corollary (for polygonal bases, through 6.20 and 12.6's fan).
- **12.9:** equal pyramids have bases reciprocally proportional to heights, and conversely (11.34, 1.34, 5.11; the solid six times the pyramid from 12.7's corollary and 11.28).

Risk: medium; high for 12.8's corollary.

## T6. Props. 12.10–12.12: cones and cylinders by exhaustion

- **12.10:** a cone is the third of the cylinder on its base with the same height (4.6, 4.7, 10.1, 11.32, 12.2, 12.7's corollary). Prisms and pyramids on the inscribed polygons, more than half of the cylinder and the cone, and each step of 4·2ⁿ sides.
- **12.11:** cones and cylinders of the same height are as their bases (10.1, 12.1, 12.2, 12.6, 12.10, 4.6, 4.7, 5.11, 5.14, 5.16, 6.18).
- **12.12:** similar cones and cylinders are in the cubed ratio of the diameters of their bases (10.1, 12.2, 12.8 and its corollary, 12.10, 4.6, 5.12, 5.16, 5.22, 6.5, 6.6, 6.18, Defs. 6.1, 11.9, 11.24).

Risk: high. Three double reductios over curved solids, with the figure of T3 lifted into space.

## T7. Props. 12.13–12.15: cylinders cut, heights, reciprocal

- **12.13:** a cylinder cut by a plane parallel to its bases is to the parts as axis to axis (12.11, Def. 5.5): equal cylinders laid along the axis, equimultiples compared, as 11.25 and 6.1 do. The additivity of a cylinder cut by a parallel plane must come from T1's axioms, not a new one.
- **12.14:** cones and cylinders on equal bases are as their heights (12.10, 12.11, 12.13).
- **12.15:** equal cones and cylinders have bases reciprocally proportional to heights, and conversely (12.11, 12.13, 5.7, 5.9, 5.11).

Risk: medium.

## T8. Props. 12.16–12.18: spheres

- **12.16:** between two circles about the same centre, an equilateral polygon of an even number of sides in the greater, not touching the lesser (3.16's corollary, 10.1, 1.28, 4.1). Planar, System E; circumferences as T1 decides.
- **12.17:** between two spheres about the same centre, a polyhedron in the greater not touching the lesser (Defs. 3.1, 11.3, 11.4, 11.14; 1.33, 1.47, 3.15, 3.28, 5.12, 6.2, 11.2, 11.6, 11.7, 11.9, 11.11, 11.18, 12.16), with the corollary (similar polyhedra in two spheres are in the cubed ratio of the diameters, through 12.8's corollary). The longest proof of the book: sections of the sphere through the centre are circles (from Def. 11.14), one face `KBPS` and its plane shown to miss the lesser sphere, and the rest "similarly". Fitzpatrick's notes on it (`KB` greater than the side of the inscribed square; `Y` and `V` are the same point) go in the doc comment. Prove the face in a lemma and apply it to every face.
- **12.18:** spheres are in the cubed ratio of their diameters (12.17 and its corollary, 5.14, 5.16): the last double reductio, with the polyhedron less than the greater sphere and greater than the lesser.

Risk: high for 12.17.

## T9. Primer and docs

- **`Book00/Lean.typ`:** a section on Book 12:
  - curved figures as magnitudes, and every axiom of `Axioms.lean`, with what Euclid assumes in its place;
  - the fourth proportional of curved figures, as a fact of the model;
  - exhaustion: 10.1, the polygons of 4·2ⁿ sides, and the double reductio, with 12.2 as the example;
  - cones, cylinders and spheres by their points instead of by revolution;
  - the steps marked missed, and what is not formalized.
- **`CLAUDE.md`:** Book 12 notes: curved magnitudes, axioms, definitions and where they are, exhaustion lemmas. Update "Books 1–11".
- **`Roadmap.md`:** delete Milestone 12, and update the table and the opening paragraph. Record in Milestone 13 what it inherits: the sphere (Def. 11.14) and its sections through the centre (12.17), inscribed polygons and polyhedra, and Def. 11.9 for pyramids.
- **README:** Books 1–12.

## T10. Final check

- `make check` from a clean build (remove `lean/.lake/build` only), all books, under the cap. Note the time.
- `tools/gaps.sh N` for N = 1–4, 6, 11 and 12: no failing steps. `tools/SmtFree.lean`: no theorem with SMT.
- `grep -r sorry lean/Elements lean/SystemE` finds nothing.
- Every axiom in `lean/Elements/Book12/Axioms.lean` is in the primer, and `#print axioms` for 12.18 shows no others besides Book 11's.
- `ElementsEnglish.pdf` and `ElementsGreekEnglish.pdf` unchanged; the Lean PDF's subtitle reads "Books 1–12"; inspect its Book 12 pages.
- Commit, and delete this file.
