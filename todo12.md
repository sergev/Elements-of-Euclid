# Milestone 12 — Book 12: tasks

Book 12 is proportional stereometry by the method of exhaustion: 18 propositions, no definitions of its own, two lemmas (12.2, 12.4) and three corollaries (12.7, 12.8, 12.17).
- 12.1, 12.2: similar polygons in circles, and circles, are as the squares on the diameters.
- 12.3–12.9: pyramids: cut into two pyramids and two prisms, as their bases, a prism three pyramids, similar pyramids in the cubed ratio, reciprocal.
- 12.10–12.15: cones and cylinders: a cone the third of its cylinder, as their bases, the cubed ratio, cut by a plane, as their heights, reciprocal.
- 12.16–12.18: a polygon between two circles, a polyhedron between two spheres, spheres in the cubed ratio of their diameters.

Exhaustion (10.1) is cited by 12.2, 12.5, 12.10–12.12 and 12.16; the double reductio (neither less nor greater) is in 12.2, 12.5, 12.10–12.12 and 12.18.

The tasks run in order. The common rules in [Roadmap.md](Roadmap.md) apply throughout, and so does Milestone 12 there.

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

## T8. 12.17's corollary, 12.18: spheres

12.16 is done (`Prop16.lean`): `proposition_16'` gives, for each side `v i`, `v (i + 1)`, that the perpendicular from `v (i + 1)` to the radius `o (v i)` falls beyond the lesser circle, which 12.17 needs (`AY > AG`).

- **12.17's corollary:** similar polyhedra in two spheres are in the cubed ratio of the diameters (through 12.8's corollary and 5.12). 12.17 itself is done (`Prop17.lean`, `Globe.lean`): `proposition_17` gives the polyhedron `globe` (inscribed, clear of the lesser sphere, the lesser sphere not greater, the greater sphere greater). For the corollary and 12.18, the polyhedron in the other sphere must be built with the same `k` and shown similar (`SimilarPyramids` for each pair, edges in the ratio of the radii): `proposition_17` should expose its construction (the equator `IsGon` of any `k`, the turned points), so that two builds of one `k` can be compared.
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
