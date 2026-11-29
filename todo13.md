# Milestone 13 — Book 13: tasks

Book 13 constructs the five regular solids: 18 propositions, no definitions of its own (the solids are Defs. 11.25–11.28), three lemmas (13.2, 13.13, 13.18) and three corollaries (13.16, 13.17, and 13.18's closing claim).
- 13.1–13.6: a line cut in extreme and mean ratio: squares on its pieces (13.1–13.4), extending it by the greater piece (13.5), the pieces of a rational line are apotomes (13.6).
- 13.7–13.12: the pentagon: three equal angles make it equiangular (13.7), its diagonals cut one another in extreme and mean ratio (13.8), hexagon and decagon in one circle (13.9), the squares on the sides of the pentagon, hexagon and decagon (13.10), the side of the pentagon in a circle with a rational diameter is minor (13.11), the triangle in a circle (13.12).
- 13.13–13.17: the pyramid, octahedron, cube, icosahedron and dodecahedron enclosed in a given sphere, each with its side compared with the diameter.
- 13.18: the five sides set out on the diameter and compared, and no other solid contained by equal, equilateral and equiangular faces.

The tasks run in order. The common rules in [Roadmap.md](Roadmap.md) apply throughout, and so does Milestone 13 there.

T1 ends with a design note for the user to review. Stop there: no proofs until the user has approved it.

## Routine for every task

- Each task ends with these steps:
  - `make check BOOK=13` and `make` pass;
  - `grep -r sorry lean/Elements/Book13` finds nothing;
  - `tools/gaps.sh 13` finds no failing steps, and `tools/SmtFree.lean` lists no Book 13 theorem with SMT;
  - commit, and remove the task from this file.
- The files are `lean/Elements/Book13/PropNN.lean`, two digits. The theorems are `proposition_1`, …, `proposition_18`, with `proposition_2_lemma`, `proposition_13_lemma`, `proposition_18_lemma`, `proposition_16_corollary`, `proposition_17_corollary`.
- A proposition's Lean file and its `#lean-proof(...)` line in `Book13/PropNN.typ` go in together.
- Inside `namespace Elements.Book13`, write `Elements.BookN.proposition_M` in full for other books' propositions.
- Keep Lean lines to 90 characters, so that they don't wrap in the PDF.
- Run every check under `systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0`. Never use `maxHeartbeats 0`; a finite limit is fine.
- Book 13 files set `systemE.smt false`, as Books 11 and 12 do. Book 13 stays SMT-free.
- Large figures (13.8, 13.10, 13.16, 13.17): build the figure in a lemma, and argue in lemmas that take only the facts they need, applied once per vertex or face with the labels rotated, as Books 4, 11 and 12 do.

How Book 13 differs from the books before it:
- **Three worlds meet.** The golden section and the pentagon are planar System E (Books 1–6). The kinds of irrational lines are Book 10's, over `Length` and `Area`. The solids are Book 11's space. Each proposition picks the world Euclid argues in, and the lines pass between them by `Length.of` and `over_dist`, as Books 6 and 12 do.
- **Named solids.** Books 11 and 12 have the parallelepiped, the prism, pyramids, and 12.17's polyhedron about a centre, but not the cube, octahedron, icosahedron and dodecahedron of Defs. 11.25–11.28. Book 13 constructs them and needs them stated.
- **The closing claim.** "No other figure besides the five" is an argument about the angles at a solid angle (11.21), not a construction.

## T1. Design note (stop for review)

Write the design note as the header comment of `lean/Elements/Book13.lean` (not yet imported anywhere), commit it, and give the user a summary. Settle these choices, with the reasons:
- **Extreme and mean ratio.** Book 6 has Def. 6.3 as `extremeMeanRatio a b c` on System E points (`Elements/Book6/Definitions.lean`; its doc comment says Def. 6.2, but Fitzpatrick's citations in Book 13 say 6.3, so fix the comment), and 6.30 cuts a line so. 13.1–13.5 argue as Book 2 does, with squares and rectangles in the figure and the gnomon (1.43, 2.4, 6.1, 6.17). Choose between:
  - System E points, with the squares as areas of Euclid's figure, as Book 2 does (CLAUDE.md: products of lengths, but proofs build the figure and argue with areas);
  - Book 10's `Length` with `sq`, `rect`, a cut as `x + y = l` with `rect l y = sq x`.

  Recommended: System E for the statements and proofs, as Book 2, with a bridge lemma to `Length` for 13.6, 13.11, 13.16, 13.17 and 13.18. Say where the bridge lives and how "five times the square", "three times", "one and a half times" are written (sums of squares, `n • ·`, or reals).
- **Regular polygons.** Book 4 has the pentagon, the hexagon (4.15 and its corollary as `proposition_15'`) and the fifteen-gon, written out per number of sides (`SystemE/Book4.lean`). 13.9 and 13.10 need the decagon inscribed in a circle, which Book 4 doesn't construct. Decide whether the decagon is a Book 4 style abbrev in `SystemE/Book13.lean`, or Book 12's `v : ℕ → Point` polygon (`ConvexPolygon`, `Inscribed`), or just its side (a chord subtending a tenth of the circle, as Euclid uses it). Recommended: the side only, as the chord bisecting the pentagon's arc, since that is all 13.9–13.11 use.
- **Circumferences.** 13.9 and 13.10 compare circumferences and the angles on them (6.33, 3.26: "the circumference `BE` is four times `BF`"). Book 6's 6.33 has angles `∡a:b:c` and circumferences `⌒α:b:c:s`, with `Wound`; decide whether these proofs cite it, or argue with equal chords and equal angles at the centre (3.26–3.29) instead, with a comment.
- **The regular solids.** Defs. 11.25–11.28 (cube, octahedron, icosahedron, dodecahedron) and the regular pyramid. Decide how a solid is stated:
  - as its vertices (4, 6, 8, 12, 20 `Space.Point`s), its faces (which vertices bound each face), and the conditions: faces equilateral (and the dodecahedron's equiangular) and coplanar, the vertices on the sphere (`Space.dist o v = r`);
  - or as Book 12's `Polyhedron` (a centre and triangular faces), which suits the pyramid, octahedron and icosahedron but not the cube's and dodecahedron's faces.

  Recommended: the first, a structure per solid in `lean/Elements/Book13/Definitions.lean`, with the faces listed once and indexed (`Fin 20 → Fin 3 → Fin 12` for the icosahedron), so "similarly for the other faces" is a lemma applied per face. Say what "enclosed in the sphere" means (all vertices on its surface, for `sphere o r`: at distance `r`) and whether the statements also assert that the solid is enclosed by its faces (convexity, as 12.17's `Clear`), or only the vertices and the face conditions as Euclid shows them.
- **Statements of 13.13–13.17.** "To construct …, enclose it in a given sphere, and show that the square on the diameter is one and a half times the square on the side" is an existence statement: given the sphere (centre and a diameter), there are vertices forming the solid, on the sphere, with the side in the stated relation to the diameter. For 13.16 and 13.17 the relation is "minor" and "apotome" relative to a rational diameter (Book 10's `Minor ρ l`, `Apotome ρ l`), which needs the bridge from T1's first point.
- **Statement of 13.18.** Euclid sets the five sides out on one diameter and compares them: decide whether the Lean statement is the chain of inequalities, the ratios that are rational (13.13–13.15's squares), and the kinds (minor, apotome), or a few theorems. The lemma (the angle of the pentagon is one and a fifth of a right angle) is planar.
- **The closing claim.** "No other figure besides the five": a solid angle is contained by at least three plane angles, together less than four right angles (11.21), and the angles of the triangle, square and pentagon (two thirds, one, six fifths of a right angle) allow only 3, 4, 5 triangles, 3 squares, 3 pentagons; the hexagon and more allow none. Decide how to state it: as a theorem about the number of faces at a solid angle and the angle of a regular polygon (as Euclid argues it), not as a classification of polyhedra, and say so in the doc comment.
- **New axioms.** None expected: Book 13 should need only System E, Book 11's `solid_cut` if anything, and the model facts already in Books 6, 10 and 12. If one is needed, it is for what Euclid assumes, in `lean/Elements/Book13/Axioms.lean`, and the note says why.
- **Statements to try.** Before writing the note, write in scratch (`tmp/`, with `sorry`, not committed) the statements of 13.1, 13.6, 13.8, 13.9, 13.10, 13.11, 13.13, 13.15, 13.16 and its corollary, 13.17 and its corollary, 13.18 and its closing claim, and check that the definitions carry them. Put three of them in the note as examples.

Stop after the note. The user reviews it, and T2 starts only after that.

Risk: high. Every later task depends on these choices.

## T2. Definitions and scaffolding

- `lean/Elements/Book13/Definitions.lean`: the definitions of T1 (the regular solids of Defs. 11.25–11.28 and the regular pyramid, the decagon or its side, what "enclosed in a sphere" means), each with its number. Put `@[simp] abbrev`s in `SystemE/Book13.lean` where saturation should see through them, as in Books 3, 4, 6 and 11.
- `lean/Elements/Book13/Lemmas.lean`: the bridge between System E's extreme and mean ratio and `Length`, and lemmas shared across the book.
- Typeset `Definitions.lean` at the start of `Book13/Book13.typ`, after the title, with `#lean-proof(..., title: [...])`. Any page break goes in the Lean edition only.
- `lean/Elements/Book13.lean` with the header comment of T1, imported in `lean/Elements.lean`. Add `13` to `lean-books` in `functions.typ`; the subtitle becomes "Books 1–13". Check that `ElementsEnglish.pdf` and `ElementsGreekEnglish.pdf` don't change (compare their `pdftotext` output). Add the Book 13 names to `lean/lean4.sublime-syntax`.
- As a test, state one solid (the cube) and show that its definition is satisfied by eight points built from 11.12 and 11.6, before going on.

Risk: medium.

## T3. Props. 13.1–13.5: the line in extreme and mean ratio

- **13.1:** the square on the greater piece with half the whole is five times the square on the half (Def. 6.3, 6.17, 1.43, 6.1): the gnomon figure, as Book 2.
- **13.2:** the converse (1.43, 2.4, 5.14, 6.1, 6.17), with the lemma (double the lesser piece `AC` is greater than `BC`).
- **13.3:** the lesser piece with half the greater, five times the square on the half (Def. 6.3, 6.17).
- **13.4:** the squares on the whole and the lesser piece are three times the square on the greater (Def. 6.3, 6.17, 1.43).
- **13.5:** the line with the greater piece added is cut in extreme and mean ratio, the original the greater piece (Def. 6.3, 6.17, 1.43, 5.14).

Risk: medium. Euclid's figures are squares and rectangles on the line; Book 2's lemmas (`Elements/Book2/Lemmas.lean`) and its gnomons are the model.

## T4. Prop. 13.6: the pieces of a rational line are apotomes

- **13.6** (Def. 6.3, 6.17, Def. 10.4, 10.6, 10.9, 10.73, 10.97, 13.1): through the bridge of T2 into Book 10's `Length`. Euclid shows each piece is a first apotome; state `Apotome ρ l` for the greater piece and `FirstApotome ρ r l` as he finds it, and the lesser piece as 10.97 gives.

Risk: medium. The first proposition that crosses from the figure to Book 10.

## T5. Props. 13.7–13.10: the pentagon, hexagon and decagon

- **13.7:** an equilateral pentagon with three equal angles, consecutive or not, is equiangular (1.4, 1.5, 1.6, 1.8). Two cases, as Euclid has them.
- **13.8:** the lines subtending two consecutive angles of a regular pentagon cut one another in extreme and mean ratio, their greater pieces equal to the side (1.4, 1.5, 1.6, 1.32, 4.14, 5.14, 6.4). Build the pentagon and its circle (4.14) in a lemma.
- **13.9:** the sides of the hexagon and decagon in one circle, added together, are cut in extreme and mean ratio, the greater piece the hexagon's side (1.5, 1.32, 3.1, 4.15's corollary, 5.14, 6.4, 6.33).
- **13.10:** the square on the side of the pentagon is the squares on the sides of the hexagon and decagon in the same circle (1.4, 1.32, 2.2, 3.1, 3.26, 4.15's corollary, 6.4, 6.17, 6.33).

Risk: high for 13.9 and 13.10 (circumferences as T1 decides, and the decagon).

## T6. Props. 13.11, 13.12: the minor side, the triangle

- **13.11:** in a circle with a rational diameter, the side of the pentagon is minor (Def. 10.14, 1.4, 1.32, 3.1, 5.18, 5.19's corollary, 6.4, 6.8, 10.9, 10.12, 10.15, 10.73, 10.94, 13.1, 13.8). The longest of the planar proofs: the figure in System E, then the lengths into Book 10 (`Minor ρ l`, through 10.94).
- **13.12:** the square on the side of the equilateral triangle in a circle is three times the square on the radius (3.1, 4.2, 4.15's corollary).

Risk: high for 13.11.

## T7. Props. 13.13–13.15: pyramid, octahedron, cube

- **13.13:** the pyramid in a given sphere, the square on the diameter one and a half times the square on the side (Def. 11.3, 1.4, 3.1, 4.2, 6.1, 6.8's corollary, 6.10, 6.17, 11.12, 13.12), with the lemma (as `AB` to `BC`, so the square on `AD` to that on `DC`). The sphere is the semicircle on the diameter carried round; state that the vertices are at the radius from the centre.
- **13.14:** the octahedron, the square on the diameter double the square on the side (1.4, 1.47, 3.31, 6.8, Def. 5.9, 11.12).
- **13.15:** the cube, the square on the diameter three times the square on the side (Def. 11.3, 1.47, 6.8, Def. 5.9, 11.4).

Risk: medium. The first solids; the routine of T2's cube for the faces.

## T8. Prop. 13.16: the icosahedron

- **13.16:** the icosahedron in a given sphere, its side minor (Defs. 11.3, 1.29, 1.33, 3.1, 3.31, 4.11, 4.15's corollary, 6.8, 6.10, Def. 5.9, 11.6, 13.3, 13.9, 13.10, 13.11), with the corollary (the square on the diameter is five times the square on the radius of the circle the icosahedron is drawn from, and the diameter is the hexagon's side and two decagon's sides). Twelve vertices: two pentagons in parallel circles, rotated by a tenth, and the two poles on the axis. Build the figure in a lemma; argue each kind of face (the ten about the middle, the five at each pole) in a lemma applied per face; show that `Z` is the centre and every vertex on the sphere.

Risk: high. Twelve points, twenty faces, and the crossing into Book 10.

## T9. Prop. 13.17: the dodecahedron

- **13.17:** the dodecahedron in a given sphere, its side an apotome (Def. 11.3, 1.8, 1.47, 5.14, 5.15, 6.32, 11.1, 11.6, 11.38, 13.4, 13.5, 13.6, 13.7, 13.15), with the corollary (the side of the dodecahedron is the greater piece of the cube's side cut in extreme and mean ratio). Twenty vertices: the cube of 13.15 and a ridge over each face. Euclid builds one pentagon `BWCLR`, shows it plane (`R`, `B`, `W` on one line, through 6.32), equilateral and equiangular (13.7), and its vertices on the sphere (11.38 for the centre); "similarly" for the other eleven. Prove one face in a lemma that takes the cube's face and its neighbours, and apply it per face with the cube's labels turned.

Risk: high. The largest figure of the Elements, and 11.38 from Book 11.

## T10. Prop. 13.18: the five sides compared

- **13.18:** set out the five sides on the diameter and compare them (Def. 5.9, Def. 11.11, 1.4, 1.32, 1.47, 3.1, 4.14, 4.15's corollary, 6.4, 6.8, 6.20's corollary, 11.21, 13.9, 13.13–13.17 and the corollaries of 13.16, 13.17), as T1 decides.
- The lemma: the angle of an equilateral and equiangular pentagon is one and a fifth of a right angle (4.14, 3.1, 1.32).
- The closing claim, as its own theorem: no solid besides the five is contained by equal, equilateral and equiangular figures (11.21, the angles of the triangle, square, pentagon and hexagon).

Risk: medium.

## T11. Primer and docs

- **`Book00/Lean.typ`:** a section on Book 13:
  - the regular solids by their vertices and faces, and what "enclosed in a sphere" is;
  - the bridge from System E's figures to Book 10's lines, with 13.6 or 13.11 as the example;
  - "similarly for the other faces" as one lemma applied per face;
  - the closing claim and how it is stated;
  - any axiom or fact of the model, the steps marked missed, and what is not formalized.
- **`CLAUDE.md`:** a Book 13 note: definitions and where they are, the bridge, the face lemmas. Update "Books 1–12" to "Books 1–13".
- **`Roadmap.md`:** with Milestone 13 done, all thirteen books are; replace the plan with a short record of what was done, or delete the file, as the user prefers (ask).
- **README:** Books 1–13.

## T12. Final check

- `make check` from a clean build (remove `lean/.lake/build` only), all books, under the cap. Note the time.
- `tools/gaps.sh N` for N = 1–4, 6, 11, 12 and 13: no failing steps. `tools/SmtFree.lean`: no theorem with SMT.
- `grep -r sorry lean/Elements lean/SystemE` finds nothing.
- `#print axioms` for 13.17 and 13.18 shows only System E's, Book 11's, and any of T1's, all in the primer.
- `ElementsEnglish.pdf` and `ElementsGreekEnglish.pdf` unchanged; the Lean PDF's subtitle reads "Books 1–13"; inspect its Book 13 pages.
- Commit, and delete this file.
