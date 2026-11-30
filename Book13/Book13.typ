#import "../functions.typ": parallel, no-footer, chapter, content-box, content-box-note, running-header, lean-proof, with-lean

#chapter([Book 13], [ELEMENTS BOOK 13])

== _The Platonic Solids#footnote[The five regular solids---the cube, tetrahedron (i.e., pyramid), octahedron, icosahedron, and dodecahedron---were probably discovered by the school of Pythagoras. They are generally termed "Platonic" solids because they feature prominently in Plato's famous dialogue #emph[Timaeus]. Many of the theorems contained in this book---particularly those which pertain to the last two solids---are ascribed to Theaetetus of Athens.]_

#v(2cm)
#align(center, image("front.svg", height: 4.5in))

#no-footer()

#pagebreak()

#set page(header: running-header([ΣΤΟΙΧΕΙΩΝ ιγʹ.], [ELEMENTS BOOK 13]))

#lean-proof("/lean/Elements/Book13/Definitions.lean", title: [Definitions, for the Lean proofs])

#lean-proof("/lean/Elements/Book13/Lemmas.lean", title: [Lemmas for the Lean proofs])

#if with-lean { pagebreak() }

#include "Prop01.typ"
#include "Prop02.typ"
#include "Prop03.typ"
#include "Prop04.typ"
#include "Prop05.typ"
#include "Prop06.typ"
#include "Prop07.typ"
#include "Prop08.typ"
#include "Prop09.typ"
#include "Prop10.typ"
#include "Prop11.typ"
#include "Prop12.typ"

#lean-proof("/lean/Elements/Book13/Space.lean", title: [Lemmas of space, for the Lean proofs])

#if with-lean { pagebreak() }

#include "Prop13.typ"
#include "Prop14.typ"
#include "Prop15.typ"
#include "Prop16.typ"

#lean-proof("/lean/Elements/Book13/Dodecahedron.lean", title: [The figure of the dodecahedron, for the Lean proofs])

#if with-lean { pagebreak() }

#include "Prop17.typ"
#include "Prop18.typ"
