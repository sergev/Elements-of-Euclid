#import "../functions.typ": parallel, no-footer, chapter, content-box, content-box-note, running-header, lean-proof, with-lean

#chapter([Book 12], [ELEMENTS BOOK 12])

== _Proportional Stereometry#footnote[The novel feature of this book is the use of the so-called #text(style: "normal")[method of exhaustion] (see Prop.~10.1), a precursor to integration which is generally attributed to Eudoxus of Cnidus.]_

#v(2cm)
#align(center, image("front.svg", height: 4.5in))

#no-footer()

#pagebreak()

#set page(header: running-header([ΣΤΟΙΧΕΙΩΝ ιβʹ.], [ELEMENTS BOOK 12]))

#lean-proof("/lean/Elements/Book12/Definitions.lean", title: [Definitions, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Axioms.lean", title: [Axioms of area and volume])

#lean-proof("/lean/Elements/Book12/Lemmas.lean", title: [Lemmas for the Lean proofs])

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

#lean-proof("/lean/Elements/Book12/Above.lean", title: [Perpendiculars and distances, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Pyramid.lean", title: [Pyramids within their planes, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Slice.lean", title: [Parallel planes of upright solids, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Solids.lean", title: [Cones and cylinders, for the Lean proofs])

#if with-lean { pagebreak() }

#include "Prop10.typ"
#include "Prop11.typ"
#include "Prop12.typ"
#include "Prop13.typ"
#include "Prop14.typ"
#include "Prop15.typ"
#include "Prop16.typ"

#lean-proof("/lean/Elements/Book12/Section.lean", title: [Plane sections of a sphere, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Globe.lean", title: [The polyhedron in the sphere, for the Lean proofs])

#lean-proof("/lean/Elements/Book12/Polyhedron.lean", title: [Polyhedra built in spheres, for the Lean proofs])

#if with-lean { pagebreak() }

#include "Prop17.typ"
#include "Prop18.typ"
