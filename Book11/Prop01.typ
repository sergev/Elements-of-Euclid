#import "../functions.typ": *

#content-box[
  #parallel-proposition(1, note: [The proofs of the first three propositions in this book are not at all rigorous. Hence, these three propositions should properly be regarded as additional axioms.])
  #parallel(
    [Εὐθείας γραμμῆς μέρος μέν τι οὐκ ἔστιν ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, μέρος δέ τι ἐν μετεωροτέρῳ.],
    [Some part of a straight-line cannot be in a reference plane, and some part in a more elevated (plane).],
  )
  #parallel(
    [Εἰ γὰρ δυνατόν, εὐθείας γραμμῆς τῆς ΑΒΓ μέρος μέν τι τὸ ΑΒ ἔστω ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, μέρος δέ τι τὸ ΒΓ ἐν μετεωροτέρῳ.],
    [For, if possible, let some part, $A B$, of the straight-line $A B C$ be in a reference plane, and some part, $B C$, in a more elevated (plane).],
  )
  #parallel(
    [Ἔσται δή τις τῇ ΑΒ συνεχὴς εὐθεῖα ἐπ᾿ εὐθείας ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ. ἔστω ἡ ΒΔ· δύο ἄρα εὐθειῶν τῶν ΑΒΓ, ΑΒΔ κοινὸν τμῆμά ἐστιν ἡ ΑΒ· ὅπερ ἐστὶν ἀδύνατον, ἐπειδήπερ ἐὰν κέντρῳ τῷ Β καὶ διαστήματι τῷ ΑΒ κύκλον γράψωμεν, αἱ διάμετροι ἀνίσους ἀπολήψονται τοῦ κύκλου περιφερείας.],
    [In the reference plane, there will be some straight-line continuous with, and straight-on to, $A B$.#content-box-note[This assumption essentially presupposes the validity of the proposition under discussion.] Let it be $B D$. Thus, $A B$ is a common segment of the two (different) straight-lines $A B C$ and $A B D$. The very thing is impossible, inasmuch as if we draw a circle with center $B$ and radius $A B$ then the diameters ($A B D$ and $A B C$) will cut off unequal circumferences of the circle.],
  )
  #parallel-image("/Book11/fig01", 2.5in)
  #parallel(
    [Εὐθείας ἄρα γραμμῆς μέρος μέν τι οὐκ ἔστιν ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, τὸ δὲ ἐν μετεωροτέρῳ· ὅπερ ἔδει δεῖξαι.],
    [Thus, some part of a straight-line cannot be in a reference plane, and (some part) in a more elevated (plane). (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop01.lean")
