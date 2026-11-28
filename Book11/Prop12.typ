#import "../functions.typ": *

#content-box[
  #parallel-proposition(12)
  #parallel(
    [Τῷ δοθέντι ἐπιπέδῳ ἀπὸ τοῦ πρὸς αὐτῷ δοθέντος σημείου πρὸς ὀρθὰς εὐθεῖαν γραμμὴν ἀναστῆσαι.],
    [To set up a straight-line at right-angles to a given plane from a given point in it.],
  )
  #parallel-image("/Book11/fig12", 2.75in)
  #parallel(
    [Ἔστω τὸ μὲν δοθὲν ἐπίπεδον τὸ ὑποκείμενον, τὸ δὲ πρὸς αὐτῷ σημεῖον τὸ Α· δεῖ δὴ ἀπὸ τοῦ Α σημείου τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθὰς εὐθεῖαν γραμμὴν ἀναστῆσαι.],
    [Let the given plane be the reference (plane), and $A$ a point in it. So, it is required to set up a straight-line at right-angles to the reference plane at point $A$.],
  )
  #parallel(
    [Νενοήσθω τι σημεῖον μετέωρον τὸ Β, καὶ ἀπὸ τοῦ Β ἐπὶ τὸ ὑποκείμενον ἐπίπεδον κάθετος ἤχθω ἡ ΒΓ, καὶ διὰ τοῦ Α σημείου τῇ ΒΓ παράλληλος ἤχθω ἡ ΑΔ.],
    [Let some raised point $B$ be assumed, and let the perpendicular (straight-line) $B C$ be drawn from $B$ to the reference plane [Prop.~11.11]. And let $A D$ be drawn from point $A$ parallel to $B C$ [Prop.~1.31].],
  )
  #parallel(
    [Ἐπεὶ οὖν δύο εὐθεῖαι παράλληλοί εἰσιν αἱ ΑΔ, ΓΒ, ἡ δὲ μία αὐτῶν ἡ ΒΓ τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν, καὶ ἡ λοιπὴ ἄρα ἡ ΑΔ τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθὰς ἐστιν.],
    [Therefore, since $A D$ and $C B$ are two parallel straight-lines, and one of them, $B C$, is at right-angles to the reference plane, the remaining (one) $A D$ is thus also at right-angles to the reference plane [Prop.~11.8].],
  )
  #parallel(
    [Τῷ ἄρα δοθέντι ἐπιπέδῳ ἀπὸ τοῦ πρὸς αὐτῷ σημείου τοῦ Α πρὸς ὀρθὰς ἀνέσταται ἡ ΑΔ· ὅπερ ἔδει ποιῆσαι.],
    [Thus, $A D$ has been set up at right-angles to the given plane, from the point in it, $A$. (Which is) the very thing it was required to do.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop12.lean")
