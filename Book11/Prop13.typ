#import "../functions.typ": *

#content-box[
  #parallel-proposition(13)
  #parallel(
    [Ἀπὸ τοῦ αὐτοῦ σημείου τῷ αὐτῷ ἐπιπέδῳ δύο εὐθεῖαι πρὸς ὀρθὰς οὐκ ἀναστήσονται ἐπὶ τὰ αὐτὰ μέρη.],
    [Two (different) straight-lines cannot be set up at the same point at right-angles to the same plane, on the same side.],
  )
  #parallel-image("/Book11/fig13", 2.5in)
  #parallel(
    [Εἰ γὰρ δυνατόν, ἀπὸ τοῦ αὐτοῦ σημείου τοῦ Α τῷ ὑποκειμένῳ ἐπιπέδῳ δύο εὐθεῖαι αἱ ΑΒ, ΒΓ πρὸς ὀρθὰς ἀνεστάτωσαν ἐπὶ τὰ αὐτὰ μέρη, καὶ διήχθω τὸ διὰ τῶν ΒΑ, ΑΓ ἐπὶπεδον· τομὴν δὴ ποιήσει διὰ τοῦ Α ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ εὐθεῖαν. ποιείτω τὴν ΔΑΕ· αἱ ἄρα ΑΒ, ΑΓ, ΔΑΕ εὐθεῖαι ἐν ἑνι εἰσιν ἐπιπέδῳ. καὶ ἐπεὶ ἡ ΓΑ τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν, καὶ πρὸς πάσας ἄρα τὰς ἁπτομένας αὐτῆς εὐθείας καὶ οὔσας ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ ὀρθὰς ποιήσει γωνίας. ἅπτεται δὲ αὐτῆς ἡ ΔΑΕ οὖσα ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ· ἡ ἄρα ὑπὸ ΓΑΕ γωνία ὀρθή ἐστιν. διὰ τὰ αὐτὰ δὴ καὶ ἡ ὑπὸ ΒΑΕ ὀρθή ἐστιν· ἴση ἄρα ἡ ὑπὸ ΓΑΕ τῇ ὑπὸ ΒΑΕ καί εἰσιν ἐν ἑνὶ ἐπιπέδῳ· ὅπερ ἐστὶν ἀδύνατον.],
    [For, if possible, let the two straight-lines $A B$ and $A C$ be set up at the same point $A$ at right-angles to the reference plane, on the same side. And let the plane through $B A$ and $A C$ be drawn. So it will make a straight cutting (passing) through (point) $A$ in the reference plane [Prop.~11.3]. Let it have made $D A E$. Thus, $A B$, $A C$, and $D A E$ are straight-lines in one plane. And since $C A$ is at right-angles to the reference plane, it will thus also make right-angles with all of the straight-lines joined to it which are also in the reference plane [Def.~11.3]. And $D A E$, which is in the reference plane, is joined to it. Thus, angle $C A E$ is a right-angle. So, for the same (reasons), $B A E$ is also a right-angle. Thus, $C A E$ (is) equal to $B A E$. And they are in one plane. The very thing is impossible.],
  )
  #parallel(
    [Οὐκ ἄρα ἀπὸ τοῦ αὐτοῦ σημείου τῷ αὐτῷ ἐπιπέδῳ δύο εὐθεῖαι πρὸς ὀρθὰς ἀνασταθήσονται ἐπὶ τὰ αὐτὰ μέρη· ὅπερ ἔδει δεῖξαι.],
    [Thus, two (different) straight-lines cannot be set up at the same point at right-angles to the same plane, on the same side. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop13.lean")
