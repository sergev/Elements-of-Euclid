#import "../functions.typ": *

#content-box[
  #parallel-proposition(19)
  #parallel(
    [Ἐὰν δύο ἐπίπεδα τέμνοντα ἄλληλα ἐπιπέδῳ τινὶ πρὸς ὀρθὰς ᾖ, καὶ ἡ κοινὴ αὐτῶν τομὴ τῷ αὐτῷ ἐπιπέδῳ πρὸς ὀρθὰς ἔσται.],
    [If two planes cutting one another are at right-angles to some plane then their common section will also be at right-angles to the same plane.],
  )
  #parallel-image("/Book11/fig19", 2.2in)
  #parallel(
    [Δύο γὰρ ἐπίπεδα τὰ ΑΒ, ΒΓ τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθὰς ἔστω, κοινὴ δὲ αὐτῶν τομὴ ἔστω ἡ ΒΔ· λέγω, ὅτι ἡ ΒΔ τῷ ὑποκειμένῳ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν.],
    [For let the two planes $A B$ and $B C$ be at right-angles to a reference plane, and let their common section be $B D$. I say that $B D$ is at right-angles to the reference plane.],
  )
  #parallel(
    [μὴ γάρ, καὶ ἤχθωσαν ἀπὸ τοῦ Δ σημείου ἐν μὲν τῷ ΑΒ ἐπιπέδῳ τῇ ΑΔ εὐθείᾳ πρὸς ὀρθὰς ἡ ΔΕ, ἐν δὲ τῷ ΒΓ ἐπιπέδῳ τῇ ΓΔ πρὸς ὀρθὰς ἡ ΔΖ.],
    [For (if) not, let $D E$ also be drawn from point $D$, in the plane $A B$, at right-angles to the straight-line $A D$, and $D F$, in the plane $B C$, at right-angles to $C D$.],
  )
  #parallel(
    [Καὶ ἐπεὶ τὸ ΑΒ ἐπίπεδον ὀρθόν ἐστι πρὸς τὸ ὑποκείμενον, καὶ τῇ κοινῇ αὐτῶν τομῇ τῇ ΑΔ πρὸς ὀρθὰς ἐν τῷ ΑΒ ἐπιπέδῳ ἦκται ἡ ΔΕ, ἡ ΔΕ ἄρα ὀρθή ἐστι πρὸς τὸ ὑποκείμενον ἐπίπεδον. ὁμοίως δὴ δείξομεν, ὅτι καὶ ἡ ΔΖ ὀρθή ἐστι πρὸς τὸ ὑποκείμενον ἐπίπεδον. ἀπὸ τοῦ αὐτοῦ ἄρα σημείου τοῦ Δ τῷ ὑποκειμένῳ ἐπιπέδῳ δύο εὐθεῖα πρὸς ὀρθὰς ἀνεσταμέναι εἰσὶν ἐπὶ τὰ αὐτὰ μέρη· ὅπερ ἐστὶν ἀδύνατον. οὐκ ἄρα τῷ ὑποκειμένῳ ἐπιπέδῳ ἀπὸ τοῦ Δ σημείου ἀνασταθήσεται πρὸς ὀρθὰς πλὴν τῆς ΔΒ κοινῆς τομῆς τῶν ΑΒ, ΒΓ ἐπιπέδων.],
    [And since the plane $A B$ is at right-angles to the reference (plane), and $D E$ has been drawn at right-angles to their common section $A D$, in the plane $A B$, $D E$ is thus at right-angles to the reference plane [Def.~11.4]. So, similarly, we can show that $D F$ is also at right-angles to the reference plane. Thus, two (different) straight-lines are set up, at the same point $D$, at right-angles to the reference plane, on the same side. The very thing is impossible [Prop.~11.13]. Thus, no (other straight-line) except the common section $D B$ of the planes $A B$ and $B C$ can be set up at point $D$, at right-angles to the reference plane.],
  )
  #parallel(
    [Ἐὰν ἄρα δύο ἐπίπεδα τέμνοντα ἄλληλα ἐπιπέδῳ τινὶ πρὸς ὀρθὰς ᾖ, καὶ ἡ κοινὴ αὐτῶν τομὴ τῷ αὐτῷ ἐπιπέδῳ πρὸς ὀρθὰς ἔσται· ὅπερ ἔδει δεῖξαι.],
    [Thus, if two planes cutting one another are at right-angles to some plane then their common section will also be at right-angles to the same plane. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop19.lean")
