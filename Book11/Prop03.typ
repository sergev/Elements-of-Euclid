#import "../functions.typ": *

#content-box[
  #parallel-proposition(3)
  #parallel(
    [Ἐὰν δύο ἐπίπεδα τεμνῇ ἄλληλα, ἡ κοινὴ αὐτῶν τομὴ εὐθεῖά ἐστιν.],
    [If two planes cut one another then their common section is a straight-line.],
  )
  #parallel-image("/Book11/fig03", 1.8in)
  #parallel(
    [Δύο γὰρ ἐπίπεδα τὰ ΑΒ, ΒΓ τεμνέτω ἄλληλα, κοινὴ δὲ αὐτῶν τομὴ ἔστω ἡ ΔΒ γραμμή· λέγω, ὅτι ἡ ΔΒ γραμμὴ εὐθεῖά ἐστιν.],
    [For let the two planes $A B$ and $B C$ cut one another, and let their common section be the line $D B$. I say that the line $D B$ is straight.],
  )
  #parallel(
    [Εἰ γὰρ μή, ἐπεζεύχθω ἀπὸ τοῦ Δ ἐπὶ τὸ Β ἐν μὲν τῷ ΑΒ ἐπιπέδῳ εὐθεῖα ἡ ΔΕΒ, ἐν δὲ τῷ ΒΓ ἐπιπέδῳ εὐθεῖα ἡ ΔΖΒ. ἔσται δὴ δύο εὐθειῶν τῶν ΔΕΒ, ΔΖΒ τὰ αὐτὰ πέρατα, καὶ περιέξουσι δηλαδὴ χωρίον· ὅπερ ἄτοπον. οὔκ ἄρα αἰ ΔΕΒ, ΔΖΒ εὐθεῖαί εἰσιν. ὁμοίως δὴ δείξομεν, ὅτι οὐδὲ ἄλλη τις ἀπὸ τοῦ Δ ἐπὶ τὸ Β ἐπιζευγνυμένη εὐθεῖα ἔσται πλὴν τῆς ΔΒ κοινῆς τομῆς τῶν ΑΒ, ΒΓ ἐπιπέδων.],
    [For, if not, let the straight-line $D E B$ be joined from $D$ to $B$ in the plane $A B$, and the straight-line $D F B$ in the plane $B C$. So two straight-lines, $D E B$ and $D F B$, will have the same ends, and they will clearly enclose an area. The very thing (is) absurd. Thus, $D E B$ and $D F B$ are not straight-lines. So, similarly, we can show that no other straight-line can be joined from $D$ to $B$ except $D B$, the common section of the planes $A B$ and $B C$.],
  )
  #parallel(
    [Ἐὰν ἄρα δύο ἐπίπεδα τέμνῃ ἄλληλα, ἡ κοινὴ αὐτῶν τομὴ εὐθεῖά ἐστιν· ὅπερ ἔδει δεῖξαι.],
    [Thus, if two planes cut one another then their common section is a straight-line. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop03.lean")
