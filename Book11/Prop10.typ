#import "../functions.typ": *

#content-box[
  #parallel-proposition(10)
  #parallel(
    [Ἐὰν δύο εὐθεῖαι ἁπτόμεναι ἀλλήλων παρὰ δύο εὐθείας ἁπτομένας ἀλλήλων ὦσι μὴ ἐν τῷ αὐτῷ ἐπιπέδῳ, ἵσας γωνίας περιέξουσιν.],
    [If two straight-lines joined to one another are (respectively) parallel to two straight-lines joined to one another, (but are) not in the same plane, then they will contain equal angles.],
  )
  #parallel(
    [Δύο γὰρ εὐθεῖαι αἱ ΑΒ, ΒΓ ἁπτόμεναι ἀλλήλων παρὰ δύο εὐθείας τὰς ΔΕ, ΕΖ ἁπτομένας ἀλλήλων ἔστωσαν μὴ ἐν τῷ αὐτῷ ἐπιπέδῳ· λέγω, ὅτι ἴση ἐστὶν ἡ ὑπὸ ΑΒΓ γωνία τῇ ὑπὸ ΔΕΖ.],
    [For let the two straight-lines joined to one another, $A B$ and $B C$, be (respectively) parallel to the two straight-lines joined to one another, $D E$ and $E F$, (but) not in the same plane. I say that angle $A B C$ is equal to (angle) $D E F$.],
  )
  #parallel(
    [Ἀπειλήφθωσαν γὰρ αἱ ΒΑ, ΒΓ, ΕΔ, ΕΖ ἴσαι ἀλλήλαις, καὶ ἐπεζεύχθωσαν αἱ ΑΔ, ΓΖ, ΒΕ, ΑΓ, ΔΖ.],
    [For let $B A$, $B C$, $E D$, and $E F$ be cut off (so as to be, respectively) equal to one another. And let $A D$, $C F$, $B E$, $A C$, and $D F$ be joined.],
  )
  #parallel(
    [Καὶ ἐπεὶ ἡ ΒΑ τῇ ΕΔ ἴση ἐστὶ καὶ παράλληλος, καὶ ἡ ΑΔ ἄρα τῇ ΒΕ ἴση ἐστὶ καὶ παράλληλος. διὰ τὰ αὐτὰ δὴ καὶ ἡ ΓΖ τῇ ΒΕ ἴση ἐστὶ καὶ παράλληλος· ἑκατέρα ἄρα τῶν ΑΔ, ΓΖ τῇ ΒΕ ἴση ἐστὶ καὶ παράλληλος. αἱ δὲ τῇ αὐτῇ εὐθείᾳ παράλληλοι καὶ μὴ οὖσαι αὐτῇ ἐν τῷ αὐτῷ ἐπιπέδῳ καὶ ἀλλήλαις εἰσὶ παράλληλοι· παράλληλος ἄρα ἐστὶν ἡ ΑΔ τῇ ΓΖ καὶ ἴση. καὶ ἐπιζευγνύουσιν αὐτὰς αἱ ΑΓ, ΔΖ· καὶ ἡ ΑΓ ἄρα τῇ ΔΖ ἴση ἐστὶ καὶ παράλληλος. καὶ ἐπεὶ δύο αἱ ΑΒ, ΒΓ δυσὶ ταῖς ΔΕ, ΕΖ ἴσαι εἰσίν, καὶ βάσις ἡ ΑΓ βάσει τῇ ΔΖ ἴση, γωνία ἄρα ἡ ὑπὸ ΑΒΓ γωνίᾳ τῇ ὑπὸ ΔΕΖ ἐστιν ἴση.],
    [And since $B A$ is equal and parallel to $E D$, $A D$ is thus also equal and parallel to $B E$ [Prop.~1.33]. So, for the same reasons, $C F$ is also equal and parallel to $B E$. Thus, $A D$ and $C F$ are each equal and parallel to $B E$. And straight-lines parallel to the same straight-line, and which are not in the same plane as it, are also parallel to one another [Prop.~11.9]. Thus, $A D$ is parallel and equal to $C F$. And $A C$ and $D F$ join them. Thus, $A C$ is also equal and parallel to $D F$ [Prop.~1.33]. And since the two (straight-lines) $A B$ and $B C$ are equal to the two (straight-lines) $D E$ and $E F$ (respectively), and the base $A C$ (is) equal to the base $D F$, the angle $A B C$ is thus equal to the (angle) $D E F$ [Prop.~1.8].],
  )
  #parallel-image("/Book11/fig10", 2in, greek: false)
  #parallel(
    [Ἐὰν ἄρα δύο εὐθεῖαι ἁπτόμεναι ἀλλήλων παρὰ δύο εὐθείας ἁπτομένας ἀλλήλων ὦσι μὴ ἐν τῷ αὐτῷ ἐπιπέδῳ, ἵσας γωνίας περιέξουσιν· ὅπερ ἔδει δεῖξαι.],
    [Thus, if two straight-lines joined to one another are (respectively) parallel to two straight-lines joined to one another, (but are) not in the same plane, then they will contain equal angles. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop10.lean")
