#import "../functions.typ": *

#content-box[
  #parallel-proposition(9)
  #parallel(
    [Αἱ τῇ αὐτῇ εὐθείᾳ παράλληλοι καὶ μὴ οὖσαι αὐτῇ ἐν τῷ αὐτῷ ἐπιπέδῳ καὶ ἀλλήλαις εἰσὶ παράλληλοι.],
    [(Straight-lines) parallel to the same straight-line, and which are not in the same plane as it, are also parallel to one another.],
  )
  #parallel-image("/Book11/fig09", 1.6in)
  #parallel(
    [Ἔστω γὰρ ἑκατέρα τῶν ΑΒ, ΓΔ τῇ ΕΖ παράλληλος μὴ οὖσαι αὐτῇ ἐν τῷ αὐτῷ ἐπιπέδῳ· λέγω, ὅτι παράλληλός ἐστιν ἡ ΑΒ τῇ ΓΔ.],
    [For let $A B$ and $C D$ each be parallel to $E F$, not being in the same plane as it. I say that $A B$ is parallel to $C D$.],
  )
  #parallel(
    [Εἰλήφθω γὰρ ἐπὶ τῆς ΕΖ τυχὸν σημεῖον τὸ Η, καὶ ἀπ᾿ αὐτοῦ τῇ ΕΖ ἐν μὲν τῷ διὰ τῶν ΕΖ, ΑΒ ἐπιπέδῳ πρὸς ὀρθὰς ἤχθω ἡ ΗΘ, ἐν δὲ τῷ διὰ τῶν ΖΕ, ΓΔ τῇ ΕΖ πάλιν πρὸς ὀρθὰς ἤχθω ἡ ΗΚ.],
    [For let some point $G$ be taken at random on $E F$. And from it let $G H$ be drawn at right-angles to $E F$ in the plane through $E F$ and $A B$. And let $G K$ be drawn, again at right-angles to $E F$, in the plane through $F E$ and $C D$.],
  )
  #parallel(
    [Καὶ ἐπεὶ ἡ ΕΖ πρὸς ἑκατέραν τῶν ΗΘ, ΗΚ ὀρθή ἐστιν, ἡ ΕΖ ἄρα καὶ τῷ διὰ τῶν ΗΘ, ΗΚ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν. καί ἐστιν ἡ ΕΖ τῇ ΑΒ παράλληλος· καὶ ἡ ΑΒ ἄρα τῷ διὰ τῶν ΘΗΚ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν. διὰ τὰ αὐτὰ δὴ καὶ ἡ ΓΔ τῷ διὰ τῶν ΘΗΚ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν· ἑκατέρα ἄρα τῶν ΑΒ, ΓΔ τῷ διὰ τῶν ΘΗΚ ἐπιπέδῳ πρὸς ὀρθάς ἐστιν. ἐὰν δὲ δύο εὐθεῖαι τῷ αὐτῷ ἐπιπέδῳ πρὸς ὀρθὰς ὦσιν, παράλληλοί εἰσιν αἱ εὐθεῖαι· παράλληλος ἄρα ἐστὶν ἡ ΑΒ τῇ ΓΔ· ὅπερ ἔδει δεῖξαι.],
    [And since $E F$ is at right-angles to each of $G H$ and $G K$, $E F$ is thus also at right-angles to the plane through $G H$ and $G K$ [Prop.~11.4]. And $E F$ is parallel to $A B$. Thus, $A B$ is also at right-angles to the plane through $H G K$ [Prop.~11.8]. So, for the same (reasons), $C D$ is also at right-angles to the plane through $H G K$. Thus, $A B$ and $C D$ are each at right-angles to the plane through $H G K$. And if two straight-lines are at right-angles to the same plane then the straight-lines are parallel [Prop.~11.6]. Thus, $A B$ is parallel to $C D$. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop09.lean")
