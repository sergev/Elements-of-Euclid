#import "../functions.typ": *

#content-box[
  #parallel-proposition(16)
  #parallel(
    [Ἐὰν δύο ἐπίπεδα παράλληλα ὑπὸ ἐπιπέδου τινὸς τέμνηται, αἱ κοιναὶ αὐτῶν τομαὶ παράλληλοί εἰσιν.],
    [If two parallel planes are cut by some plane then their common sections are parallel.],
  )
  #parallel(
    [Δύο γὰρ ἐπίπεδα παράλληλα τὰ ΑΒ, ΓΔ ὑπὸ ἐπιπέδου τοῦ ΕΖΗΘ τεμνέσθω, κοιναὶ δὲ αὐτῶν τομαὶ ἔστωσαν αἱ ΕΖ, ΗΘ· λέγω, ὅτι παράλληλός ἐστιν ἡ ΕΖ τῇ ΗΘ.],
    [For let the two parallel planes $A B$ and $C D$ be cut by the plane $E F G H$. And let $E F$ and $G H$ be their common sections. I say that $E F$ is parallel to $G H$.],
  )
  #parallel(
    [Εἰ γὰρ μή, ἐκβαλλόμεναι αἱ ΕΖ, ΗΘ ἤτοι ἐπὶ τὰ Ζ, Θ μέρη ἢ ἐπὶ τὰ Ε, Η συμπεσοῦνται. ἐκβεβλήσθωσαν ὡς ἐπὶ τὰ Ζ, Θ μέρη καὶ συμπιπτέτωσαν πρότερον κατὰ τὸ Κ. καὶ ἐπεὶ ἡ ΕΖΚ ἐν τῷ ΑΒ ἐστιν ἐπιπέδῳ, καὶ πάντα ἄρα τὰ ἐπὶ τῆς ΕΖΚ σημεῖα ἐν τῷ ΑΒ ἐστιν ἐπιπέδῳ. ἓν δὲ τῶν ἐπὶ τῆς ΕΖΚ εὐθείας σημείων ἐστὶ τὸ Κ· τὸ Κ ἄρα ἐν τῷ ΑΒ ἐστιν ἐπιπέδῳ. διὰ τὰ αὐτὰ δὴ τὸ Κ καὶ ἐν τῷ ΓΔ ἐστιν ἐπιπέδῳ· τὰ ΑΒ, ΓΔ ἄρα ἐπίπεδα ἐκβαλλόμενα συμπεσοῦνται. οὐ συμπίπτουσι δὲ διὰ τὸ παράλληλα ὑποκεῖσθαι· οὐκ ἄρα αἱ ΕΖ, ΗΘ εὐθεῖαι ἐκβαλλόμεναι ἐπὶ τὰ Ζ, Θ μέρη συμπεσοῦνται. ὁμοίως δὴ δείξομεν, ὅτι αἱ ΕΖ, ΗΘ εὐθεῖαι οὐδέ ἐπὶ τὰ Ε, Η μέρη ἐκβαλλόμεναι συμπεσοῦνται. αἱ δὲ ἐπὶ μηδέτερα τὰ μέρη συμπίπτουσαι παράλληλοί εἰσιν. παράλληλος ἄρα ἐστὶν ἡ ΕΖ τῇ ΗΘ.],
    [For, if not, being produced, $E F$ and $G H$ will meet either in the direction of $F$, $H$, or of $E$, $G$. Let them be produced, as in the direction of $F$, $H$, and let them, first of all, have met at $K$. And since $E F K$ is in the plane $A B$, all of the points on $E F K$ are thus also in the plane $A B$ [Prop.~11.1]. And $K$ is one of the points on $E F K$. Thus, $K$ is in the plane $A B$. So, for the same (reasons), $K$ is also in the plane $C D$. Thus, the planes $A B$ and $C D$, being produced, will meet. But they do not meet, on account of being (initially) assumed (to be mutually) parallel. Thus, the straight-lines $E F$ and $G H$, being produced in the direction of $F$, $H$, will not meet. So, similarly, we can show that the straight-lines $E F$ and $G H$, being produced in the direction of $E$, $G$, will not meet either. And (straight-lines in one plane which), being produced, do not meet in either direction are parallel [Def.~1.23]. $E F$ is thus parallel to $G H$.],
  )
  #parallel-image("/Book11/fig16", 2in)
  #parallel(
    [Ἐὰν ἄρα δύο ἐπίπεδα παράλληλα ὑπὸ ἐπιπέδου τινὸς τέμνηται, αἱ κοιναὶ αὐτῶν τομαὶ παράλληλοί εἰσιν· ὅπερ ἔδει δεῖξαι.],
    [Thus, if two parallel planes are cut by some plane then their common sections are parallel. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop16.lean")
