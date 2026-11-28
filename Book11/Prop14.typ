#import "../functions.typ": *

#content-box[
  #parallel-proposition(14)
  #parallel(
    [Πρὸς ἃ ἐπίπεδα ἡ αὐτὴ εὐθεῖα ὀρθή ἐστιν, παράλληλα ἔσται τὰ ἐπίπεδα.],
    [Planes to which the same straight-line is at right-angles will be parallel planes.],
  )
  #parallel(
    [Εὐθεῖα γάρ τις ἡ ΑΒ πρὸς ἑκάτερον τῶν ΓΔ, ΕΖ ἐπιπέδων πρὸς ὀρθὰς ἔστω· λέγω, ὅτι παράλληλά ἐστι τὰ ἐπίπεδα.],
    [For let some straight-line $A B$ be at right-angles to each of the planes $C D$ and $E F$. I say that the planes are parallel.],
  )
  #parallel-image("/Book11/fig14", 2in)
  #parallel(
    [Εἰ γὰρ μή, ἐκβαλλόμενα συμπεσοῦνται. συμπιπτέτωσαν· ποιήσουσι δὴ κοινὴν τομὴν εὐθεῖαν. ποιείτωσαν τὴν ΗΘ, καὶ εἰλήφθω ἐπὶ τῆς ΗΘ τυχὸν σημεῖον τὸ Κ, καὶ ἐπεζεύχθωσαν αἱ ΑΚ, ΒΚ.],
    [For, if not, being produced, they will meet. Let them have met. So they will make a straight-line as a common section [Prop.~11.3]. Let them have made $G H$. And let some random point $K$ be taken on $G H$. And let $A K$ and $B K$ be joined.],
  )
  #parallel(
    [Καὶ ἐπεὶ ἡ ΑΒ ὀρθή ἐστι πρὸς τὸ ΕΖ ἐπίπεδον, καὶ πρὸς τὴν ΒΚ ἄρα εὐθεῖαν οὖσαν ἐν τῷ ΕΖ ἐκβληθέντι ἐπιπέδῳ ὀρθή ἐστιν ἡ ΑΒ· ἡ ἄρα ὑπὸ ΑΒΚ γωνία ὀρθή ἐστιν. διὰ τὰ αὐτὰ δὴ καὶ ἡ ὑπὸ ΒΑΚ ὀρθή ἐστιν. τριγώνου δὴ τοῦ ΑΒΚ αἱ δύο γωνίαι αἱ ὑπὸ ΑΒΚ, ΒΑΚ δυσὶν ὀρθαῖς εἰσιν ἴσαι· ὅπερ ἐστὶν ἀδύνατον. οὐκ ἄρα τὰ ΓΔ, ΕΖ ἐπίπεδα ἐκβαλλόμενα συμπεσοῦνται· παράλληλα ἄρα ἐστὶ τὰ ΓΔ, ΕΖ ἐπίπεδα.],
    [And since $A B$ is at right-angles to the plane $E F$, $A B$ is thus also at right-angles to $B K$, which is a straight-line in the produced plane $E F$ [Def.~11.3]. Thus, angle $A B K$ is a right-angle. So, for the same (reasons), $B A K$ is also a right-angle. So the (sum of the) two angles $A B K$ and $B A K$ in the triangle $A B K$ is equal to two right-angles. The very thing is impossible [Prop.~1.17]. Thus, planes $C D$ and $E F$, being produced, will not meet. Planes $C D$ and $E F$ are thus parallel [Def.~11.8].],
  )
  #parallel(
    [Πρὸς ἃ ἐπίπεδα ἄρα ἡ αὐτὴ εὐθεῖα ὀρθή ἐστιν, παράλληλά ἐστι τὰ ἐπίπεδα· ὅπερ ἔδει δεῖξαι.],
    [Thus, planes to which the same straight-line is at right-angles are parallel planes. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop14.lean")
