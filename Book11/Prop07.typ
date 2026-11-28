#import "../functions.typ": *

#content-box[
  #parallel-proposition(7)
  #parallel(
    [Ἐὰν ὦσι δύο εὐθεῖαι παράλληλοι, ληφθῇ δὲ ἐφ᾿ ἑκατέρας αὐτῶν τυχόντα σημεῖα, ἡ ἐπὶ τὰ σημεῖα ἐπιζευγνυμένη εὐθεῖα ἐν τῷ αὐτῷ ἐπιπέδῳ ἐστὶ ταῖς παραλλήλοις.],
    [If there are two parallel straight-lines, and random points are taken on each of them, then the straight-line joining the two points is in the same plane as the parallel (straight-lines).],
  )
  #parallel-image("/Book11/fig07", 1.5in)
  #parallel(
    [Ἔστωσαν δύο εὐθεῖαι παράλληλοι αἱ ΑΒ, ΓΔ, καὶ εἰλήφθω ἐφ᾿ ἑκατέρας αὐτῶν τυνχόντα σημεῖα τὰ Ε, Ζ· λέγω, ὅτι ἡ ἐπὶ τὰ Ε, Ζ σημεῖα ἐπιζευγνυμένη εὐθεῖα ἐν τῷ αὐτῷ ἐπιπέδῳ ἐστὶ ταῖς παραλλήλοις.],
    [Let $A B$ and $C D$ be two parallel straight-lines, and let the random points $E$ and $F$ be taken on each of them (respectively). I say that the straight-line joining points $E$ and $F$ is in the same (reference) plane as the parallel (straight-lines).],
  )
  #parallel(
    [μὴ γάρ, ἀλλ᾿ εἰ δυνατόν, ἔστω ἐν μετεωροτέρῳ ὡς ἡ ΕΗΖ, καὶ διήχθω διὰ τῆς ΕΗΖ ἐπίπεδον· τομὴν δὴ ποιήσει ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ εὐθεῖαν. ποιείτω ὡς τὴν ΕΖ· δύο ἄρα εὐθεῖαι αἱ ΕΗΖ, ΕΖ χωρίον περιέξουσιν· ὅπερ ἐστὶν ἀδύνατον. οὐκ ἄρα ἡ ἀπὸ τοῦ Ε ἐπὶ τὸ Ζ ἐπιζευγνυμένη εὐθεῖαι ἐν μετεωροτέρῳ ἐστὶν ἐπιπέδῳ· ἐν τῷ διὰ τῶν ΑΒ, ΓΒ ἄρα παραλλήλων ἐστὶν ἐπιπέδῳ ἡ ἀπὸ τοῦ Ε ἐπὶ τὸ Ζ ἐπιζευγνυμένη εὐθεῖα.],
    [For (if) not, and if possible, let it be in a more elevated (plane), such as $E G F$. And let a plane be drawn through $E G F$. So it will make a straight cutting in the reference plane [Prop.~11.3]. Let it make $E F$. Thus, two straight-lines (with the same end-points), $E G F$ and $E F$, will enclose an area. The very thing is impossible. Thus, the straight-line joining $E$ to $F$ is not in a more elevated plane. The straight-line joining $E$ to $F$ is thus in the plane through the parallel (straight-lines) $A B$ and $C D$.],
  )
  #parallel(
    [Ἐὰν ἄρα ὦσι δύο εὐθεῖαι παράλληλοι, ληφθῇ δὲ ἐφ᾿ ἑκατέρας αὐτῶν τυχόντα σημεῖα, ἡ ἐπὶ τὰ σημεῖα ἐπιζευγνυμένη εὐθεῖα ἐν τῷ αὐτῷ ἐπιπέδῳ ἐστὶ ταῖς παραλλήλοις· ὅπερ ἔδει δεῖξαι.],
    [Thus, if there are two parallel straight-lines, and random points are taken on each of them, then the straight-line joining the two points is in the same plane as the parallel (straight-lines). (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop07.lean")
