#import "../functions.typ": *

#content-box[
  #parallel-proposition(2)
  #parallel(
    [Ἐὰν δύο εὐθεῖαι τέμνωσιν ἀλλήλας, ἐν ἑνί εἰσιν ἐπιπέδῳ, καὶ πᾶν τρίγωνον ἐν ἑνί ἐστιν ἐπιπέδῳ.],
    [If two straight-lines cut one another then they are in one plane, and every triangle (formed using segments of both lines) is in one plane.],
  )
  #parallel-image("/Book11/fig02", 2in)
  #parallel(
    [Δύο γὰρ εὐθεῖαι αἱ ΑΒ, ΓΔ τεμνέτωσαν ἀλλήλας κατὰ τὸ Ε σημεῖον. λέγω, ὅτι αἱ ΑΒ, ΓΔ ἐν ἑνί εἰσιν ἐπιπέδῳ, καὶ πᾶν τρίγωνον ἐν ἑνί ἐστιν ἐπιπέδῳ.],
    [For let the two straight-lines $A B$ and $C D$ have cut one another at point $E$. I say that $A B$ and $C D$ are in one plane, and that every triangle (formed using segments of both lines) is in one plane.],
  )
  #parallel(
    [Εἰλήφθω γὰρ ἐπὶ τῶν ΕΓ, ΕΒ τυχόντα σημεῖα τὰ Ζ, Η, καὶ ἐπεζεύχθωσαν αἱ ΓΒ, ΖΗ, καὶ διήχθωσαν αἱ ΖΘ, ΗΚ· λέγω πρῶτον, ὅτι τὸ ΕΓΒ τρίγωνον ἐν ἑνί ἐστιν ἐπιπέδῳ. εἰ γάρ ἐστι τοῦ ΕΓΒ τριγώνου μέρος ἤτοι τὸ ΖΘΓ ἢ τὸ ΗΒΚ ἐν τῷ ὑποκειμένῳ [ἐπιπέδῳ], τὸ δὲ λοιπὸν ἐν ἄλλῳ, ἔσται καὶ μιᾶς τῶν ΕΓ, ΕΒ εὐθειῶν μέρος μέν τι ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, τὸ δὲ ἐν αλλῳ. εἰ δὲ τοῦ ΕΓΒ τριγώνου τὸ ΖΓΒΗ μέρος ᾖ ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, τὸ δὲ λοιπὸν ἐν ἄλλῳ, ἔσται καὶ ἀμφοτέρων τῶν ΕΓ, ΕΒ εὐθειῶν μέρος μέν τι ἐν τῷ ὑποκειμένῳ ἐπιπέδῳ, τὸ δὲ ἐν ἄλλω· ὅπερ ἄτοπον ἐδείχθη. τὸ ἄρα ΕΓΒ τρίγωνον ἐν ἑνί ἐστιν ἐπιπέδῳ. ἐν ᾧ δέ ἐστι τὸ ΕΓΒ τρίγωνον, ἐν τούτῳ καὶ ἑκατέρα τῶν ΕΓ, ΕΒ, ἐν ᾧ δὲ ἑκατέρα τῶν ΕΓ, ΕΒ, ἐν τούτῳ καὶ αἱ ΑΒ, ΓΔ. αἱ ΑΒ, ΓΔ ἄρα εὐθεῖαι ἐν ἑνί εἰσιν ἐπιπέδῳ, καὶ πᾶν τρίγωνον ἐν ἑνί ἐστιν ἐπιπέδῳ· ὅπερ ἔδει δεῖξαι.],
    [For let the random points $F$ and $G$ be taken on $E C$ and $E B$ (respectively). And let $C B$ and $F G$ be joined, and let $F H$ and $G K$ be drawn across. I say, first of all, that triangle $E C B$ is in one (reference) plane. For if part of triangle $E C B$, either $F H C$ or $G B K$, is in the reference [plane], and the remainder in a different (plane) then a part of one of the straight-lines $E C$ and $E B$ will also be in the reference plane, and (a part) in a different (plane). And if the part $F C B G$ of triangle $E C B$ is in the reference plane, and the remainder in a different (plane) then parts of both of the straight-lines $E C$ and $E B$ will also be in the reference plane, and (parts) in a different (plane). The very thing was shown to be absurd [Prop.~11.1]. Thus, triangle $E C B$ is in one plane. And in whichever (plane) triangle $E C B$ is (found), in that (plane) $E C$ and $E B$ (will) each also (be found). And in whichever (plane) $E C$ and $E B$ (are) each (found), in that (plane) $A B$ and $C D$ (will) also (be found) [Prop.~11.1]. Thus, the straight-lines $A B$ and $C D$ are in one plane, and every triangle (formed using segments of both lines) is in one plane. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop02.lean")
