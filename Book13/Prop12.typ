#import "../functions.typ": *

#content-box[
  #parallel-proposition(12)
  #parallel(
    [Ἐὰν εἰς κύκλον τρίγωνον ἰσόπλευρον ἐγγραφῇ, ἡ τοῦ τριγώνου πλευρὰ δυνάμει τριπλασίων ἐστὶ τῆς ἐκ τοῦ κέντρου τοῦ κύκλου.],
    [If an equilateral triangle is inscribed in a circle then the square on the side of the triangle is three times the (square) on the radius of the circle.],
  )
  #parallel(
    [Ἐστω κύκλος ὁ ΑΒΓ, καὶ εἰς αὐτὸν τρίγωνον ἰσόπλευρον ἐγγεγράφθω τὸ ΑΒΓ· λέγω, ὅτι τοῦ ΑΒΓ τριγώνου μία πλευρὰ δυνάμει τριπλασίων ἐστὶ τῆς ἐκ τοῦ κέντρου τοῦ ΑΒΓ κύκλου.],
    [Let there be a circle $A B C$, and let the equilateral triangle $A B C$ have been inscribed in it [Prop.~4.2]. I say that the square on one side of triangle $A B C$ is three times the (square) on the radius of circle $A B C$.],
  )
  #parallel-image("/Book13/fig12", 2.5in)
  #parallel(
    [Εἰλήφθω γὰρ τὸ κέντρον τοῦ ΑΒΓ κύκλου τὸ Δ, καὶ ἐπιζευχθεῖσα ἡ ΑΔ διήχθω ἐπὶ τὸ Ε, καὶ ἐπεζεύχθω ἡ ΒΕ.],
    [For let the center, $D$, of circle $A B C$ be found [Prop.~3.1]. And $A D$ (being) joined, let it be drawn across to $E$. And let $B E$ be joined.],
  )
  #parallel(
    [Καὶ ἐπεὶ ἰσόπλευρόν ἐστι τὸ ΑΒΓ τρίγωνον, ἡ ΒΕΓ ἄρα περιφέρεια τρίτον μέρος ἐστὶ τῆς τοῦ ΑΒΓ κύκλου περιφερείας. ἡ ἄρα ΒΕ περιφέρεια ἕκτον ἐστὶ μέρος τῆς τοῦ κύκλου περιφερείας· ἑξαγώνου ἄρα ἐστὶν ἡ ΒΕ εὐθεῖα· ἴση ἄρα ἐστὶ τῇ ἐκ τοῦ κέντρου τῇ ΔΕ. καὶ ἐπεὶ διπλῆ ἐστιν ἡ ΑΕ τῆς ΔΕ, τετραπλάσιον ἐστι τὸ ἀπὸ τῆς ΑΕ τοῦ ἀπὸ τῆς ΕΔ, τουτέστι τοῦ ἀπὸ τῆς ΒΕ. ἴσον δὲ τὸ ἀπὸ τῆς ΑΕ τοῖς ἀπὸ τῶν ΑΒ, ΒΕ· τὰ ἄρα ἀπὸ τῶν ΑΒ, ΒΕ τετραπλάσιά ἐστι τοῦ ἀπὸ τῆς ΒΕ. διελόντι ἄρα τὸ ἀπὸ τῆς ΑΒ τριπλάσιόν ἐστι τοῦ ἀπὸ ΒΕ. ἴση δὲ ἡ ΒΕ τῇ ΔΕ· τὸ ἄρα ἀπὸ τῆς ΑΒ τριπλάσιόν ἐστι τοῦ ἀπὸ τῆς ΔΕ.],
    [And since triangle $A B C$ is equilateral, circumference $B E C$ is thus the third part of the circumference of circle $A B C$. Thus, circumference $B E$ is the sixth part of the circumference of the circle. Thus, straight-line $B E$ is (the side) of a hexagon. Thus, it is equal to the radius $D E$ [Prop.~4.15 corr.]. And since $A E$ is double $D E$, the (square) on $A E$ is four times the (square) on $E D$---that is to say, of the (square) on $B E$. And the (square) on $A E$ (is) equal to the (sum of the squares) on $A B$ and $B E$ [Props.~3.31, 1.47]. Thus, the (sum of the squares) on $A B$ and $B E$ is four times the (square) on $B E$. Thus, via separation, the (square) on $A B$ is three times the (square) on $B E$. And $B E$ (is) equal to $D E$. Thus, the (square) on $A B$ is three times the (square) on $D E$.],
  )
  #parallel(
    [Ἡ ἄρα τοῦ τριγώνου πλευρὰ δυνάμει τριπλασία ἐστὶ τῆς ἐκ τοῦ κέντρου [τοῦ κύκλου]· ὅπερ ἔδει δεῖξαι.],
    [Thus, the square on the side of the triangle is three times the (square) on the radius [of the circle]. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book13/Prop12.lean")
