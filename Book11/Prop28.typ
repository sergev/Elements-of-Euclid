#import "../functions.typ": *

#content-box[
  #parallel-proposition(28)
  #parallel(
    [Ἐὰν στερεὸν παραλληλεπίπεδον ἐπιπέδῳ τμηθῇ κατὰ τὰς διαγωνίους τῶν ἀπεναντίον ἐπιπέδων, δίχα τμηθήσεται τὸ στερεὸν ὑπὸ τοῦ ἐπιπέδου.],
    [If a parallelepiped solid is cut by a plane (passing) through the diagonals of (a pair of) opposite planes then the solid will be cut in half by the plane.],
  )
  #parallel-image("/Book11/fig28", 1.8in)
  #parallel(
    [Στερεὸν γὰρ παραλληλεπίπεδον τὸ ΑΒ ἐπιπέδῳ τῷ ΓΔΕΖ τετμήσθω κατὰ τὰς διαγωνίους τῶν ἀπεναντίον ἐπιπέδων τὰς ΓΖ, ΔΕ· λέγω, ὅτι δίχα τμηθήσεται τὸ ΑΒ στερεὸν ὑπὸ τοῦ ΓΔΕΖ ἐπιπέδου.],
    [For let the parallelepiped solid $A B$ be cut by the plane $C D E F$ (passing) through the diagonals of the opposite planes $C F$ and $D E$.#content-box-note[Here, it is assumed that the two diagonals lie in the same plane. The proof is easily supplied.] I say that the solid $A B$ will be cut in half by the plane $C D E F$.],
  )
  #parallel(
    [Ἐπεὶ γὰρ ἴσον ἐστὶ τὸ μὲν ΓΗΖ τρίγωνον τῷ ΓΖΒ τριγώνῳ, τὸ δὲ ΑΔΕ τῷ ΔΕΘ, ἔστι δὲ καὶ τὸ μὲν ΓΑ παραλληλόγραμμον τῷ ΕΒ ἴσον· ἀπεναντίον γάρ· τὸ δὲ ΗΕ τῷ ΓΘ, καὶ τὸ πρίσμα ἄρα τὸ περιεχόμενον ὑπὸ δύο μὲν τριγώνων τῶν ΓΗΖ, ΑΔΕ, τριῶν δὲ παραλληλογράμμων τῶν ΗΕ, ΑΓ, ΓΕ ἴσον ἐστὶ τῷ πρίσματι τῷ περιεχομένῳ ὑπὸ δύο μὲν τριγώνων τῶν ΓΖΒ, ΔΕΘ, τριῶν δὲ παραλληλογράμμων τῶν ΓΘ, ΒΕ, ΓΕ· ὑπὸ γὰρ ἴσων ἐπιπέδων περιέχονται τῷ τε πλήθει καὶ τῷ μεγέθει. ὥστε ὅλον τὸ ΑΒ στερεὸν δίχα τέτμηται ὑπὸ τοῦ ΓΔΕΖ ἐπιπέδου· ὅπερ ἔδει δεῖξαι.],
    [For since triangle $C G F$ is equal to triangle $C F B$, and $A D E$ (is equal) to $D E H$ [Prop.~1.34], and parallelogram $C A$ is also equal to $E B$---for (they are) opposite [Prop.~11.24]---and $G E$ (equal) to $C H$, thus the prism contained by the two triangles $C G F$ and $A D E$, and the three parallelograms $G E$, $A C$, and $C E$, is also equal to the prism contained by the two triangles $C F B$ and $D E H$, and the three parallelograms $C H$, $B E$, and $C E$. For they are contained by planes (which are) equal in number and in magnitude [Def.~11.10].#content-box-note[However, strictly speaking, the prisms are not similarly arranged, being mirror images of one another.] Thus, the whole of solid $A B$ is cut in half by the plane $C D E F$. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop28.lean")
