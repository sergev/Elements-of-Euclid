#import "../functions.typ": *

#content-box[
  #parallel-proposition(32)
  #parallel(
    [Τὰ ὑπὸ τὸ αὐτὸ ὕψος ὄντα στερεὰ παραλληλεπίπεδα πρὸς ἄλληλά ἐστιν ὡς αἱ βάσεις.],
    [Parallelepiped solids which (have) the same height are to one another as their bases.],
  )
  #parallel-image("/Book11/fig32", 1in)
  #parallel(
    [Ἔστω ὑπὸ τὸ αὐτὸ ὕψος στερεὰ παραλληλεπίπεδα τὰ ΑΒ, ΓΔ· λέγω, ὅτι τὰ ΑΒ, ΓΔ στερεὰ παραλληλεπίπεδα πρὸς ἄλληλά ἐστιν ὡς αἱ βάσεις, τουτέστιν ὅτι ἐστὶν ὡς ἡ ΑΕ βάσις πρὸς τὴν ΓΖ βάσιν, οὕτως τὸ ΑΒ στερεὸν πρὸς τὸ ΓΔ στερεόν.],
    [Let $A B$ and $C D$ be parallelepiped solids (having) the same height. I say that the parallelepiped solids $A B$ and $C D$ are to one another as their bases. That is to say, as base $A E$ is to base $C F$, so solid $A B$ (is) to solid $C D$.],
  )
  #parallel(
    [Παραβεβλήσθω γὰρ παρὰ τὴν ΖΗ τῷ ΑΕ ἴσον τὸ ΖΘ, καὶ ἀπὸ βάσεως μὲν τῆς ΖΘ, ὕψους δὲ τοῦ αὐτοῦ τῷ ΓΔ στερεὸν παραλληλεπίπεδον συμπεπληρώσθω τὸ ΗΚ. ἴσον δή ἐστι τὸ ΑΒ στερεὸν τῷ ΗΚ στερεῷ· ἐπί τε γὰρ ἴσων βάσεών εἰσι τῶν ΑΕ, ΖΘ καὶ ὑπὸ τὸ αὐτο ὕψος. καὶ ἐπεὶ στερεὸν παραλληλεπίπεδον τὸ ΓΚ ἐπιπέδῳ τῷ ΔΗ τέτμηται παραλλήλῳ ὄντι τοῖς ἀπεναντίον ἐπιπέδοις, ἔστιν ἄρα ὡς ἡ ΓΖ βάσις πρὸς τὴν ΖΘ βάσιν, οὕτως τὸ ΓΔ στερεὸν πρὸς τὸ ΔΘ στερεόν. ἴση δὲ ἡ μὲν ΖΘ βάσις τῇ ΑΕ βάσει, τὸ δὲ ΗΚ στερεὸν τῷ ΑΒ στερεῷ· ἔστιν ἄρα καὶ ὡς ἡ ΑΕ βάσις πρὸς τὴν ΓΖ βάσιν, οὕτως τὸ ΑΒ στερεὸν πρὸς τὸ ΓΔ στερεόν.],
    [For let $F H$, equal to $A E$, be applied to $F G$ (in the angle $F G H$ equal to angle $L C G$) [Prop.~1.45]. And let the parallelepiped solid $G K$, (having) the same height as $C D$, be completed on the base $F H$. So solid $A B$ is equal to solid $G K$. For they are on the equal bases $A E$ and $F H$, and (have) the same height [Prop.~11.31]. And since the parallelepiped solid $C K$ has been cut by the plane $D G$, which is parallel to the opposite planes (of $C K$), thus as the base $C F$ is to the base $F H$, so the solid $C D$ (is) to the solid $D H$ [Prop.~11.25]. And base $F H$ (is) equal to base $A E$, and solid $G K$ to solid $A B$. And thus as base $A E$ is to base $C F$, so solid $A B$ (is) to solid $C D$.],
  )
  #parallel(
    [Τὰ ἄρα ὑπὸ τὸ αὐτὸ ὕψος ὄντα στερεὰ παραλληλεπίπεδα πρὸς ἄλληλά ἐστιν ὡς αἱ βάσεις· ὅπερ ἔδει δεῖξαι.],
    [Thus, parallelepiped solids which (have) the same height are to one another as their bases. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop32.lean")
