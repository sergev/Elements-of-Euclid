#import "../functions.typ": *

#content-box[
  #parallel-proposition(17)
  #parallel(
    [Ἐὰν δύο εὐθεῖαι ὑπὸ παραλλήλων ἐπιπεδων τέμνωνται, εἰς τοὺς αὐτοὺς λόγους τμηθήσονται.],
    [If two straight-lines are cut by parallel planes then they will be cut in the same ratios.],
  )
  #parallel(
    [Δύο γὰρ εὐθεῖαι αἱ ΑΒ, ΓΔ ὑπὸ παραλλήλων ἐπιπέδων τῶν ΗΘ, ΚΛ, ΜΝ τεμνέσθωσαν κατὰ τὰ Α, Ε, Β, Γ, Ζ, Δ σημεῖα· λέγω, ὅτι ἐστὶν ὡς ἡ ΑΕ εὐθεῖα πρὸς τὴν ΕΒ, οὕτως ἡ ΓΖ πρὸς τὴν ΖΔ.],
    [For let the two straight-lines $A B$ and $C D$ be cut by the parallel planes $G H$, $K L$, and $M N$ at the points $A$, $E$, $B$, and $C$, $F$, $D$ (respectively). I say that as the straight-line $A E$ is to $E B$, so $C F$ (is) to $F D$.],
  )
  #parallel(
    [Ἐπεζεύχθωσαν γὰρ αἱ ΑΓ, ΒΔ, ΑΔ, καὶ συμβαλλέτω ἡ ΑΔ τῷ ΚΛ ἐπιπέδῳ κατὰ τὸ Ξ σημεῖον, καὶ ἐπεζεύχθωσαν αἱ ΕΞ, ΞΖ.],
    [For let $A C$, $B D$, and $A D$ be joined, and let $A D$ meet the plane $K L$ at point $O$, and let $E O$ and $O F$ be joined.],
  )
  #parallel(
    [Καὶ ἐπεὶ δύο ἐπίπεδα παράλληλα τὰ ΚΛ, ΜΝ ὑπὸ ἐπιπέδου τοῦ ΕΒΔΞ τέμνεται, αἱ κοιναὶ αὐτῶν τομαὶ αἱ ΕΞ, ΒΔ παράλληλοί εἰσιν. διὰ τὰ αὐτὰ δὴ ἐπεὶ δύο ἐπίπεδα παράλληλα τὰ ΗΘ, ΚΛ ὑπὸ ἐπιπέδου τοῦ ΑΞΖΓ τέμνεται, αἱ κοιναὶ αὐτῶν τομαὶ αἱ ΑΓ, ΞΖ παράλληλοί εἰσιν. καὶ ἐπεὶ τριγώνου τοῦ ΑΒΔ παρὰ μίαν τῶν πλευρῶν τὴν ΒΔ εὐθεῖα ἦκται ἡ ΕΞ, ἀνάλογον ἄρα ἐστὶν ὡς ἡ ΑΕ πρὸς ΕΒ, οὕτως ἡ ΑΞ πρὸς ΞΔ. πάλιν ἐπεὶ τριγώνου τοῦ ΑΔΓ παρὰ μίαν τῶν πλευρῶν τὴν ΑΓ εὐθεῖα ἦκται ἡ ΞΖ, ἀνάλογόν ἐστιν ὡς ἡ ΑΞ πρὸς ΞΔ, οὕτως ἡ ΓΖ πρὸς ΖΔ. ἐδείχθη δὲ καὶ ὡς ἡ ΑΞ πρὸς ΞΔ, οὕτως ἡ ΑΕ πρὸς ΕΒ· καὶ ὡς ἄρα ἡ ΑΕ πρὸς ΕΒ, οὕτως ἡ ΓΖ πρὸς ΖΔ.],
    [And since two parallel planes $K L$ and $M N$ are cut by the plane $E B D O$, their common sections $E O$ and $B D$ are parallel [Prop.~11.16]. So, for the same (reasons), since two parallel planes $G H$ and $K L$ are cut by the plane $A O F C$, their common sections $A C$ and $O F$ are parallel [Prop.~11.16]. And since the straight-line $E O$ has been drawn parallel to one of the sides $B D$ of triangle $A B D$, thus, proportionally, as $A E$ is to $E B$, so $A O$ (is) to $O D$ [Prop.~6.2]. Again, since the straight-line $O F$ has been drawn parallel to one of the sides $A C$ of triangle $A D C$, proportionally, as $A O$ is to $O D$, so $C F$ (is) to $F D$ [Prop.~6.2]. And it was also shown that as $A O$ (is) to $O D$, so $A E$ (is) to $E B$. And thus as $A E$ (is) to $E B$, so $C F$ (is) to $F D$ [Prop.~5.11].],
  )
  #parallel-image("/Book11/fig17", 3in)
  #parallel(
    [Ἐὰν ἄρα δύο εὐθεῖαι ὑπὸ παραλλήλων ἐπιπέδων τέμνωνται, εἰς τοὺς αὐτοὺς λόγους τμηθήσονται· ὅπερ ἔδει δειξαι.],
    [Thus, if two straight-lines are cut by parallel planes then they will be cut in the same ratios. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop17.lean")
