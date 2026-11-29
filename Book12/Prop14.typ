#import "../functions.typ": *

#content-box[
  #parallel-proposition(14)
  #parallel(
    [Οἱ ἐπὶ ἴσων βάσεων ὄντες κῶνοι καὶ κύλινδροι πρὸς αλλήλους εἰσὶν ὡς τὰ ὕψη.],
    [Cones and cylinders which are on equal bases are to one another as their heights.],
  )
  #parallel-image("/Book12/fig14", 1.8in)
  #parallel(
    [Ἔστωσαν γὰρ ἐπὶ ἴσων βάσεων τῶν ΑΒ, ΓΔ κύκλων κύλινδροι οἱ ΕΒ, ΖΔ· λέγω, ὅτι ἐστὶν ὡς ὁ ΕΒ κύλινδρος πρὸς τὸν ΖΔ κύλινδρον, οὕτως ὁ ΗΘ ἄξων πρὸς τὸν ΚΛ ἄξονα.],
    [For let $E B$ and $F D$ be cylinders on equal bases, (namely) the circles $A B$ and $C D$ (respectively). I say that as cylinder $E B$ is to cylinder $F D$, so axis $G H$ (is) to axis $K L$.],
  )
  #parallel(
    [Ἐκβεβλήσθω γὰρ ὁ ΚΛ ἄξων ἐπὶ τὸ Ν σημεῖον, καὶ κείσθω τῷ ΗΘ ἄξονι ἴσος ὁ ΛΝ, καὶ περὶ ἄξονα τὸν ΛΝ κύλινδρος νενοήσθω ὁ ΓΜ. ἐπεὶ οὖν οἱ ΕΒ, ΓΜ κύλινδροι ὑπὸ τὸ αὐτὸ ὕψος εἰσίν, πρὸς ἀλλήλους εἰσὶν ὡς αἱ βάσεις. ἴσαι δέ εἰσίν αἱ βάσεις ἀλλήλαις· ἴσοι ἄρα εἰσὶ καὶ οἱ ΕΒ, ΓΜ κύλινδροι. καὶ ἐπεὶ κύλινδρος ὁ ΖΜ ἐπιπέδῳ τέτμηται τῷ ΓΔ παραλλήλῳ ὄντι τοῖς ἀπεναντίον ἐπιπέδοις, ἔστιν ἄρα ὡς ὁ ΓΜ κύλινδρος πρὸς τὸν ΖΔ κύλινδρον, οὕτως ὁ ΛΝ ἄξων πρὸς τὸν ΚΛ ἄξονα. ἴσος δέ ἐστιν ὁ μὲν ΓΜ κύλινδρος τῷ ΕΒ κυλίνδρῳ, ὁ δὲ ΛΝ ἄξων τῷ ΗΘ ἄξονι· ἔστιν ἄρα ὡς ὁ ΕΒ κύλινδρος πρὸς τὸν ΖΔ κύλινδρον, οὕτως ὁ ΗΘ ἄξων πρὸς τὸν ΚΛ ἄξονα. ὡς δὲ ὁ ΕΒ κύλινδρος πρὸς τὸν ΖΔ κύλινδρον, οὑτως ὁ ΑΒΗ κῶνος πρὸς τὸν ΓΔΚ κῶνον. καὶ ὡς ἄρα ὁ ΗΘ ἄξων πρὸς τὸν ΚΛ ἄξονα, οὕτως ὁ ΑΒΗ κῶνος πρὸς τὸν ΓΔΚ κῶνον καὶ ὁ ΕΒ κύλινδρος πρὸς τὸν ΖΔ κύλινδρον· ὅπερ ἔδει δεῖξαι.],
    [For let the axis $K L$ be produced to point $N$. And let $L N$ be made equal to axis $G H$. And let the cylinder $C M$ be conceived about axis $L N$. Therefore, since cylinders $E B$ and $C M$ have the same height they are to one another as their bases [Prop.~12.11]. And the bases are equal to one another. Thus, cylinders $E B$ and $C M$ are also equal to one another. And since cylinder $F M$ has been cut by the plane $C D$, which is parallel to its opposite planes, thus as cylinder $C M$ is to cylinder $F D$, so axis $L N$ (is) to axis $K L$ [Prop.~12.13]. And cylinder $C M$ is equal to cylinder $E B$, and axis $L N$ to axis $G H$. Thus, as cylinder $E B$ is to cylinder $F D$, so axis $G H$ (is) to axis $K L$. And as cylinder $E B$ (is) to cylinder $F D$, so cone $A B G$ (is) to cone $C D K$ [Prop.~12.10]. Thus, also, as axis $G H$ (is) to axis $K L$, so cone $A B G$ (is) to cone $C D K$, and cylinder $E B$ to cylinder $F D$. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book12/Prop14.lean")
