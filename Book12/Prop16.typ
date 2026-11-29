#import "../functions.typ": *

#content-box[
  #parallel-proposition(16)
  #parallel(
    [Δύο κύκλων περὶ τὸ αὐτὸ κέντρον ὄντων εἰς τὸν μείζονα κύκλον πολύγωνον ἰσόπλευρόν τε καὶ ἀρτιόπλευρον ἐγγράψαι μὴ ψαῦον τοῦ ἐλάσσονος κύκλου.],
    [There being two circles about the same center, to inscribe an equilateral and even-sided polygon in the greater circle, not touching the lesser circle.],
  )
  #parallel-image("/Book12/fig16", 2in)
  #parallel(
    [Ἔστωσαν οἱ δοθέντες δύο κύκλοι οἱ ΑΒΓΔ, ΕΖΗΘ περὶ τὸ αὐτὸ κέντρον τὸ Κ· δεῖ δὴ εἰς τὸν μείζονα κύκλον τὸν ΑΒΓΔ πολύγωνον ἰσόπλευρόν τε καὶ ἀρτιόπλευρον ἐγγράψαι μὴ ψαῦον τοῦ ΕΖΗΘ κύκλου.],
    [Let $A B C D$ and $E F G H$ be the given two circles, about the same center, $K$. So, it is necessary to inscribe an equilateral and even-sided polygon in the greater circle $A B C D$, not touching circle $E F G H$.],
  )
  #parallel(
    [Ἤχθω γὰρ διὰ τοῦ Κ κέντρου εὐθεῖα ἡ ΒΚΔ, καὶ ἀπὸ τοῦ Η σημείου τῇ ΒΔ εὐθείᾳ πρὸς ὀρθὰς ἤχθω ἡ ΗΑ καὶ διήχθω ἐπὶ τὸ Γ· ἡ ΑΓ ἄρα ἐφάπτεται τοῦ ΕΖΗΘ κύκλου. τέμνοντες δὴ τὴν ΒΑΔ περιφέρειαν δίχα καὶ τὴν ἡμίσειαν αὐτῆς δίχα καὶ τοῦτο ἀεὶ ποιοῦντες καταλείψομεν περιφέρειαν ἐλάσσονα τῆς ΑΔ. λελείφθω, καὶ ἔστω ἡ ΛΔ, καὶ ἀπὸ τοῦ Λ ἐπὶ τὴν ΒΔ κάθετος ἤχθω ἡ ΛΜ καὶ διήχθω ἐπὶ τὸ Ν, καὶ ἐπεζεύχθωσαν αἱ ΛΔ, ΔΝ· ἴση ἄρα ἐστὶν ἡ ΛΔ τῇ ΔΝ. καὶ ἐπεὶ παράλληλός ἐστιν ἡ ΛΝ τῇ ΑΓ, ἡ δὲ ΑΓ ἐφάπτεται τοῦ ΕΖΗΘ κύκλου, ἡ ΛΝ ἄρα οὐκ ἐφάπτεται τοῦ ΕΖΗΘ κύκλου· πολλῷ ἄρα αἱ ΛΔ, ΔΝ οὐκ ἐφάπτονται τοῦ ΕΖΗΘ κύκλου. ἐὰν δὴ τῇ ΛΔ εὐθείᾳ ἴσας κατὰ τὸ συνεχὲς ἐναρμόσωμεν εἰς τὸν ΑΒΓΔ κύκλον, ἐγγραφήσεται εἰς τὸν ΑΒΓΔ κύκλον πολύγωνον ἰσόπλευρόν τε καὶ ἀρτιόπλευρον μὴ ψαῦον τοῦ ἐλάσσονος κύκλου τοῦ ΕΖΗΘ· ὅπερ ἔδει ποιῆσαι.],
    [Let the straight-line $B K D$ be drawn through the center $K$. And let $G A$ be drawn, at right-angles to the straight-line $B D$, through point $G$, and let it be drawn through to $C$. Thus, $A C$ touches circle $E F G H$ [Prop.~3.16 corr.]. So, (by) cutting circumference $B A D$ in half, and the half of it in half, and doing this continually, we will (eventually) leave a circumference less than $A D$ [Prop.~10.1]. Let it be left, and let it be $L D$. And let $L M$ be drawn, from $L$, perpendicular to $B D$, and let it be drawn through to $N$. And let $L D$ and $D N$ be joined. Thus, $L D$ is equal to $D N$ [Props.~3.3, 1.4]. And since $L N$ is parallel to $A C$ [Prop.~1.28], and $A C$ touches circle $E F G H$, $L N$ thus does not touch circle $E F G H$. Thus, even more so, $L D$ and $D N$ do not touch circle $E F G H$. And if we continuously insert (straight-lines) equal to straight-line $L D$ into circle $A B C D$ [Prop.~4.1] then an equilateral and even-sided polygon, not touching the lesser circle $E F G H$, will be inscribed in circle $A B C D$.#content-box-note[Note that the chord of the polygon, $L N$, does not touch the inner circle either.] (Which is) the very thing it was required to do.],
  )
]
#lean-proof("/lean/Elements/Book12/Prop16.lean")
