#import "../functions.typ": *

#content-box[
  #parallel-proposition(5)
  #parallel(
    [Ἐὰν εὐθεῖα γραμμὴ ἄκρον καὶ μέσον λόγον τμηθῇ, καὶ προστεθῇ αὐτῇ ἴση τῷ μείζονι τμήματι, ἡ ὅλη εὐθεῖα ἄκρον καὶ μέσον λόγον τέτμηται, καὶ τὸ μεῖζον τμῆμά ἐστιν ἡ ἐξ ἀρχῆς εὐθεῖα.],
    [If a straight-line is cut in extreme and mean ratio, and a (straight-line) equal to the greater piece is added to it, then the whole straight-line has been cut in extreme and mean ratio, and the original straight-line is the greater piece.],
  )
  #parallel-image("/Book13/fig05", 2in)
  #parallel(
    [Εὐθεῖα γὰρ γραμμὴ ἡ ΑΒ ἄκρον καὶ μέσον λόγον τετμήσθω κατὰ τὸ Γ σημεῖον, καὶ ἔστω μεῖζον τμῆμα ἡ ΑΓ, καὶ τῇ ΑΓ ἴση [κείσθω] ἡ ΑΔ. λέγω, ὅτι ἡ ΔΒ εὐθεῖα ἄκρον καὶ μέσον λόγον τέτμηται κατὰ τὸ Α, καὶ τὸ μεῖζον τμῆμά ἐστιν ἡ ἐξ ἀρχῆς εὐθεῖα ἡ ΑΒ.],
    [For let the straight-line $A B$ be cut in extreme and mean ratio at point $C$. And let $A C$ be the greater piece. And let $A D$ be [made] equal to $A C$. I say that the straight-line $D B$ has been cut in extreme and mean ratio at $A$, and that the original straight-line $A B$ is the greater piece.],
  )
  #parallel(
    [Ἀναγεγράφθω γὰρ ἀπὸ τῆς ΑΒ τετράγωνον τὸ ΑΕ, καὶ καταγεγράφθω τὸ σχῆμα. ἐπεὶ ἡ ΑΒ ἄκρον καὶ μέσον λόγον τέτμηται κατὰ τὸ Γ, τὸ ἄρα ὑπὸ ΑΒΓ ἴσον ἐστὶ τῷ ἀπὸ ΑΓ. καί ἐστι τὸ μὲν ὑπὸ ΑΒΓ τὸ ΓΕ, τὸ δὲ ἀπὸ τῆς ΑΓ τὸ ΓΘ· ἴσον ἄρα τὸ ΓΕ τῷ ΘΓ. ἀλλὰ τῷ μὲν ΓΕ ἴσον ἐστὶ τὸ ΘΕ, τῷ δὲ ΘΓ ἴσον τὸ ΔΘ· καὶ τὸ ΔΘ ἄρα ἴσον ἐστὶ τῷ ΘΕ [κοινὸν προσκείσθω τὸ ΘΒ]. ὅλον ἄρα τὸ ΔΚ ὅλῳ τῷ ΑΕ ἐστιν ἴσον. καί ἐστι τὸ μὲν ΔΚ τὸ ὑπὸ τῶν ΒΔ, ΔΑ· ἴση γὰρ ἡ ΑΔ τῇ ΔΛ· τὸ δὲ ΑΕ τὸ ἀπὸ τῆς ΑΒ· τὸ ἄρα ὑπὸ τῶν ΒΔΑ ἴσον ἐστὶ τῷ ἀπὸ τῆς ΑΒ. ἔστιν ἄρα ὡς ἡ ΔΒ πρὸς τὴν ΒΑ, οὕτως ἡ ΒΑ πρὸς τὴν ΑΔ. μείζων δὲ ἡ ΔΒ τῆς ΒΑ· μείζων ἄρα καὶ ἡ ΒΑ τῆς ΑΔ.],
    [For let the square $A E$ be described on $A B$, and let the (remainder of the) figure be drawn. And since $A B$ has been cut in extreme and mean ratio at $C$, the (rectangle contained) by $A B C$ is thus equal to the (square) on $A C$ [Def.~6.3, Prop.~6.17]. And $C E$ is the (rectangle contained) by $A B C$, and $C H$ the (square) on $A C$. But, $H E$ is equal to $C E$ [Prop.~1.43], and $D H$ equal to $H C$. Thus, $D H$ is also equal to $H E$. [Let $H B$ be added to both.] Thus, the whole of $D K$ is equal to the whole of $A E$. And $D K$ is the (rectangle contained) by $B D$ and $D A$. For $A D$ (is) equal to $D L$. And $A E$ (is) the (square) on $A B$. Thus, the (rectangle contained) by $B D A$ is equal to the (square) on $A B$. Thus, as $D B$ (is) to $B A$, so $B A$ (is) to $A D$ [Prop.~6.17]. And $D B$ (is) greater than $B A$. Thus, $B A$ (is) also greater than $A D$ [Prop.~5.14].],
  )
  #parallel(
    [Ἡ ἄρα ΔΒ ἄκρον καὶ μέσον λόγον τέτμηται κατὰ τὸ Α, καὶ τὸ μεῖζον τμῆμά ἐστιν ἡ ΑΒ· ὅπερ ἔδει δεῖξαι.],
    [Thus, $D B$ has been cut in extreme and mean ratio at $A$, and the greater piece is $A B$. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book13/Prop05.lean")
