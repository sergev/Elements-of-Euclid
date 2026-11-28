#import "../functions.typ": *

#content-box[
  #parallel-proposition(39)
  #parallel(
    [Ἐὰν ᾖ δύο πρίσματα ἰσοϋψῆ, καὶ τὸ μὲν ἔχῇ βάσιν παραλληλόγραμμον, τὸ δὲ τρίγωνον, διπλάσιον δὲ ᾖ τὸ παραλληλόγραμμον τοῦ τριγώνου, ἴσα ἔσται τὰ πρίσματα.],
    [If there are two equal height prisms, and one has a parallelogram, and the other a triangle, (as a) base, and the parallelogram is double the triangle, then the prisms will be equal.],
  )
  #parallel-image("/Book11/fig39", 1.2in)
  #parallel(
    [Ἔστω δύο πρίσματα ἰσοϋψῆ τὰ ΑΒΓΔΕΖ, ΗΘΚΛΜΝ, καὶ τὸ μὲν ἐχέτω βάσιν τὸ ΑΖ παραλληλόγραμμον, τὸ δὲ τὸ ΗΘΚ τρίγωνον, διπλάσιον δὲ ἔστω τὸ ΑΖ παραλληλόγραμμον τοῦ ΗΘΚ τριγώνου· λέγω, ὅτι ἴσον ἐστὶ τὸ ΑΒΓΔΕΖ πρίσμα τῷ ΗΘΚΛΜΝ πρίσματι.],
    [Let $A B C D E F$ and $G H K L M N$ be two equal height prisms, and let the former have the parallelogram $A F$, and the latter the triangle $G H K$, as a base. And let parallelogram $A F$ be twice triangle $G H K$. I say that prism $A B C D E F$ is equal to prism $G H K L M N$.],
  )
  #parallel(
    [Συμπεπληρώσθω γὰρ τὰ ΑΞ, ΗΟ στερεά. ἐπεὶ διπλάσιόν ἐστι τὸ ΑΖ παραλληλόγραμμον τοῦ ΗΘΚ τριγώνου, ἔστι δὲ καὶ τὸ ΘΚ παραλληλόγραμμον διπλάσιον τοῦ ΗΘΚ τριγώνου, ἴσον ἄρα ἐστὶ τὸ ΑΖ παραλληλόγραμμον τῷ ΘΚ παραλληλογράμμῳ. τὰ δὲ ἐπὶ ἴσων βάσεων ὄντα στερεὰ παραλληλεπίπεδα καὶ ὑπὸ τὸ αὐτὸ ὕψος ἴσα ἀλλήλοις ἐστίν· ἴσον ἄρα ἐστὶ τὸ ΑΞ στερεὸν τῷ ΗΟ στερεῷ. καί ἐστι τοῦ μὲν ΑΞ στερεοῦ ἥμισυ τὸ ΑΒΓΔΕΖ πρίσμα, τοῦ δὲ ΗΟ στερεοῦ ἥμισυ τὸ ΗΘΚΛΜΝ πρίσμα· ἴσον ἄρα ἐστὶ τὸ ΑΒΓΔΕΖ πρίσμα τῷ ΗΘΚΛΜΝ πρίσματι.],
    [For let the solids $A O$ and $G P$ be completed. Since parallelogram $A F$ is double triangle $G H K$, and parallelogram $H K$ is also double triangle $G H K$ [Prop.~1.34], parallelogram $A F$ is thus equal to parallelogram $H K$. And parallelepiped solids which are on equal bases, and (have) the same height, are equal to one another [Prop.~11.31]. Thus, solid $A O$ is equal to solid $G P$. And prism $A B C D E F$ is half of solid $A O$, and prism $G H K L M N$ half of solid $G P$ [Prop.~11.28]. Prism $A B C D E F$ is thus equal to prism $G H K L M N$.],
  )
  #parallel(
    [Ἐὰν ἄρα ᾖ δύο πρίσματα ἰσοϋψῆ, καὶ τὸ μὲν ἔχῇ βάσιν παραλληλόγραμμον, τὸ δὲ τρίγωνον, διπλάσιον δὲ ᾖ τὸ παραλληλόγραμμον τοῦ τριγώνου, ἴσα ἔστὶ τὰ πρίσματα· ὅπερ ἔδει δεῖξαι.],
    [Thus, if there are two equal height prisms, and one has a parallelogram, and the other a triangle, (as a) base, and the parallelogram is double the triangle, then the prisms are equal. (Which is) the very thing it was required to show.],
  )
]
#lean-proof("/lean/Elements/Book11/Prop39.lean")
