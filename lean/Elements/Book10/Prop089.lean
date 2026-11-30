import Elements.Book10.Definitions2
import Elements.Book10.Definitions3
import Elements.Book10.Lemmas
import Elements.Book10.Prop052

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- To find a fifth apotome, relative to a rational line `r` laid out: the same
construction as 10.52, the lesser term taken from the greater [Def. 10.III.5]. -/
theorem proposition_89 {r : Length} (hr : Rational ρ r) : ∃ l, FifthApotome ρ r l := by
  obtain ⟨-, x, y, h, -⟩ := proposition_52 hr
  exact (exists_add_eq h.1.2.2.2).imp fun l hl => ⟨x, y, h, hl⟩

end Elements.Book10
