import Elements.Book10.Definitions2
import Elements.Book10.Definitions3
import Elements.Book10.Lemmas
import Elements.Book10.Prop049

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- To find a second apotome, relative to a rational line `r` laid out: the same
construction as 10.49, the lesser term taken from the greater [Def. 10.III.2]. -/
theorem proposition_86 {r : Length} (hr : Rational ρ r) : ∃ l, SecondApotome ρ r l := by
  obtain ⟨-, x, y, h, -⟩ := proposition_49 hr
  exact (exists_add_eq h.1.2.2.2).imp fun l hl => ⟨x, y, h, hl⟩

end Elements.Book10
