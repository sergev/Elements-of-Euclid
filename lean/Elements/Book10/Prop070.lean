import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop012
import Elements.Book10.Prop023
import Elements.Book10.Prop066
import Elements.Book10.Prop067
import Elements.Book10.Prop068

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- The terms of the square root of two medial areas carry over: similarly, the squares
and the rectangle are medial, and the squares incommensurable with the rectangle [Props.
10.23 corr., 10.13]. -/
theorem twoMedialTerms_transfers : Transfers (TwoMedialTerms ρ) :=
  fun ⟨h₁, h₂, h₃, h₄, h₅⟩ hp hx _ => by
    have hs := squares_comm_of_terms hp hx
    have hr := rect_comm_of_terms hp hx
    refine ⟨notInSquare_of_terms hp h₁, proposition_23_corollary h₂ hs.symm,
      proposition_23_corollary h₃ hr.symm, fun h' => h₄ ?_, lt_of_proportion hp h₅⟩
    exact proposition_12 (proposition_12 hs h'.symm) hr

/-- A line commensurable in length with the square root of two medial areas is the square
root of two medial areas. -/
theorem proposition_70 {l l' : Length} (hl : SideTwoMedials ρ l)
    (h : Commensurable l l') :
    SideTwoMedials ρ l' :=
  Transfers.sum twoMedialTerms_transfers h hl

end Elements.Book10
