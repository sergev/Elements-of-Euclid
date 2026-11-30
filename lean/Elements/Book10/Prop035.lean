import Elements.Book10.Definitions2
import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop011
import Elements.Book10.Prop013
import Elements.Book10.Prop018
import Elements.Book10.Prop021
import Elements.Book10.Prop023
import Elements.Book10.Prop032
import Elements.Book10.Prop033

namespace Elements.Book10

open Elements.Book5

variable {ρ : Length}

/-- To find two lines incommensurable in square, the sum of the squares on them medial,
the rectangle contained by them medial, and incommensurable with the sum of the
squares. -/
theorem proposition_35 : ∃ x y, TwoMedialTerms ρ x y := by
  -- let medial `l`, `a`, commensurable in square only, containing a medial area, be laid
  -- out, the square on `l` exceeding that on `a` by the square on a line incommensurable
  -- with `l` [Prop. 10.32]; and the figure as before
  obtain ⟨l, a, ⟨hl, ha, hla, hr, hal⟩, he⟩ := proposition_32' (ρ := ρ)
  obtain ⟨h, x, y, u, v, hh, hxy, hr', hu, hv, hsq, hrect⟩ := figure_33 hal
  -- `x` is incommensurable in length with `y` [Prop. 10.18], so `u`, `v` in square [Prop.
  -- 10.11]
  have h₁ := figure_33_incomm hu hv ((proposition_18 hal hh hxy hr').mpr he)
  -- the square on `l` is medial, and so the squares on `u`, `v` [Props. 3.31, 1.47]
  have h₂ : MedialArea ρ (sq u + sq v) := hsq ▸ hl
  -- the rectangle contained by `l`, `a` is medial, so that contained by `l`, `h`, double
  -- it, which is that contained by `u`, `v`
  have h₃ : MedialArea ρ (rect u v) :=
    hrect ▸ proposition_23_corollary hr (figure_33_double hh).symm
  -- `l` is incommensurable in length with `a`, and `a` commensurable with `h`: so `l`
  -- with `h` [Prop. 10.13], and the square on `l` with the rectangle contained by `l`,
  -- `h` [Prop. 10.11]; that is, the squares on `u`, `v` with the rectangle contained by
  -- them
  have h₄ : ¬ Commensurable l h :=
    proposition_13 (hh ▸ double_commensurable h)
      (fun h' => hla.2 h'.symm)
      |> fun h' h'' => h' h''.symm
  have h₅ := (proposition_11 (proposition_21_lemma l h).1).2 h₄
  rw [← hsq, hrect] at h₅
  obtain ⟨x, y, h, ⟨h₂, h₃, h₅⟩, hyx⟩ := exists_ordered h₁
    (P := fun S R => MedialArea ρ S ∧ MedialArea ρ R ∧ ¬ Commensurable S R) ⟨h₂, h₃, h₅⟩
  exact ⟨x, y, h, h₂, h₃, h₅, hyx⟩

end Elements.Book10
