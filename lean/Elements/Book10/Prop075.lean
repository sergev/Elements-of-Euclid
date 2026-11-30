import Elements.Book10.Lemmas
import Elements.Book10.Model
import Elements.Book10.Prop019
import Elements.Book10.Prop020
import Elements.Book10.Prop036
import Elements.Book10.Prop044
import Elements.Book10.Prop073

namespace Elements.Book10

open Elements.Book5 Elements.Book5.Magnitude

variable {ρ : Length}

/-- The areas `A` and `B` applied to `ρ` with breadths `e` and `k`, `B` taken from `A`
leaving `C`: `C` applied to `ρ` makes `e - k` as breadth. -/
theorem breadth_sub {A B C : Area} {e k : Length} (he : rect ρ e = A) (hk : rect ρ k = B)
    (hC : B + C = A) : k < e ∧ ∃ c, c + k = e ∧ rect ρ c = C := by
  have hke : k < e := rect_lt_rect.mp (by rw [he, hk, ← hC]; exact lt_add _ _)
  obtain ⟨c, hc⟩ := exists_add_eq hke
  refine ⟨hke, c, hc, add_left_cancel (a := B) ?_⟩
  rw [hC, ← hk, ← rect_add, add_comm, hc, he]

/--
If a medial area `T`, incommensurable with a medial area `S`, is taken from it, the
remainder `U` is irrational: applied to a rational line, `S`, `T` make rational breadths
incommensurable with it [Prop. 10.22] and with one another [Props. 6.1, 10.11]; the
remaining breadth is an apotome [Prop. 10.73], and the rectangle contained by a rational
line and an apotome is irrational [Prop. 10.20]. 10.75's and 10.78's argument, the mirror
of `medial_add_medial`.
-/
theorem medial_sub_medial {S T U : Area} (hS : MedialArea ρ S) (hT : MedialArea ρ T)
    (h : ¬ Commensurable S T) (hU : T + U = S) : ¬ RationalArea ρ U := by
  obtain ⟨a, ha⟩ := Area.apply ρ S
  obtain ⟨b, hb⟩ := Area.apply ρ T
  obtain ⟨har, hbr, hab⟩ := medial_breadths hS hT h ha hb
  obtain ⟨-, c, hc, hcU⟩ := breadth_sub ha hb hU
  have h₁ := proposition_73 har hbr hab hc
  rw [← hcU]
  exact fun h' => h₁ (proposition_20 (Rational.self ρ) h' rfl).1

/-- If a medial line `y`, commensurable in square only with the whole `x` and containing a
medial area with it, is taken from the medial `x`, the remainder `l` is irrational: let it
be called a second apotome of a medial (`SecondApotomeOfMedial`). The mirror of 10.38. -/
theorem proposition_75 {l x y : Length} (hx : Medial ρ x) (_hy : Medial ρ y)
    (h : InSquareOnly x y) (hr : MedialArea ρ (rect x y)) (hl : l + y = x) :
    ¬ Rational ρ l := by
  -- the squares are medial, and twice the rectangle, and they are incommensurable: twice
  -- the rectangle taken from the squares leaves the square on `l` [Prop. 2.7], irrational
  have h₁ : MedialArea ρ (sq x + sq y) :=
    hx.squares h.1
  have h₂ := medial_sub_medial h₁ hr.twice h.squares_twice_rect (sq_add_sq_of_sub hl).symm
  exact fun h' => h₂ h'.sq_rational

end Elements.Book10
