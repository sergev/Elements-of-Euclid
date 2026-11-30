import Elements.Book9.Prop21

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/-- `b` multiplied by `a` is as many numbers equal to `b` as there are units in `a`,
added together (Def. 7.15). -/
theorem mul_eq_sum (b : ℕ) {a : ℕ} (ha : 0 < a) :
    b * a = sum (fun _ : Fin (a - 1 + 1) => b) := by
  rw [sum_const, show a - 1 + 1 = a by omega]

/-- An even number `e` multiplied by any number `k`, or the unit, makes an even number:
`e` taken `k` times [Def. 7.15], even numbers added together [Prop. 9.21]. -/
theorem EvenNumber.mul {e k : ℕ} (he : EvenNumber e) (hk : 0 < k) :
    EvenNumber (e * k) := by
  rw [mul_eq_sum e hk]
  exact proposition_21 fun _ => he

/-- If an odd number `a` multiplying an even number `b` makes some number, the number
made is even. -/
theorem proposition_28 {a b : ℕ} (ha : OddNumber a) (hb : EvenNumber b) :
    EvenNumber (b * a) :=
  hb.mul ha.1

end Elements.Book9
