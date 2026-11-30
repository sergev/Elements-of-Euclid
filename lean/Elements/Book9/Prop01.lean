import Elements.Book8.Prop08
import Elements.Book8.Prop18
import Elements.Book8.Prop22
import Elements.Book9.Lemmas

namespace Elements.Book9

open Elements.Book7 Elements.Book8

/--
If two similar plane numbers multiply one another, the number made is square. The similar
plane numbers are taken as Book 8 takes them (8.18): `c * d` and `e * f` with
`c ∶ d ∷ e ∶ f`; the first is a number, greater than the unit.
-/
theorem proposition_1 {c d e f : ℕ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hA : 1 < c * d) (h : c ∶ d ∷ e ∶ f) : SquareNumber (e * f * (c * d)) := by
  have hA0 : 0 < c * d := by omega
  have hB : 0 < e * f := Nat.mul_pos he hf
  -- let `a` multiplying itself make `d'`: as `a` is to `b`, so `d'` is to `c'`
  -- [Prop. 7.17]
  have h17 := Elements.Book7.proposition_17 hA0 hA0 hB
  -- one number falls between `a` and `b` [Prop. 8.18], so between `d'` and `c'`
  -- [Prop. 8.8]
  obtain ⟨-, -, x, hx, hmean⟩ := (Elements.Book8.proposition_8 (Nat.mul_pos hA0 hA0)
    (Nat.mul_pos hB hA0) (Elements.Book8.proposition_18 hc hd he hf h).1 h17).one
  -- and `d'` is square, so `c'` is square [Prop. 8.22]
  exact Elements.Book8.proposition_22 hx (one_lt_mul hA hB) hmean ⟨c * d, hA, rfl⟩

end Elements.Book9
