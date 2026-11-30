import Elements.Book5.Prop02

namespace Elements.Book5

open Magnitude

variable {M N : Type*} [Magnitude M] [Magnitude N]

/--
If two magnitudes `AB`, `CD` are equal multiples `m • e`, `m • f` of two magnitudes `E`,
`F`, and `AG`, `CH`, taken away, are equal multiples `n • e`, `n • f` of them, then the
remainders `GB`, `HD` are either equal to `E`, `F`, or equal multiples of them.
-/
theorem proposition_6 {m n : ℕ+} {a b e : M} {c d f : N}
    (h₁ : a + b = m • e) (h₂ : c + d = m • f) (h₃ : a = n • e) (h₄ : c = n • f) :
    (b = e ∧ d = f) ∨ ∃ k : ℕ+, b = k • e ∧ d = k • f := by
  -- Missed by Euclid: `GB` is equal to `E`, or a multiple `k • e` of it
  have hnm : n < m := lt_of_mult_lt_mult_left (h₃ ▸ h₁ ▸ lt_add a b)
  obtain ⟨k, rfl⟩ : ∃ k, n + k = m := ⟨m - n, PNat.add_sub_of_lt hnm⟩
  have hb : b = k • e := by
    rw [← proposition_2, h₃] at h₁
    exact add_left_cancel h₁
  -- if `GB` is `k • e`, then `HD` is `k • f`: let `CK` be made equal to `k • f`; `KH` is
  -- the same multiple of `F` as `AB` of `E` [Prop. 5.2], so equal to `CD`; take `CH`
  -- away from both
  have hd : d = k • f := by
    rw [← proposition_2, h₄] at h₂
    exact add_left_cancel h₂
  -- `GB` equal to `E`, first, or a multiple of it
  rcases eq_or_ne k 1 with rfl | _
  · exact .inl ⟨hb, hd⟩
  · exact .inr ⟨k, hb, hd⟩
