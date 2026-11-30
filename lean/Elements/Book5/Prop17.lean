import Elements.Book5.Prop01
import Elements.Book5.Prop02

namespace Elements.Book5

open Magnitude

variable {M N : Type*} [Magnitude M] [Magnitude N]

/--
If composed magnitudes are proportional, `AB : BE :: CD : DF`, then they are also
proportional separated, `AE : EB :: CF : FD`. `AB` is `AE` and `EB`, `CD` is `CF` and
`FD`.
-/
theorem proposition_17 {a b : M} {c d : N} (h : Proportion (a + b) b (c + d) d) :
    Proportion a b c d := by
  -- let `GH`, `HK`, `LM`, `MN` be equal multiples `m` of `AE`, `EB`, `CF`, `FD`, and
  -- `KO`, `NP` other equal multiples `n` of `EB`, `FD`
  -- `GK`, `LN` are equal multiples of `AB`, `CD` [Prop. 5.1], and `HO`, `MP`, added
  -- together, of `EB`, `FD` [Prop. 5.2]; so `GK`, `HO` and `LN`, `MP` exceed together,
  -- are equal together, are less together [Def. 5.5]; take `HK` away from `GK` and `HO`,
  -- and `MN` from `LN` and `MP`
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_⟩
  · simpa only [← proposition_1', ← proposition_2, add_comm (m • a), add_comm (m • c),
      add_lt_add_iff_left] using h.gt m (m + n)
  · simpa only [← proposition_1', ← proposition_2, add_comm (m • a), add_comm (m • c),
      add_right_inj] using h.eq m (m + n)
  · simpa only [← proposition_1', ← proposition_2, add_comm (m • a), add_comm (m • c),
      add_lt_add_iff_left] using h.lt m (m + n)
