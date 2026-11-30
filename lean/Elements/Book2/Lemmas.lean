import SystemE
import Elements.Book1.Prop03
import Elements.Book1.Prop05
import Elements.Book1.Prop06
import Elements.Book1.Prop11
import Elements.Book1.Prop29
import Elements.Book1.Prop30
import Elements.Book1.Prop31
import Elements.Book1.Prop34
import Elements.Book1.Prop43

/-
Constructions Euclid repeats in Book 2. Def. 2.1 (the rectangle contained by two
straight-lines) is the product of their lengths, see `Elements/Book2.lean`; Def. 2.2
(the gnomon) is written out as a sum of triangle areas where it is used.
-/

namespace Elements.Book2

open Elements.Book1

/--
A rectangle on `ab` with height `a₁a₂`, on the side of `ab` away from `x`, and its area (Def. 2.1):
Prop. 1.46 with the side cut off equal to `a₁a₂` instead of `ab`.
Euclid draws it this way in Props. 2.1–2.3 ([Props. 1.11, 1.3, 1.31]).
-/
theorem rectangle_on : ∀ (a b x a₁ a₂ : Point) (AB : Line),
  ¬(x.onLine AB) ∧ distinctPointsOnLine a b AB ∧ a₁ ≠ a₂ →
  ∃ (d e : Point) (DE AD BE : Line), d.opposingSides x AB ∧ formParallelogram d e a b DE AB AD BE ∧
  |(d─e)| = |(a─b)| ∧ |(a─d)| = |(a₁─a₂)| ∧ |(b─e)| = |(a₁─a₂)| ∧
  (∠ b:a:d : ℝ) = ∟ ∧ (∠ a:d:e : ℝ) = ∟ ∧ (∠ a:b:e : ℝ) = ∟ ∧ (∠ b:e:d : ℝ) = ∟ ∧
  ▱ d:e:a:b = |(a─b)| * |(a₁─a₂)| :=
by
  euclid_intros
  euclid_apply (line_from_points a₁ a₂) as A₁₂
  euclid_apply (proposition_11_end_opposite a b x AB) as c'
  euclid_apply (line_from_points a c') as AC
  euclid_apply (extend_point_longer AC a c' (a₁─a₂)) as c
  euclid_apply (proposition_3 a c a₁ a₂ AC A₁₂) as d
  euclid_apply (proposition_31 d a b AB) as DE
  euclid_apply (proposition_31 b a d AC) as BE
  euclid_apply (intersection_lines DE BE) as e
  euclid_apply (proposition_34' d e a b DE AB AC BE)
  euclid_apply (equal_angles a c' d b b AC AB)
  euclid_apply (proposition_29_interior e b d a DE AB AC)
  have hde : |(d─e)| = |(a─b)| := by euclid_finish
  have hda : |(d─a)| = |(a₁─a₂)| := by euclid_finish
  have harea := (rectangle_area d e a b DE AB AC BE (by euclid_finish)).1
  rw [hde, hda] at harea
  use d, e, DE, AC, BE
  euclid_finish

/--
`rectangle_on` without a side: Prop. 1.46 with the side cut off equal to `a₁a₂`.
-/
theorem rectangle_on' : ∀ (a b a₁ a₂ : Point) (AB : Line),
  distinctPointsOnLine a b AB ∧ a₁ ≠ a₂ →
  ∃ (d e : Point) (DE AD BE : Line), formParallelogram d e a b DE AB AD BE ∧
  |(d─e)| = |(a─b)| ∧ |(a─d)| = |(a₁─a₂)| ∧ |(b─e)| = |(a₁─a₂)| ∧
  (∠ b:a:d : ℝ) = ∟ ∧ (∠ a:d:e : ℝ) = ∟ ∧ (∠ a:b:e : ℝ) = ∟ ∧ (∠ b:e:d : ℝ) = ∟ ∧
  ▱ d:e:a:b = |(a─b)| * |(a₁─a₂)| :=
by
  euclid_intros
  euclid_apply (Elements.Book1.proposition_1 a b AB) as x
  euclid_apply (rectangle_on a b x a₁ a₂ AB) as (d, e, DE, AD, BE)
  use d, e, DE, AD, BE

/-- What `rectangle_cut` gives: the two rectangles, their sides and areas. -/
@[simp]
abbrev RectangleCut (a b c d e f : Point) (DE AB AD BE CF : Line) : Prop :=
  between d f e ∧ formParallelogram d f a c DE AB AD CF ∧ formParallelogram f e c b DE AB CF BE ∧
  (∠ a:c:f : ℝ) = ∟ ∧ (∠ b:c:f : ℝ) = ∟ ∧
  |(c─f)| = |(a─d)| ∧ |(d─f)| = |(a─c)| ∧ |(f─e)| = |(c─b)| ∧
  ▱ d:e:a:b = |(a─b)| * |(a─d)| ∧ ▱ d:f:a:c = |(a─c)| * |(a─d)| ∧ ▱ f:e:c:b = |(c─b)| * |(a─d)| ∧
  ▱ d:e:a:b = ▱ d:f:a:c + ▱ f:e:c:b

/-- The areas in the figure of Prop. 2.4: the two squares, the complements, and their sums. -/
@[simp]
abbrev SquareAreas (a b c d e f g h k : Point) : Prop :=
  ▱ d:e:a:b = |(a─b)| * |(a─b)| ∧ ▱ d:f:h:g = |(a─c)| * |(a─c)| ∧
  ▱ g:k:c:b = |(c─b)| * |(c─b)| ∧ ▱ h:g:a:c = |(a─c)| * |(c─b)| ∧
  ▱ k:g:e:f = |(a─c)| * |(c─b)| ∧ ▱ h:k:a:b = |(a─b)| * |(b─c)| ∧
  ▱ d:e:a:b = ▱ d:f:h:g + ▱ g:k:c:b + ▱ h:g:a:c + ▱ k:g:e:f ∧
  ▱ h:k:a:b = ▱ h:g:a:c + ▱ g:k:c:b ∧ ▱ f:e:c:b = ▱ g:k:c:b + ▱ k:g:e:f

/-- What `square_cut` gives: the four figures, their sides and areas. -/
@[simp]
abbrev SquareCut (a b c d e f g h k : Point) (DE AB AD BE CF HK : Line) : Prop :=
  between d f e ∧ between a h d ∧ between b k e ∧ between c g f ∧ between h g k ∧ between b g d ∧
  formParallelogram h g a c HK AB AD CF ∧ formParallelogram g k c b HK AB CF BE ∧
  formParallelogram d f h g DE HK AD CF ∧ formParallelogram f e g k DE HK CF BE ∧
  (∠ c:a:h : ℝ) = ∟ ∧ (∠ b:c:g : ℝ) = ∟ ∧ (∠ g:h:d : ℝ) = ∟ ∧ (∠ k:g:f : ℝ) = ∟ ∧
  |(c─g)| = |(c─b)| ∧ |(g─k)| = |(c─b)| ∧ |(a─h)| = |(c─b)| ∧ |(b─k)| = |(c─b)| ∧
  |(h─g)| = |(a─c)| ∧ |(g─f)| = |(a─c)| ∧ |(h─d)| = |(a─c)| ∧ |(k─e)| = |(a─c)| ∧
SquareAreas a b c d e f g h k

/--
A rectangle `DEAB` cut by a line `CF` parallel to its side `AD`: two rectangles on `AC`, `CB`
of its height, making it up ([Props. 1.30, 1.29, 1.34]).
-/
theorem rectangle_cut' : ∀ (a b c d e f : Point) (DE AB AD BE CF : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ between a c b ∧
  c.onLine CF ∧ f.onLine CF ∧ f.onLine DE ∧ ¬(CF.intersectsLine AD) →
  RectangleCut a b c d e f DE AB AD BE CF :=
by
  euclid_intros
  -- Missed by Euclid: the parallels to AD are parallel to one another.
  euclid_apply (proposition_30 CF BE AD)
  euclid_apply (proposition_34' d e a b DE AB AD BE)
  euclid_apply (rectangle_area d e a b DE AB AD BE)
  euclid_apply (proposition_29_interior d f a c AD CF AB)
  euclid_apply (proposition_34' d f a c DE AB AD CF)
  euclid_apply (proposition_34' f e c b DE AB CF BE)
  euclid_apply (rectangle_area d f a c DE AB AD CF)
  euclid_apply (rectangle_area f e c b DE AB CF BE)
  euclid_apply (sum_parallelograms_area d e a b f c DE AB AD BE)
  euclid_finish

/--
`rectangle_cut'` with the parallel drawn through `c` [Prop. 1.31].
-/
theorem rectangle_cut : ∀ (a b c d e : Point) (DE AB AD BE : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ between a c b →
  ∃ (f : Point) (CF : Line), RectangleCut a b c d e f DE AB AD BE CF :=
by
  euclid_intros
  euclid_apply (proposition_31 c a d AD) as CF
  euclid_apply (intersection_lines CF DE) as f
  euclid_apply (rectangle_cut' a b c d e f DE AB AD BE CF)
  use f, CF

/--
A rectangle `DEAB` with its base produced to `c`: the parallel through `c` to its side
[Prop. 1.31] makes the rectangle on `BC` of its height, and with it the rectangle on `AC`.
-/
theorem rectangle_extend : ∀ (a b c d e : Point) (DE AB AD BE : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ between a b c →
  ∃ (f : Point) (CF : Line), between d e f ∧
  formParallelogram d f a c DE AB AD CF ∧ formParallelogram e f b c DE AB BE CF ∧
  (∠ c:b:e : ℝ) = ∟ ∧ (∠ b:c:f : ℝ) = ∟ ∧
  |(b─e)| = |(a─d)| ∧ |(c─f)| = |(a─d)| ∧ |(d─e)| = |(a─b)| ∧ |(e─f)| = |(b─c)| ∧
  ▱ d:f:a:c = |(a─c)| * |(a─d)| ∧ ▱ d:e:a:b = |(a─b)| * |(a─d)| ∧ ▱ e:f:b:c = |(b─c)| * |(a─d)| ∧
  ▱ d:f:a:c = ▱ d:e:a:b + ▱ e:f:b:c :=
by
  euclid_intros
  euclid_apply (proposition_31 c a d AD) as CF
  euclid_apply (intersection_lines CF DE) as f
  euclid_apply (rectangle_cut' a c b d f e DE AB AD CF BE)
  euclid_apply (proposition_29_interior e f b c BE CF AB)
  euclid_apply (proposition_34' e f b c DE AB BE CF)
  use f, CF
  euclid_finish

/--
The figure of Props. 2.4–2.8: the square `ADEB` with its diagonal `BD`, cut by `CF` parallel
to `AD` and by `HK` parallel to `AB`, the two meeting on the diagonal at `G`.
The figures about the diagonal are the squares on `AC` and `CB` ([Props. 1.29, 1.5, 1.6, 1.34]),
the complements are equal [Prop. 1.43] and each is the rectangle on `AC`, `CB`.
-/
theorem square_cut' : ∀ (a b c d e f g h k : Point) (DE AB AD BE BD CF HK : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ |(a─d)| = |(a─b)| ∧
  distinctPointsOnLine b d BD ∧ between a c b ∧
  c.onLine CF ∧ g.onLine CF ∧ f.onLine CF ∧ g.onLine BD ∧ f.onLine DE ∧ ¬(CF.intersectsLine AD) ∧
  h.onLine HK ∧ g.onLine HK ∧ k.onLine HK ∧ h.onLine AD ∧ k.onLine BE ∧ ¬(HK.intersectsLine AB) →
  SquareCut a b c d e f g h k DE AB AD BE CF HK :=
by
  euclid_intros
  -- AF, CE
  euclid_apply (rectangle_cut' a b c d e f DE AB AD BE CF)
  -- CG = CB
  euclid_apply (proposition_29_exterior c a b g d CF AD BD)
  euclid_apply (proposition_5' a d b AD BD AB)
  euclid_apply (proposition_6 c g b CF BD AB)
  -- AG, HF and CK, GE
  euclid_apply (rectangle_cut' a d h c f g CF AD AB DE HK)
  euclid_apply (rectangle_cut' c f g b e k BE CF AB DE HK)
  -- the complements AG, GE
  euclid_apply (proposition_43 b e d a k h f c g AB DE BE AD BD HK CF)
  -- AK
  euclid_apply (rectangle_area h k a b HK AB AD BE)
  euclid_apply (sum_parallelograms_area h k a b g c HK AB AD BE)
  euclid_assert |(h─d)| = |(a─c)|
  euclid_finish

/--
`square_cut'` with the parallels drawn [Prop. 1.31]: Euclid's construction in Prop. 2.4.
-/
theorem square_cut : ∀ (a b c d e : Point) (DE AB AD BE BD : Line),
  formParallelogram d e a b DE AB AD BE ∧ (∠ b:a:d : ℝ) = ∟ ∧ |(a─d)| = |(a─b)| ∧
  distinctPointsOnLine b d BD ∧ between a c b →
  ∃ (f g h k : Point) (CF HK : Line),
  SquareCut a b c d e f g h k DE AB AD BE CF HK :=
by
  euclid_intros
  euclid_apply (proposition_31 c a d AD) as CF
  euclid_apply (intersection_lines CF BD) as g
  euclid_apply (intersection_lines CF DE) as f
  euclid_apply (proposition_31 g a b AB) as HK
  euclid_apply (intersection_lines HK AD) as h
  euclid_apply (intersection_lines HK BE) as k
  euclid_apply (square_cut' a b c d e f g h k DE AB AD BE BD CF HK)
  use f, g, h, k, CF, HK

/--
Parallels keep order: three parallel lines meeting one line at `x₁, x₂, x₃` in that order
meet any other line in the same order. Euclid reads this off his figures.
-/
theorem parallel_between : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Point) (L₁ L₂ L₃ T : Line),
  x₁.onLine L₁ ∧ y₁.onLine L₁ ∧ x₂.onLine L₂ ∧ y₂.onLine L₂ ∧ x₃.onLine L₃ ∧ y₃.onLine L₃ ∧
  y₁.onLine T ∧ y₂.onLine T ∧ y₃.onLine T ∧ between x₁ x₂ x₃ ∧
  L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ ¬(L₁.intersectsLine L₂) ∧ ¬(L₂.intersectsLine L₃) ∧ ¬(L₁.intersectsLine L₃) →
  between y₁ y₂ y₃ :=
by
  euclid_intros
  euclid_assert x₁.opposingSides x₃ L₂
  euclid_assert y₁.sameSide x₁ L₂
  euclid_assert y₃.sameSide x₃ L₂
  euclid_assert y₁.opposingSides y₃ L₂
  euclid_finish

end Elements.Book2
