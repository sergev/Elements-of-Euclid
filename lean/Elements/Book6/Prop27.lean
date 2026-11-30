import SystemE
import Elements.Book1.Prop30
import Elements.Book1.Prop43
import Elements.Book6.Prop26

namespace Elements.Book6

open Elements.Book5 Magnitude

/-- Parallelograms `lpac`, `phcb` on equal bases `ac`, `cb` of `AB`, between the same
parallels, are equal [Prop. 6.1, Def. 5.5]. -/
theorem proposition_27_equal : ∀ (a b c l p h : Point) (LH AB AG CD BE : Line),
  formParallelogram l p a c LH AB AG CD ∧ formParallelogram p h c b LH AB CD BE ∧
  between a c b ∧ |(a─c)| = |(c─b)| → ▱ l:p:a:c = ▱ p:h:c:b :=
by
  euclid_intros
  obtain ⟨hac, hcb, h₁, h₂, hp⟩ := proposition_1' p a c b l h LH AB AG CD BE
    (by euclid_finish)
  have := Proportional.eq_of_eq ⟨hac, hcb, h₁, h₂, hp⟩ ‹_›
  rw [size_quadrilateral, size_quadrilateral] at this
  euclid_apply (parallelogram_area p h c b LH AB CD BE)
  area_linarith

/--
Of the parallelograms applied to a straight line `ab` and falling short by parallelograms
similar, and similarly laid down, to the one on half of it, the greatest is the one on
the half. `c` halves `ab`; `adbe`... the parallelogram `gdac` on `ac` falls short by
`dcbe` on `cb`; `lfak` on `ak` falls short by `fkbh`, similar to `dcbe`. Euclid's figure:
the deficit `fkbh` is less than `dcbe`, `k` between `c` and `b`.
-/
theorem proposition_27 : ∀ (a b c d e f g h k l : Point) (AB DE AG CD BE KM LH : Line),
  between a c b ∧ |(a─c)| = |(c─b)| ∧
  formParallelogram d e c b DE AB CD BE ∧ formParallelogram g d a c DE AB AG CD ∧
  formParallelogram f h k b LH AB KM BE ∧ formParallelogram l f a k LH AB AG KM ∧
  between c k b ∧ f.sameSide d AB ∧ similarQuadrilaterals b c d e b k f h →
  ▱ l:f:a:k < ▱ g:d:a:c :=
by
  euclid_intros
  -- `BK` is less than `BC`, so `BH` than `BE` [Prop. 5.14]
  have hbh : |(h─b)| < |(e─b)| := ‹(e─b) ∶ (b─c) ∷ (h─b) ∶ (b─k)›.lt_first
    (show |(b─k)| < |(b─c)| by euclid_finish)
  euclid_apply (ray_between b h e BE)
  -- `DB`, `FB` are similar: they are about the same diagonal [Prop. 6.26]
  have : formParallelogram b k h f AB LH BE KM := by euclid_finish
  have hf := proposition_26 b c d e k f h AB DE BE CD KM LH ⟨by euclid_finish,
    this, by euclid_finish, by euclid_finish, by euclid_finish, ‹_›, ‹_›, ‹_›,
    ‹_›⟩
  euclid_apply (line_from_points d b) as DB
  euclid_apply (intersection_lines LH CD) as p
  euclid_apply (intersection_lines KM DE) as m
  euclid_apply (between_points m f k KM)
  have : between m f k := by
    rcases ‹between m f k ∨ between f m k ∨ between m k f› with x | x | x
    · exact x
    · have : f.sameSide k DE := by euclid_finish
      exact absurd this (pasch_3 f m k DE ⟨x, ‹m.onLine DE›⟩)
    · have : m.sameSide f AB := by euclid_finish
      exact absurd this (pasch_3 m k f AB ⟨x, ‹k.onLine AB›⟩)
  euclid_assert between d m e
  euclid_assert between l p f
  euclid_apply (Elements.Book1.proposition_30 DE LH AB)
  euclid_apply (Elements.Book1.proposition_30 CD KM BE)
  -- the complement `CF` is equal to `FE` [Prop. 1.43]
  euclid_apply (Elements.Book1.proposition_43 d c b e p h k m f DE AB CD BE DB LH KM)
  -- `CH`, `KE` are `CF`, `FB` and `FB`, `FE`; `AF` is `CG` and `CF`; `DB` is `DF`, `FE`,
  -- `CF`, `FB`
  euclid_apply (sum_parallelograms_area p h c b f k LH AB CD BE)
  euclid_apply (sum_parallelograms_area l f a k p c LH AB AG KM)
  euclid_apply (sum_parallelograms_area d e c b m k DE AB CD BE)
  euclid_apply (sum_parallelograms_area d c m k p f CD KM DE AB)
  euclid_apply (sum_parallelograms_area m k e b f h KM BE DE AB)
  -- `CG` is equal to `CH`, `AC` being equal to `CB` [Prop. 6.1]; `AD` to `DB`
  euclid_apply (proposition_27_equal a b c l p h LH AB AG CD BE)
  euclid_apply (proposition_27_equal a b c g d e DE AB AG CD BE)
  -- so `AF` is the gnomon, less than `DB` by `DF`, and `AD` is greater than `AF`
  have : 0 < ▱ d:m:p:f := Area.parallelogram_pos d m p f DE LH CD KM (by euclid_finish)
  area_linarith

end Elements.Book6
