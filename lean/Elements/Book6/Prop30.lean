import SystemE
import Elements.Book1.Prop10
import Elements.Book1.Prop14
import Elements.Book1.Prop46
import Elements.Book6.Prop14
import Elements.Book6.Prop29

namespace Elements.Book6

open Elements.Book5 Magnitude

/--
The figure of Prop. 6.30: the square `BC` (`abhc`) on `AB` [Prop. 1.46], and the
parallelogram `CD` (`cpox`) applied to its side `CA`, equal to `BC` and overshooting by
`AD` (`qopa`) similar to `BC` [Prop. 6.29], so a square: it is on `AB`, away from `c`.
-/
theorem proposition_30_figure : ∀ (a b : Point) (AB : Line),
  distinctPointsOnLine a b AB →
  ∃ (c h p o x q : Point) (CH CA BH NO MO : Line),
  formParallelogram c h a b CH AB CA BH ∧ |(c─a)| = |(a─b)| ∧ ∠ b:a:c = ∟ ∧
  formParallelogram x o c p NO CA CH MO ∧ formParallelogram q o a p NO CA AB MO ∧
  between c a p ∧ o.opposingSides c AB ∧ q.sameSide b CA ∧ |(a─q)| = |(q─o)| ∧
  ▱ x:o:c:p = ▱ c:h:a:b :=
by
  euclid_intros
  euclid_apply (Elements.Book1.proposition_46 a b AB) as (c, h, CH, CA, BH)
  euclid_apply (line_from_points a h) as AH
  -- the figure on the half `MA`, away from `b`
  euclid_apply (Elements.Book1.proposition_10 c a CA) as m
  euclid_apply (extend_point AB b a) as y
  obtain ⟨g, h', AH', HG, GM, hq, hy, hs⟩ := proposition_18_side m a c a b h y CA CA AB BH
    CH (by euclid_finish)
  euclid_apply (Elements.Book1.proposition_14 c a b h' CA AB AH')
  obtain ⟨p, o, x, q, NO, AX, MO, hp, hx, hq', ho, hs', harea⟩ :=
    proposition_29 c a m g h' b a c h c a b h CA AH' HG GM AB AH BH CA CH CA AB BH CH
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish, ‹_›, ‹_›, by euclid_finish, by euclid_finish,
      ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›⟩⟩
  -- `AD` is a square, as `BC` is
  have hao : |(a─q)| = |(q─o)| := hs'.2.1.eq_of_eq (by size_eq)
  euclid_apply (Elements.Book1.proposition_30 AX AB MO)
  euclid_apply (parallel_line_unique c AB AX CH)
  euclid_assert q.sameSide b CA
  refine ⟨c, h, p, o, x, q, CH, CA, BH, NO, MO, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, ‹_›, by euclid_finish, ‹_›, hao,
    by euclid_finish⟩

/--
To cut a given finite straight line `ab` in extreme and mean ratio (Def. 6.2), at `e`,
`ae` the greater piece. Euclid applies to `CA`, a side of the square on `AB`, a
parallelogram equal to the square, overshooting by a square [Props. 1.46, 6.29], and
argues with Prop. 6.14.
-/
theorem proposition_30 : ∀ (a b : Point) (AB : Line),
  distinctPointsOnLine a b AB → ∃ e : Point, extremeMeanRatio a b e ∧ |(e─b)| < |(a─e)| :=
by
  euclid_intros
  euclid_apply (proposition_30_figure a b AB) as (c, h, p, o, x, q, CH, CA, BH, NO, MO)
  euclid_apply (parallelogram_area c h a b CH AB CA BH)
  have hd : 0 < ▱ q:o:a:p
 := Area.parallelogram_pos q o a p NO CA AB MO (by euclid_finish)
  -- `E` is between `A` and `B`: else `CD` would not be less than the square
  have hqb : between a q b := by
    by_cases q = b
    · exfalso
      subst ‹q = b›
      euclid_assert x = h
      subst ‹x = h›
      euclid_apply (sum_parallelograms_area x o c p q a NO CA CH MO)
      area_linarith
    · euclid_apply (between_points a q b AB)
      rcases ‹between a q b ∨ between q a b ∨ between a b q› with e | e | e
      · exact e
      · euclid_finish
      · exfalso
        euclid_apply (Elements.Book1.proposition_30 NO BH CA)
        euclid_apply (sum_parallelograms_area x o c p q a NO CA CH MO)
        euclid_apply (sum_parallelograms_area c x a q h b CH AB CA NO)
        euclid_apply (parallelogram_area x q c a NO CA CH AB)
        have := Area.parallelogram_pos h x b q CH AB BH NO (by euclid_finish)
        area_linarith
  -- `BC` is equal to `CD`; take `CE` from both: `BF` is equal to `AD`
  euclid_apply (Elements.Book1.proposition_30 NO BH CA)
  euclid_apply (sum_parallelograms_area x o c p q a NO CA CH MO)
  euclid_apply (sum_parallelograms_area c h a b x q CH AB CA BH)
  euclid_apply (parallelogram_area x q c a NO CA CH AB)
  euclid_apply (parallelogram_area x h q b CH AB NO BH)
  have he : ▱ p:o:a:q = ▱ h:b:x:q := by area_linarith
  -- and equiangular: their sides about the equal angles are reciprocally proportional,
  -- `AE : EB :: FE : ED` [Prop. 6.14]
  euclid_apply (Elements.Book1.proposition_15 a b x o q AB NO)
  have h₁ := proposition_14 p q h a b o x MO AB CA NO BH NO CH ⟨by euclid_finish,
    by euclid_finish, hqb, by euclid_finish, by euclid_finish, he⟩
  -- `FE` is equal to `AB`, and `ED` to `AE`: `BA : AE :: AE : EB`
  euclid_apply (Elements.Book1.proposition_34' c x a q CH AB CA NO)
  have h₂ : (a─b) ∶ (a─q) ∷ (a─q) ∶ (q─b) := h₁.congr.symm
  -- `AB` is greater than `AE`, so `AE` than `EB` [Prop. 5.14]
  exact ⟨q, ⟨hqb, h₂⟩, h₂.inv.lt_first (show |(a─q)| < |(a─b)| by euclid_finish)⟩

end Elements.Book6
