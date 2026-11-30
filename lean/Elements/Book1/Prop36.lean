import Elements.Book1.Prop33
import Elements.Book1.Prop34
import Elements.Book1.Prop35

namespace Elements.Book1

-- Prop. 36 when BE and CH, joined, do not cross.
theorem proposition_36_side : ∀ (a b c d e f g h : Point) (AH BG AB CD EF HG CH : Line),
  formParallelogram a d b c AH BG AB CD ∧ formParallelogram e h f g AH BG EF HG ∧
  |(b─c)| = |(f─g)| ∧ distinctPointsOnLine c h CH ∧ e.sameSide b CH →
  ▱ b:c:a:d = ▱ f:g:e:h :=
by
  euclid_intros
  euclid_apply (line_from_points b e) as BE
  euclid_apply (proposition_34' e h f g AH BG EF HG)
  euclid_apply (proposition_33 e h b c AH BG BE CH)
  euclid_apply (proposition_35' a b c d e h AH BG AB CD BE CH)
  euclid_apply (proposition_35' g h e f c b BG AH HG EF CH BE)
  euclid_finish

theorem proposition_36' : ∀ (a b c d e f g h : Point) (AH BG AB CD EF HG : Line),
  formParallelogram a d b c AH BG AB CD ∧ formParallelogram e h f g AH BG EF HG ∧
  |(b─c)| = |(f─g)| →
  ▱ b:c:a:d = ▱ f:g:e:h :=
by
  euclid_intros
  euclid_apply (line_from_points c h) as CH
  by_cases (e.sameSide b CH)
  · euclid_apply (proposition_36_side a b c d e f g h AH BG AB CD EF HG CH)
    euclid_finish
  · -- Omitted by Euclid: otherwise BH and CE are joined, the parallelogram being HEGF.
    euclid_apply (line_from_points c e) as CE
    euclid_apply (proposition_36_side a b c d h g f e AH BG AB CD HG EF CE)
    euclid_finish

theorem proposition_36 : ∀ (a b c d e f g h : Point) (AH BG AB CD EF HG : Line),
  formParallelogram a d b c AH BG AB CD ∧ formParallelogram e h f g AH BG EF HG ∧
  |(b─c)| = |(f─g)| ∧ (between a d h) ∧ (between a e h) →
  ▱ b:c:a:d = ▱ f:g:e:h :=
by
  euclid_intros
  euclid_apply (proposition_36' a b c d e f g h AH BG AB CD EF HG)
  euclid_finish

end Elements.Book1
