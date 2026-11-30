import Elements.Book1.Prop05

namespace Elements.Book1

-- Prop. 7 with D on the same side of AC as B.
theorem proposition_7_side : ∀ (a b c d : Point) (AB AC CB AD DB : Line),
  distinctPointsOnLine a b AB ∧ distinctPointsOnLine a c AC ∧ distinctPointsOnLine c b CB ∧
  distinctPointsOnLine a d AD ∧ distinctPointsOnLine d b DB ∧ (c.sameSide d AB) ∧ c ≠ d ∧
  (|(a─c)| = |(a─d)|) ∧ (|(c─b)| = |(d─b)|) ∧ d.sameSide b AC → False :=
by
  euclid_intros
  euclid_apply (line_from_points c d) as CD
  by_cases a.sameSide b CD
  · euclid_apply (proposition_5' a c d AC CD AD)
    euclid_apply (proposition_5' b c d CB CD DB)
    euclid_finish
  · -- Omitted by Euclid.
    euclid_apply (extend_point AC a c) as e
    euclid_apply (extend_point AD a d) as f
    euclid_apply (proposition_5 a c d e f AC CD AD)
    euclid_apply (sum_angles_onlyif c e d b AC CD)
    euclid_apply (proposition_5' b c d CB CD DB)
    euclid_finish

theorem proposition_7 : ∀ (a b c d : Point) (AB AC CB AD DB : Line),
  distinctPointsOnLine a b AB ∧ distinctPointsOnLine a c AC ∧ distinctPointsOnLine c b CB ∧
  distinctPointsOnLine a d AD ∧ distinctPointsOnLine d b DB ∧ (c.sameSide d AB) ∧ c ≠ d ∧
  (|(a─c)| = |(a─d)|) ∧ (|(c─b)| = |(d─b)|) → False :=
by
  euclid_intros
  by_cases d.sameSide b AC
  · exact proposition_7_side a b c d AB AC CB AD DB (by euclid_finish)
  · -- Omitted by Euclid: the same with C and D exchanged.
    exact proposition_7_side a b d c AB AD DB AC CB (by euclid_finish)

end Elements.Book1
