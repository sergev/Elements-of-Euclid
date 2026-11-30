import Elements.Book1.Prop03
import Elements.Book1.Prop04
import Elements.Book1.Prop10
import Elements.Book1.Prop15

namespace Elements.Book1

-- The external angle ACD is greater than the angle BAC.
theorem proposition_16_alternate : ∀ (a b c d : Point) (AB BC AC : Line),
  formTriangle a b c AB BC AC ∧ (between b c d) → ∠ a:c:d > ∠ b:a:c :=
by
  euclid_intros
  euclid_apply (proposition_10 a c AC) as e
  euclid_apply (line_from_points b e) as BE
  euclid_apply (extend_point_longer BE b e (b─e)) as f'
  euclid_apply (proposition_3 e f' b e BE BE) as f
  euclid_apply (line_from_points f c) as FC
  euclid_apply (proposition_15 a c b f e AC BE)
  euclid_apply (proposition_4 e b a e f c BE AB AC BE FC AC)
  euclid_finish

theorem proposition_16 : ∀ (a b c d : Point) (AB BC AC : Line),
  formTriangle a b c AB BC AC ∧ (between b c d) →
  (∠ a:c:d > ∠ c:b:a) ∧ (∠ a:c:d > ∠ b:a:c) :=
by
  euclid_intros
  euclid_apply (proposition_16_alternate a b c d AB BC AC)
  -- Similarly, BCG, that is ACD, is greater than ABC.
  euclid_apply (extend_point AC a c) as g
  euclid_apply (proposition_16_alternate b a c g AB AC BC)
  euclid_apply (proposition_15 a g b d c AC BC)
  euclid_finish

end Elements.Book1
