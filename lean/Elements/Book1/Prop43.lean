import Elements.Book1.Prop34

namespace Elements.Book1

theorem proposition_43 : ∀ (a b c d e f g h k : Point) (AD BC AB CD AC EF GH : Line),
  formParallelogram a d b c AD BC AB CD ∧ distinctPointsOnLine a c AC ∧ k.onLine AC ∧
  between a h d ∧ formParallelogram a h e k AD EF AB GH ∧ formParallelogram k f g c EF BC GH CD →
  (▱ e:k:b:g = ▱ h:d:k:f) :=
by
  euclid_intros
  euclid_apply (proposition_34 d a c b AD BC CD AB AC)
  euclid_apply (proposition_34 h a k e AD EF GH AB AC)
  euclid_apply (proposition_34 f k c g EF BC CD GH AC)
  -- Split both triangles along AC and the side points, then express the
  -- complementary parallelograms using the same triangle areas.
  euclid_apply (sum_areas_if a c k d AC)
  euclid_apply (parallelogram_area h d k f AD EF GH CD)
  euclid_apply (sum_areas_if a c k b AC)
  euclid_apply (parallelogram_area e b k g AB GH EF BC)
  euclid_finish

end Elements.Book1
