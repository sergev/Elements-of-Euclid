import Elements.Book11.Prop06

set_option systemE.smt false

namespace Elements.Book11

/-- If two straight lines `AB`, `CD` are parallel, in the plane `π`, the straight line
joining points `e`, `f` taken on them is in the same plane. Euclid argues by 11.3 that
otherwise two straight lines would enclose an area; it is Hilbert's I.6, as 11.1. -/
theorem proposition_7 : ∀ (e f : Space.Point) (AB CD EF : Space.Line) (π : Space.Plane),
    AB.inPlane π ∧ CD.inPlane π ∧ e.onLine AB ∧ f.onLine CD ∧ e ≠ f ∧ e.onLine EF ∧
    f.onLine EF → EF.inPlane π := by
  euclid_intros
  euclid_finish

end Elements.Book11
