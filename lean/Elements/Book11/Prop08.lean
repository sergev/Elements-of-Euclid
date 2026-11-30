import Elements.Book11.Prop07

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If two straight lines `AB`, `CD` are parallel, and `AB` is at right angles to a plane
`π` at `b`, then `CD`, meeting the plane at `d`, is at right angles to it too. -/
theorem proposition_8 : ∀ (a b c d : Space.Point) (AB CD : Space.Line) (π : Space.Plane),
    Parallel AB CD ∧ RightToPlane a b π ∧ a.onLine AB ∧ b.onLine AB ∧ c.onLine CD ∧
    d.onLine CD ∧ d.onPlane π ∧ c ≠ d → RightToPlane c d π := by
  rintro a b c d AB CD π ⟨⟨τ, hAB, hCD, hpar⟩, ⟨hbπ, haπ, hR⟩, ha, hb, hc, hd, hdπ, hcd⟩
  have hbd : b ≠ d := fun h => hpar b hb (h ▸ hd)
  -- `ab`, `cd`, `bd` in one plane [Prop. 11.7]
  euclid_apply Space.line_from_points b d as BD
  euclid_apply proposition_7 b d AB CD BD τ
  -- `de` in the plane at right angles to `bd` and to `da`
  obtain ⟨e, heπ, heBD, h₁, h₂⟩ := cross_perp a b d BD π (by euclid_finish)
  -- the angle `abd` is right [Def. 11.3], so `cdb` is [Prop. 1.29]
  have h₃ := hR d hdπ hbd.symm
  have hR₁ : ∀ x : Space.Point, x.onLine AB → x ≠ b → Space.angle d b x = ∟ :=
    fun x hx hxb => right_on_line d b a x AB (by euclid_finish)
  have h₄ := right_of_parallel d b CD AB ⟨Parallel.symm ⟨τ, hAB, hCD, hpar⟩, hd, hb, hR₁⟩
    c hc hcd
  -- `ed` is at right angles to the plane through `bd`, `da` [Prop. 11.4], so to `dc`
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points d e as DE
  obtain ⟨-, -, hR₂⟩ := proposition_4 b a d e BD AD τ (by euclid_finish)
  have h₅ := hR₂ c (by euclid_finish) hcd
  -- `cd` is at right angles to `db`, `de`: to the plane [Prop. 11.4]
  exact proposition_4 b e d c BD DE π (by euclid_finish)

end Elements.Book11
