import Elements.Book12.Definitions

/-
Book 12's axioms: the area and the volume of a figure given by its points. Each is true
in ℝ², ℝ³ of the outer Lebesgue measure; an unbounded figure has no area, so the figures
are bounded.
-/

namespace Elements.Book12

/-- C.N. 5, the whole is greater than the part: a figure in a bounded figure is not
greater. Euclid: the polygon is less than the circle, "for it is enclosed by it". -/
axiom area_mono : ∀ (S T : Set Point), Bounded T → S ⊆ T → areaOf S ≤ areaOf T

/-- C.N. 2: a bounded figure cut by a straight line is the two parts together; `s`, `t`
are on opposite sides. Euclid: the circle is the polygon and the segments about it. -/
axiom area_cut : ∀ (S : Set Point) (L : Line) (s t : Point), Bounded S →
  s.opposingSides t L → areaOf S = areaOf (S ∩ halfPlane L s) + areaOf (S ∩ halfPlane L t)

/-- The area of a triangle is System E's. -/
axiom area_triangle : ∀ (a b c : Point) (AB BC CA : Line), formTriangle a b c AB BC CA →
  areaOf (triangle a b c AB BC CA) = Triangle.area △a:b:c

/-- C.N. 5 for solids: a solid in a bounded solid is not greater. -/
axiom volume_mono : ∀ (S T : Set Space.Point), SBounded T → S ⊆ T →
  volumeOf S ≤ volumeOf T

/-- C.N. 2 for solids: a bounded solid cut by a plane is the two parts together; `s`, `t`
are on opposite sides. -/
axiom volume_cut : ∀ (S : Set Space.Point) (π : Space.Plane) (s t : Space.Point),
  SBounded S → ¬ s.onPlane π → ¬ t.onPlane π → ¬ s.sameSide t π →
  volumeOf S = volumeOf (S ∩ halfSpace π s) + volumeOf (S ∩ halfSpace π t)

/-- The volume of a pyramid on a triangle is Book 11's. -/
axiom volume_tetrahedron : ∀ (a b c d : Space.Point) (π₁ π₂ π₃ π₄ : Space.Plane),
  b.onPlane π₁ → c.onPlane π₁ → d.onPlane π₁ → ¬ a.onPlane π₁ →
  a.onPlane π₂ → c.onPlane π₂ → d.onPlane π₂ → ¬ b.onPlane π₂ →
  a.onPlane π₃ → b.onPlane π₃ → d.onPlane π₃ → ¬ c.onPlane π₃ →
  a.onPlane π₄ → b.onPlane π₄ → c.onPlane π₄ → ¬ d.onPlane π₄ →
  volumeOf (tetrahedron a b c d π₁ π₂ π₃ π₄) = Space.volume a b c d

end Elements.Book12
