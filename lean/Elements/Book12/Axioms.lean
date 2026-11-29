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

/-- The volume of a pyramid on a triangle is Book 11's. The pyramid is "constructed from
one plane to one point" (Def. 11.12): the straight lines from the apex `t` to the triangle
`a'b'c'`, placed at `abc` on `π`. -/
axiom volume_pyramid : ∀ (a' b' c' : Point) (AB BC CA : Line) (a b c t : Space.Point)
  (π : Space.Plane), formTriangle a' b' c' AB BC CA → π.over a' a → π.over b' b →
  π.over c' c → ¬ t.onPlane π →
  volumeOf (coneOver t π (triangle a' b' c' AB BC CA)) = Space.volume a b c t

/-- A sphere about the same centre, less than a sphere and equal to any less solid `S`.
Euclid: "let sphere `ABC` have the cubed ratio to some sphere less than `DEF`" (12.18);
the solid of the fourth proportional is taken to be a sphere. -/
axiom sphere_less : ∀ (o : Space.Point) (r S : ℝ), 0 < S → S < volumeOf (sphere o r) →
  ∃ g : Space.Point, g ≠ o ∧ Space.dist o g < r ∧ volumeOf (sphere o (Space.dist o g)) = S

end Elements.Book12
