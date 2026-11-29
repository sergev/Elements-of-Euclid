import Elements.Book12.Solids

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/--
Every cone is the third part of the cylinder which has the same base as it, and an equal
height. The cone has the apex `t`, the cylinder the axis `to`, on the circle `α` of `π`.
If the cylinder is greater than three of the cone, let the square be inscribed in `α`, the
circumferences be cut in half, and so on, with prisms set up on the polygons, until the
segments of the cylinder left are less than its excess [Props. 10.1, 4.6:
`exhaust_cylinder`]: the prism is greater than three of the cone. But the prism is three
of the pyramid on the same polygon with the apex `t` [Prop. 12.7 corollary], so the
pyramid is greater than the cone: and it is less, being enclosed by it (`cone_stage`).
If the cylinder is less than three of the cone, let pyramids be set up in the same way,
until the segments of the cone left are less than its excess over the third of the
cylinder (`exhaust_cone`): the pyramid is greater than the third of the cylinder, so the
prism, three of it, is greater than the cylinder: and it is less (`cylinder_stage`).
-/
theorem proposition_10 : ∀ (t o : Space.Point) (π : Space.Plane) (o' : Point)
    (α : Circle),
    Cone t o π o' α → size (cylinder t o π α) = 3 * size (cone t π α) := by
  intro t o π o' α C
  show volumeOf (cylinder t o π α) = 3 * volumeOf (cone t π α)
  rcases lt_trichotomy (volumeOf (cylinder t o π α)) (3 * volumeOf (cone t π α))
    with h | h | h
  · -- the cylinder is not less than three of the cone
    exfalso
    obtain ⟨k, hk⟩ := exhaust_cone C
      (volumeOf (cone t π α) - volumeOf (cylinder t o π α) / 3) (by linarith)
    obtain ⟨w, ow⟩ := exists_lift π (stages C.1 k).v
    have h₁ := hk w ow
    have h₂ := cylinder_stage C k w ow
    linarith
  · exact h
  · -- nor greater
    exfalso
    obtain ⟨k, hk⟩ := exhaust_cylinder C
      (volumeOf (cylinder t o π α) - 3 * volumeOf (cone t π α)) (by linarith)
    obtain ⟨w, ow⟩ := exists_lift π (stages C.1 k).v
    have h₁ := hk w ow
    have h₂ := cone_stage C k w ow
    linarith

end Elements.Book12
