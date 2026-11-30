import Elements.Book12.Polyhedron

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/--
There being two spheres about the same center, to inscribe a polyhedral solid in the
greater sphere, not touching the lesser sphere on its surface. The spheres are about `o`,
the greater through `b`, the lesser through `g`. Let them be cut by a plane `π` through
the centre [Def. 11.14]: in the greater circle a polygon of `4 · 2ᵏ` equal sides is
inscribed, not touching the lesser [Prop. 12.16]; the perpendicular to `π` at the centre
meets the sphere at the poles `P`, `P'` [Prop. 11.12]. The points of the polygon turned
up about the radii (`Turned`), as on the semicircles through the poles, make the
meridians, and between two meridians and two latitudes a face, in one plane
[Props. 6.2, 11.6, 1.33, 11.9, 11.7]. The perpendicular from the centre to the plane of
a face falls on the centre of the circle through its angles [Props. 11.11, 1.47], and the
square on the side of the polygon is greater than double the square on its radius: its
sides on the meridians are equal to the side of the polygon and greater than the others
(`trapezoid_circle`; Euclid shows this for `KBPS`, the rest "similarly"). So the
perpendicular is greater than the distance of the foot of the side from the centre, and
than the radius of the lesser sphere [Props. 12.16, 1.47]: the polyhedron does not touch
it. And the lesser sphere is enclosed by the polyhedron, which is enclosed by the greater
sphere (`hemisphere_cells`). Missed by Euclid: the other faces, whose sides on the
latitudes are not those of `KBPS`, by the two equal sides being greater than the others;
and the enclosing, which he takes from the figure.
-/
theorem proposition_17 : ∀ (o b g : Space.Point), g ≠ o ∧ Space.dist o g < Space.dist o
    b →
    ∃ Q : Polyhedron, Q.o = o ∧ Q.InscribedIn (Space.dist o b) ∧
      Q.Clear (Space.dist o g) ∧ size (sphere o (Space.dist o g)) ≤ size Q ∧
      size Q < size (sphere o (Space.dist o b)) := by
  rintro o b g ⟨hgo, hlt⟩
  obtain ⟨π, o', α, k, v, L, K, E, hr, hs⟩ := equator_clear o b g hgo hlt
  obtain ⟨P, P', f, f', F, S, F', S', B⟩ := E.exists_build
  obtain ⟨I, C, h₁, h₂⟩ := B.props (dist_pos (Ne.symm hgo)) hs
  rw [hr] at I h₂
  exact ⟨_, rfl, I, C, h₁, h₂⟩

/--
Corollary to 12.17: if a polyhedral solid is inscribed in another sphere similar to the
polyhedral solid in the sphere, the polyhedral solid in the one sphere has to the
polyhedral solid in the other the cubed ratio of the diameters of the spheres. The
polyhedra `Q`, `Q₁` are about the centres of the spheres, with the radii `r`, `r₁` and
the diameters `bd`, `b₁d₁`. The solids are divided into pyramids from the centres, equal
in multitude and similar (Def. 11.9), so in the cubed ratio of their corresponding sides
[Prop. 12.8], of the radii, of the diameters [Prop. 5.15]; and as one is to one, so all
to all [Prop. 5.12].
-/
theorem proposition_17_corollary : ∀ (Q Q₁ : Polyhedron) (r r₁ : ℝ)
    (b d b₁ d₁ : Space.Point),
    Q.Similar Q₁ ∧ (∀ i, i ≤ Q.m → SolidAngle (Q.a i) (Q.b i) (Q.c i) Q.o) ∧
    (∀ i, i ≤ Q₁.m → SolidAngle (Q₁.a i) (Q₁.b i) (Q₁.c i) Q₁.o) ∧
    Q.InscribedIn r ∧ Q₁.InscribedIn r₁ ∧ Space.between b Q.o d ∧ Space.dist Q.o b = r ∧
    Space.dist Q.o d = r ∧ Space.between b₁ Q₁.o d₁ ∧ Space.dist Q₁.o b₁ = r₁ ∧
    Space.dist Q₁.o d₁ = r₁ →
    CubedRatio' Q Q₁ (seg b d) (seg b₁ d₁) := by
  rintro Q Q₁ r r₁ b d b₁ d₁ ⟨⟨hm, sim⟩, S, S₁, I, I₁, hb, db, dd, hb₁, db₁, dd₁⟩
  refine cubed_polyhedron Q Q₁ hm (fun i hi => ?_)
  have hi₁ : i ≤ Q₁.m := hm ▸ hi
  have A := (S i hi).swap₂.swap₁.swap₀
  have A₁ := (S₁ i hi₁).swap₂.swap₁.swap₀
  have C := proposition_8 _ _ _ _ _ _ _ _ ⟨A, A₁, sim i hi⟩
  -- the sides to the centres, the radii
  have hbo : Q.b i ≠ Q.o := (S i hi).swap₀.swap₂.swap₁.ne
  have hbo₁ : Q₁.b i ≠ Q₁.o := (S₁ i hi₁).swap₀.swap₂.swap₁.ne
  have R : seg (Q.a i) (Q.b i) ∶ seg (Q₁.a i) (Q₁.b i) ∷ seg (Q.b i) Q.o ∶
      seg (Q₁.b i) Q₁.o := (sim i hi).2.1.2.2.2.1.alt
  have rb : Space.dist (Q.b i) Q.o = r := by rw [Space.dist_symm]; exact (I i hi).2.1
  have rb₁ : Space.dist (Q₁.b i) Q₁.o = r₁ := by
    rw [Space.dist_symm]; exact (I₁ i hi₁).2.1
  have D : seg (Q.b i) Q.o ∶ seg (Q₁.b i) Q₁.o ∷ seg b d ∶ seg b₁ d₁ :=
    Proportional.of_double (dist_pos hbo) (dist_pos hbo₁)
      (by show Space.dist b d = _ + _; rw [← dist_between _ _ _ hb, Space.dist_symm b,
        db, dd]
          show r + r = Space.dist (Q.b i) Q.o + Space.dist (Q.b i) Q.o; rw [rb])
      (by show Space.dist b₁ d₁ = _ + _
          rw [← dist_between _ _ _ hb₁, Space.dist_symm b₁, db₁, dd₁]
          show r₁ + r₁ = Space.dist (Q₁.b i) Q₁.o + Space.dist (Q₁.b i) Q₁.o; rw [rb₁])
  exact cubed_of_same C (R.trans D)

end Elements.Book12
