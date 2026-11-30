import Elements.Book11.Solid

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If two straight lines `ab`, `cd` are cut by parallel planes `π`, `σ`, `τ`, at `a`,
`e`, `b` and `c`, `f`, `d`, they are cut in the same ratios: `ae ∶ eb ∷ cf ∶ fd`. The
lines are different (`a ≠ c`, `d` off `AB`), and `e`, `f` between the ends, as in Euclid's
figure. -/
theorem proposition_17 : ∀ (a e b c f d : Space.Point) (AB : Space.Line)
    (π σ τ : Space.Plane),
    ParallelPlanes π σ ∧ ParallelPlanes σ τ ∧ a.onPlane π ∧ c.onPlane π ∧
    e.onPlane σ ∧ f.onPlane σ ∧ b.onPlane τ ∧ d.onPlane τ ∧ Space.between a e b ∧
    Space.between c f d ∧ a.onLine AB ∧ b.onLine AB ∧ ¬ d.onLine AB ∧ a ≠ c →
    seg a e ∶ seg e b ∷ seg c f ∶ seg f d := by
  euclid_intros
  have hπσ := ‹ParallelPlanes π σ›
  have hστ := ‹ParallelPlanes σ τ›
  have haσ := hπσ a ‹_›
  have hcσ := hπσ c ‹_›
  have heπ : ¬ e.onPlane π := fun h => hπσ e h ‹_›
  have hfπ : ¬ f.onPlane π := fun h => hπσ f h ‹_›
  have hbσ : ¬ b.onPlane σ := fun h => hστ b h ‹_›
  have hdσ : ¬ d.onPlane σ := fun h => hστ d h ‹_›
  have heτ := hστ e ‹_›
  have hfτ := hστ f ‹_›
  -- `ad` joined meets the plane `σ` at `o`: `b`, `d` are on one side of it, `a` on the
  -- other
  have hbd : b.sameSide d σ := by
    by_contra h
    euclid_apply Space.cross_plane b d σ as x
    exact ‹ParallelPlanes σ τ› x ‹_› (by euclid_finish)
  euclid_apply Space.cross_plane a d σ as o
  euclid_apply Space.line_from_points a d as AD
  euclid_apply Space.line_from_points b d as BD
  euclid_apply Space.line_from_points a c as AC
  euclid_apply Space.line_from_points c d as CD
  euclid_apply Space.line_from_points e o as EO
  euclid_apply Space.line_from_points o f as OF
  -- `eo` is parallel to `bd`, and `ac` to `of` [Prop. 11.16]
  obtain ⟨ρ₁, haρ, hbρ, hdρ⟩ := Space.plane_from_points a b d
  obtain ⟨ρ₂, haρ', hdρ', hcρ'⟩ := Space.plane_from_points a d c
  have h₁ := proposition_16 EO BD σ τ ρ₁ (by euclid_finish)
  have h₂ := proposition_16 AC OF π σ ρ₂ (by euclid_finish)
  obtain ⟨-, -, -, hp₁⟩ := h₁
  obtain ⟨-, -, -, hp₂⟩ := h₂
  -- `ae ∶ eb ∷ ao ∶ od`, and `ao ∶ od ∷ cf ∶ fd` [Prop. 6.2]
  have h₃ := proposition_6_2 a b d e o AB BD AD EO (by euclid_finish) hp₁
  have h₄ := proposition_6_2 d a c o f AD AC CD OF (by euclid_finish)
    fun p h₁ h₂ => hp₂ p h₂ h₁
  -- so `ae ∶ eb ∷ cf ∶ fd` [Prop. 5.11]
  exact h₃.trans (Proportional.of_size h₄.inv (Space.dist_symm o a) (Space.dist_symm d o)
    (Space.dist_symm f c) (Space.dist_symm d f))

end Elements.Book11
