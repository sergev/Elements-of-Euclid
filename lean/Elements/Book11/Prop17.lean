import Elements.Book11.Prop16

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
  -- `ae ∶ eb ∷ ao ∶ od` [Prop. 6.2]
  euclid_apply Space.pull_point a ρ₁ as a'
  euclid_apply Space.pull_point b ρ₁ as b'
  euclid_apply Space.pull_point d ρ₁ as d'
  euclid_apply Space.pull_point e ρ₁ as e'
  euclid_apply Space.pull_point o ρ₁ as o'
  euclid_apply Space.pull_line AB ρ₁ as AB'
  euclid_apply Space.pull_line BD ρ₁ as BD'
  euclid_apply Space.pull_line AD ρ₁ as AD'
  euclid_apply Space.pull_line EO ρ₁ as EO'
  euclid_apply pull_parallel EO BD EO' BD' ρ₁
  have h₃ := Elements.Book6.proposition_2 a' b' d' e' o' AB' BD' AD' EO'
    (by euclid_finish)
  have h₃' : seg a e ∶ seg e b ∷ seg a o ∶ seg o d := Proportional.of_size h₃.inv
    (by show |(e'─a')| = Space.dist a e; euclid_finish)
    (by show |(b'─e')| = Space.dist e b; euclid_finish)
    (by show |(o'─a')| = Space.dist a o; euclid_finish)
    (by show |(d'─o')| = Space.dist o d; euclid_finish)
  -- `ao ∶ od ∷ cf ∶ fd` [Prop. 6.2]
  euclid_apply Space.pull_point a ρ₂ as a''
  euclid_apply Space.pull_point d ρ₂ as d''
  euclid_apply Space.pull_point c ρ₂ as c''
  euclid_apply Space.pull_point o ρ₂ as o''
  euclid_apply Space.pull_point f ρ₂ as f''
  euclid_apply Space.pull_line AD ρ₂ as AD''
  euclid_apply Space.pull_line AC ρ₂ as AC''
  euclid_apply Space.pull_line CD ρ₂ as CD''
  euclid_apply Space.pull_line OF ρ₂ as OF''
  euclid_apply pull_parallel AC OF AC'' OF'' ρ₂
  have h₄ := Elements.Book6.proposition_2 d'' a'' c'' o'' f'' AD'' AC'' CD'' OF''
    (by euclid_finish)
  have h₄' : seg a o ∶ seg o d ∷ seg c f ∶ seg f d := Proportional.of_size h₄
    (by show |(a''─o'')| = Space.dist a o; euclid_finish)
    (by show |(o''─d'')| = Space.dist o d; euclid_finish)
    (by show |(c''─f'')| = Space.dist c f; euclid_finish)
    (by show |(f''─d'')| = Space.dist f d; euclid_finish)
  -- so `ae ∶ eb ∷ cf ∶ fd` [Prop. 5.11]
  exact h₃'.trans h₄'

end Elements.Book11
