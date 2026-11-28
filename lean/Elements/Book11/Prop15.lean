import Elements.Book11.Prop14

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Through a point `g` of a plane `σ`, a straight line of `σ` parallel to `AB`, which is
parallel to the straight line `DE` of `σ` and not in it [Props. 1.31, 11.9]. -/
theorem parallel_in_plane : ∀ (b g : Space.Point) (AB DE : Space.Line) (σ : Space.Plane),
    Parallel AB DE ∧ DE.inPlane σ ∧ b.onLine AB ∧ ¬ b.onPlane σ ∧ g.onPlane σ →
    ∃ GH : Space.Line, GH.inPlane σ ∧ g.onLine GH ∧ Parallel AB GH := by
  rintro b g AB DE σ ⟨⟨τ, hABτ, hDEτ, hpar⟩, hDE, hb, hbσ, hg⟩
  by_cases hgDE : g.onLine DE
  · exact ⟨DE, hDE, hgDE, τ, hABτ, hDEτ, hpar⟩
  obtain ⟨GH, hGH, hgGH, hpar'⟩ := proposition_1_31 g DE σ ⟨hDE, hg, hgDE⟩
  have hABσ : ¬ AB.inPlane σ := fun h => hbσ (by euclid_finish)
  exact ⟨GH, hGH, hgGH, (proposition_9 GH AB DE σ τ
    ⟨hGH, hDE, hABτ, hDEτ, hABσ, fun p h₁ h₂ => hpar' p h₂ h₁, hpar⟩).symm⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If two straight lines `ba`, `bc` joined to one another are parallel to two straight
lines `ed`, `ef` joined to one another, not in the same plane, the planes `π`, `σ` through
them are parallel. -/
theorem proposition_15 : ∀ (a b c : Space.Point) (AB BC DE EF : Space.Line)
    (π σ : Space.Plane),
    a.onLine AB ∧ b.onLine AB ∧ b.onLine BC ∧ c.onLine BC ∧ a ≠ b ∧ c ≠ b ∧ AB ≠ BC ∧
    Parallel AB DE ∧ Parallel BC EF ∧ AB.inPlane π ∧ BC.inPlane π ∧ DE.inPlane σ ∧
    EF.inPlane σ ∧ ¬ b.onPlane σ → ParallelPlanes π σ := by
  rintro a b c AB BC DE EF π σ
    ⟨ha, hb, hb', hc, hab, hcb, hABC, hpAB, hpBC, hABπ, hBCπ, hDE, hEF, hbσ⟩
  -- `bg` perpendicular to the plane through `de`, `ef` [Prop. 11.11]
  obtain ⟨g, hR⟩ := proposition_11 b σ hbσ
  -- `gh`, `gk` through `g` parallel to `ed`, `ef` [Prop. 1.31], and to `ba`, `bc`
  -- [Prop. 11.9]
  obtain ⟨GH, hGH, hgGH, hpGH⟩ := parallel_in_plane b g AB DE σ ⟨hpAB, hDE, hb, hbσ, hR.1⟩
  obtain ⟨GK, hGK, hgGK, hpGK⟩ := parallel_in_plane b g BC EF σ
    ⟨hpBC, hEF, hb', hbσ, hR.1⟩
  -- the angles `bgh`, `bgk` are right [Def. 11.3], so `gba`, `gbc` [Prop. 1.29]
  have h₁ := right_of_parallel b g AB GH ⟨hpGH, hb, hgGH, fun x hx hxg =>
    hR.2.2 x (by euclid_finish) hxg⟩ a ha hab
  have h₂ := right_of_parallel b g BC GK ⟨hpGK, hb', hgGK, fun x hx hxg =>
    hR.2.2 x (by euclid_finish) hxg⟩ c hc hcb
  -- `gb` is at right angles to the plane through `ba`, `bc` [Prop. 11.4], and to that
  -- through `de`, `ef`: the planes are parallel [Prop. 11.14]
  have hgb : g ≠ b := fun h => hbσ (h ▸ hR.1)
  have hR' := proposition_4 a c b g AB BC π (by euclid_finish)
  exact proposition_14 b g π σ ⟨hR', hR⟩

end Elements.Book11
