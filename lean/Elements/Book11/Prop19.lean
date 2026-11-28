import Elements.Book11.Prop18

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If two planes `σ`, `ρ` cutting one another are at right angles to a plane `π`, their
common section `bd` is at right angles to `π`. -/
theorem proposition_19 : ∀ (b d : Space.Point) (π σ ρ : Space.Plane),
    PlaneRightToPlane σ π ∧ PlaneRightToPlane ρ π ∧ σ ≠ ρ ∧ b.onPlane σ ∧ b.onPlane ρ ∧
    d.onPlane σ ∧ d.onPlane ρ ∧ d.onPlane π ∧ b ≠ d → RightToPlane b d π := by
  rintro b d π σ ρ ⟨hσ, hρ, hσρ, hbσ, hbρ, hdσ, hdρ, hdπ, hbd⟩
  -- the common sections `ad`, `cd` with the plane `π` [Prop. 11.3]
  obtain ⟨L₁, hL₁σ, hL₁π, hL₁⟩ := proposition_3 d σ π ⟨hσ.1, hdσ, hdπ⟩
  obtain ⟨L₂, hL₂ρ, hL₂π, hL₂⟩ := proposition_3 d ρ π ⟨hρ.1, hdρ, hdπ⟩
  have hdL₁ := hL₁ d hdσ hdπ
  have hdL₂ := hL₂ d hdρ hdπ
  obtain ⟨d', hd'⟩ := Space.pull_point d σ hdσ
  obtain ⟨L₁', hL₁'⟩ := Space.pull_line L₁ σ hL₁σ
  obtain ⟨a', had', ha'⟩ := exists_distincts_points_on_line L₁' d'
  obtain ⟨a, ha⟩ := Space.push_point a' σ
  obtain ⟨d'', hd''⟩ := Space.pull_point d ρ hdρ
  obtain ⟨L₂'', hL₂''⟩ := Space.pull_line L₂ ρ hL₂ρ
  obtain ⟨c'', hdc'', hc''⟩ := exists_distincts_points_on_line L₂'' d''
  obtain ⟨c, hc⟩ := Space.push_point c'' ρ
  -- `de` in `σ` at right angles to `ad`, and `df` in `ρ` to `cd` [Prop. 1.11]: at right
  -- angles to `π` [Def. 11.4]
  obtain ⟨e, heσ, heL₁, hE⟩ := proposition_1_11 d L₁ σ ⟨hL₁σ, hdL₁⟩
  obtain ⟨f, hfρ, hfL₂, hF⟩ := proposition_1_11 d L₂ ρ ⟨hL₂ρ, hdL₂⟩
  have heπ : ¬ e.onPlane π := fun h => heL₁ (hL₁ e heσ h)
  have hfπ : ¬ f.onPlane π := fun h => hfL₂ (hL₂ f hfρ h)
  have hRe := hσ.2 e d a heσ hdσ hdπ (by euclid_finish) (by euclid_finish)
    (by euclid_finish) heπ (hE a (by euclid_finish) (by euclid_finish))
  have hRf := hρ.2 f d c hfρ hdρ hdπ (by euclid_finish) (by euclid_finish)
    (by euclid_finish) hfπ (hF c (by euclid_finish) (by euclid_finish))
  obtain ⟨DE, hdDE, heDE⟩ := Space.line_from_points d e (fun h => heπ (h ▸ hdπ))
  obtain ⟨DF, hdDF, hfDF⟩ := Space.line_from_points d f (fun h => hfπ (h ▸ hdπ))
  -- on the same side, so one straight line [Prop. 11.13], in both planes: `bd`
  obtain ⟨f₂, hf₂DF, hf₂e, hRf₂⟩ : ∃ f₂ : Space.Point, f₂.onLine DF ∧ f₂.sameSide e π ∧
      RightToPlane f₂ d π := by
    by_cases hs : f.sameSide e π
    · exact ⟨f, by euclid_finish, hs, hRf⟩
    euclid_apply Space.pull_line DF ρ as DF''
    euclid_apply Space.pull_point f ρ as f''
    euclid_apply extend_point DF'' f'' d'' as g''
    euclid_apply Space.push_point g'' ρ as g
    refine ⟨g, by euclid_finish, by euclid_finish, ?_⟩
    exact RightToPlane.of_on_line f d g DF π (by euclid_finish)
  have := proposition_13 d e f₂ DE π
    ⟨hRe, hRf₂, Space.same_side_symm f₂ e π hf₂e, by euclid_finish,
    by euclid_finish⟩
  obtain ⟨M, hMσ, hMρ, hM⟩ := proposition_3 d σ ρ ⟨hσρ, hdσ, hdρ⟩
  have hbM := hM b hbσ hbρ
  have hdM := hM d hdσ hdρ
  have hf₂M := hM f₂ (by euclid_finish) (by euclid_finish)
  exact RightToPlane.of_on_line e d b DE π (by euclid_finish)

end Elements.Book11
