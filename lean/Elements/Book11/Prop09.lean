import Elements.Book11.Prop08

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Straight lines `AB`, `CD` parallel to the same straight line `EF`, and not in the same
plane as it, are parallel to one another: `AB` and `EF` in the plane `π`, `CD` and `EF`
in `σ`, and `CD` not in `π`. -/
theorem proposition_9 : ∀ (AB CD EF : Space.Line) (π σ : Space.Plane),
    AB.inPlane π ∧ EF.inPlane π ∧ CD.inPlane σ ∧ EF.inPlane σ ∧ ¬ CD.inPlane π ∧
    (∀ p : Space.Point, p.onLine AB → ¬ p.onLine EF) ∧
    (∀ p : Space.Point, p.onLine CD → ¬ p.onLine EF) → Parallel AB CD := by
  rintro AB CD EF π σ ⟨hAB, hEFπ, hCD, hEFσ, hCDπ, hAE, hCE⟩
  -- `gb` at right angles to `EF` in the plane through `EF`, `AB`, meeting `AB` at `b`;
  -- `gd` at right angles to `EF` in the plane through `EF`, `CD`, meeting `CD` at `d`
  obtain ⟨x, -⟩ := Space.point_off_plane π
  obtain ⟨g, hg, -⟩ := exists_point_ne EF x
  obtain ⟨f, hf, hfg⟩ := exists_point_ne EF g
  obtain ⟨b, hb, hRb⟩ := perp_meets_parallel g AB EF π ⟨hAB, hEFπ, hg⟩ hAE
  obtain ⟨d, hd, hRd⟩ := perp_meets_parallel g CD EF σ ⟨hCD, hEFσ, hg⟩ hCE
  obtain ⟨a, ha, hab⟩ := exists_point_ne AB b
  obtain ⟨c, hc, hcd⟩ := exists_point_ne CD d
  have h₁ := hRb f hf hfg
  have h₂ := hRd f hf hfg
  have hbE := hAE b hb
  have hdE := hCE d hd
  -- `EF` is at right angles to the plane through `gb`, `gd` [Prop. 11.4]
  euclid_apply Space.line_from_points g b as GB
  euclid_apply Space.line_from_points g d as GD
  obtain ⟨ρ, hgρ, hbρ, hdρ⟩ := Space.plane_from_points g b d
  euclid_apply proposition_4 b d g f GB GD ρ
  -- so are `AB` [Prop. 11.8] and `CD`, which are parallel [Prop. 11.6]
  have hp₁ : Parallel EF AB := ⟨π, hEFπ, hAB, fun p h₁ h₂ => hAE p h₂ h₁⟩
  have hp₂ : Parallel EF CD := ⟨σ, hEFσ, hCD, fun p h₁ h₂ => hCE p h₂ h₁⟩
  euclid_apply proposition_8 f g a b EF AB ρ
  euclid_apply proposition_8 f g c d EF CD ρ
  euclid_apply proposition_6 a b c d AB CD ρ
  euclid_finish

end Elements.Book11
