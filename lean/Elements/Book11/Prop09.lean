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
  -- `gh` at right angles to `EF` in the plane through `EF`, `AB`, meeting `AB` at `b`
  euclid_apply Space.pull_line EF π as EF'
  euclid_apply Space.pull_line AB π as AB'
  euclid_apply line_nonempty EF' as g'
  euclid_apply exists_distincts_points_on_line EF' g' as f'
  euclid_apply extend_point EF' f' g' as z'
  euclid_apply Elements.Book1.proposition_11 f' z' g' EF' as h'
  euclid_apply line_from_points g' h' as GH'
  euclid_apply pull_parallel AB EF AB' EF' π
  euclid_apply Elements.Book6.parallel_meets g' AB' EF' GH'
  euclid_apply intersection_lines AB' GH' as b'
  euclid_apply exists_distincts_points_on_line AB' b' as a'
  euclid_apply Space.push_point g' π as g
  euclid_apply Space.push_point f' π as f
  euclid_apply Space.push_point h' π as h
  euclid_apply Space.push_point b' π as b
  euclid_apply Space.push_point a' π as a
  euclid_apply Space.push_line GH' π as GH
  -- `gk` at right angles to `EF` in the plane through `EF`, `CD`, meeting `CD` at `d`
  euclid_apply Space.pull_point g σ as g''
  euclid_apply Space.pull_point f σ as f''
  euclid_apply Space.pull_line EF σ as EF''
  euclid_apply Space.pull_line CD σ as CD''
  euclid_apply extend_point EF'' f'' g'' as y''
  euclid_apply Elements.Book1.proposition_11 f'' y'' g'' EF'' as k''
  euclid_apply line_from_points g'' k'' as GK''
  euclid_apply pull_parallel CD EF CD'' EF'' σ
  euclid_apply Elements.Book6.parallel_meets g'' CD'' EF'' GK''
  euclid_apply intersection_lines CD'' GK'' as d''
  euclid_apply exists_distincts_points_on_line CD'' d'' as c''
  euclid_apply Space.push_point k'' σ as k
  euclid_apply Space.push_point d'' σ as d
  euclid_apply Space.push_point c'' σ as c
  euclid_apply Space.push_line GK'' σ as GK
  -- `EF` is at right angles to the plane through `gh`, `gk` [Prop. 11.4]
  have hbE := hAE b (by euclid_finish)
  have hdE := hCE d (by euclid_finish)
  obtain ⟨ρ, hgρ, hhρ, hkρ⟩ := Space.plane_from_points g h k
  euclid_apply proposition_4 h k g f GH GK ρ
  -- so are `AB` [Prop. 11.8] and `CD`, which are parallel [Prop. 11.6]
  have hp₁ : Parallel EF AB := ⟨π, hEFπ, hAB, fun p h₁ h₂ => hAE p h₂ h₁⟩
  have hp₂ : Parallel EF CD := ⟨σ, hEFσ, hCD, fun p h₁ h₂ => hCE p h₂ h₁⟩
  euclid_apply proposition_8 f g a b EF AB ρ
  euclid_apply proposition_8 f g c d EF CD ρ
  euclid_apply proposition_6 a b c d AB CD ρ
  euclid_finish

end Elements.Book11
