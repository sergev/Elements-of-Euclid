import Elements.Book11.Prop09

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If two straight lines `ba`, `bc` joined to one another are parallel to two straight
lines `ed`, `ef` joined to one another, not in the same plane, they contain equal angles.
`AB`, `DE` are in the plane `τ`, `BC`, `EF` in `σ`; the parallels point the same way:
`a`, `d` on one side of `σ`, `c`, `f` on one side of `τ`, as in Euclid's figure. -/
theorem proposition_10 : ∀ (a b c d e f : Space.Point) (AB BC DE EF : Space.Line)
    (τ σ : Space.Plane),
    a.onLine AB ∧ b.onLine AB ∧ b.onLine BC ∧ c.onLine BC ∧ d.onLine DE ∧ e.onLine DE ∧
    e.onLine EF ∧ f.onLine EF ∧ a ≠ b ∧ c ≠ b ∧ d ≠ e ∧ f ≠ e ∧
    AB.inPlane τ ∧ DE.inPlane τ ∧ BC.inPlane σ ∧ EF.inPlane σ ∧
    (∀ p : Space.Point, p.onLine AB → ¬ p.onLine DE) ∧
    (∀ p : Space.Point, p.onLine BC → ¬ p.onLine EF) ∧
    a.sameSide d σ ∧ c.sameSide f τ → Space.angle a b c = Space.angle d e f := by
  rintro a b c d e f AB BC DE EF τ σ
    ⟨ha, hb, hb', hc, hd, he, he', hf, hab, hcb, hde, hfe, hAB, hDE, hBC, hEF, hAD, hBE,
      had, hcf⟩
  have hbe : b ≠ e := fun h => hAD b hb (h ▸ he)
  have haD := hAD a ha
  have hcE := hBE c hc
  -- `ed`, `ef` cut off equal to `ba`, `bc`
  euclid_apply Space.pull_point a τ as a'
  euclid_apply Space.pull_point b τ as b'
  euclid_apply Space.pull_point d τ as d'
  euclid_apply Space.pull_point e τ as e'
  euclid_apply Space.pull_line DE τ as DE'
  euclid_apply Elements.Book6.lay_on_ray e' d' b' a' DE' as d₁'
  euclid_apply Space.push_point d₁' τ as d₁
  euclid_apply Space.pull_point c σ as c''
  euclid_apply Space.pull_point b σ as b''
  euclid_apply Space.pull_point e σ as e''
  euclid_apply Space.pull_point f σ as f''
  euclid_apply Space.pull_line EF σ as EF''
  euclid_apply Elements.Book6.lay_on_ray e'' f'' b'' c'' EF'' as f₁''
  euclid_apply Space.push_point f₁'' σ as f₁
  euclid_apply Space.line_from_points b e as BE
  euclid_apply Space.line_from_points a d₁ as AD
  euclid_apply Space.line_from_points c f₁ as CF
  euclid_apply Space.line_from_points a c as AC
  euclid_apply Space.line_from_points d₁ f₁ as DF
  euclid_apply same_side_on_ray d₁ e d DE σ
  euclid_apply same_side_on_ray f₁ e f EF τ
  -- `ad` equal and parallel to `be` [Prop. 1.33]
  euclid_apply Space.pull_line AB τ as AB'
  euclid_apply Space.pull_line AD τ as AD'
  euclid_apply Space.pull_line BE τ as BE'
  euclid_apply pull_parallel AB DE AB' DE' τ
  euclid_apply pull_same_side a d₁ BE a' d₁' BE' τ σ
  euclid_apply Elements.Book1.proposition_33 a' b' d₁' e' AB' DE' AD' BE'
  euclid_apply push_parallel AD BE AD' BE' τ
  -- so is `cf` [Prop. 1.33]
  euclid_apply Space.pull_line BC σ as BC''
  euclid_apply Space.pull_line CF σ as CF''
  euclid_apply Space.pull_line BE σ as BE''
  euclid_apply pull_parallel BC EF BC'' EF'' σ
  euclid_apply pull_same_side c f₁ BE c'' f₁'' BE'' σ τ
  euclid_apply Elements.Book1.proposition_33 c'' b'' f₁'' e'' BC'' EF'' CF'' BE''
  euclid_apply push_parallel CF BE CF'' BE'' σ
  have hlen : Space.dist a d₁ = Space.dist c f₁ := by
    have : Space.dist a d₁ = Space.dist b e := by euclid_finish
    have : Space.dist c f₁ = Space.dist b e := by euclid_finish
    linarith
  -- `ad`, `cf` are parallel [Prop. 11.9] and equal
  obtain ⟨ρ, hADρ, hCFρ, hpar⟩ := proposition_9 AD CF BE τ σ (by euclid_finish)
  -- `ac` joins them: equal to `df` [Prop. 1.33]. `a`, `c` are on one side of the plane
  -- through `d`, `e`, `f`, which `ab`, `bc` don't meet. -- Missed by Euclid.
  obtain ⟨ω, hdω, heω, hfω⟩ := Space.plane_from_points d₁ e f₁
  euclid_apply same_side_of_no_meet a b AB DE τ ω
  euclid_apply same_side_of_no_meet c b BC EF σ ω
  euclid_apply Space.pull_point a ρ as a₃
  euclid_apply Space.pull_point c ρ as c₃
  euclid_apply Space.pull_point d₁ ρ as d₃
  euclid_apply Space.pull_point f₁ ρ as f₃
  euclid_apply Space.pull_line AD ρ as AD₃
  euclid_apply Space.pull_line CF ρ as CF₃
  euclid_apply Space.pull_line AC ρ as AC₃
  euclid_apply Space.pull_line DF ρ as DF₃
  euclid_apply pull_parallel AD CF AD₃ CF₃ ρ
  euclid_apply pull_same_side a c DF a₃ c₃ DF₃ ρ ω
  euclid_apply Elements.Book1.proposition_33 a₃ d₃ c₃ f₃ AD₃ CF₃ AC₃ DF₃
  -- the angles `abc`, `def` are equal [Prop. 1.8]
  euclid_apply proposition_1_8 b a c e d₁ f₁ AB AC BC DE DF EF
  euclid_apply angle_same_ray f e d₁ d DE
  euclid_apply angle_same_ray d₁ e f₁ f EF
  euclid_finish

end Elements.Book11
