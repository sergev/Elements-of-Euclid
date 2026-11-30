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
  obtain ⟨d₁, hd₁, hd₁e, hn₁, hl₁⟩ := lay_space e d b a DE ⟨he, hd, hde.symm, hab.symm⟩
  obtain ⟨f₁, hf₁, hf₁e, hn₂, hl₂⟩ := lay_space e f b c EF ⟨he', hf, hfe.symm, hcb.symm⟩
  euclid_apply Space.line_from_points b e as BE
  euclid_apply Space.line_from_points a d₁ as AD
  euclid_apply Space.line_from_points c f₁ as CF
  euclid_apply Space.line_from_points a c as AC
  euclid_apply Space.line_from_points d₁ f₁ as DF
  euclid_apply same_side_on_ray d₁ e d DE σ
  euclid_apply same_side_on_ray f₁ e f EF τ
  -- `ad` equal and parallel to `be` [Prop. 1.33], and so is `cf`
  obtain ⟨p₁, l₁⟩ := proposition_1_33 a b d₁ e AB DE AD BE τ σ (by euclid_finish) hAD
  obtain ⟨p₂, l₂⟩ := proposition_1_33 c b f₁ e BC EF CF BE σ τ (by euclid_finish) hBE
  have hlen := l₁.trans l₂.symm
  -- `ad`, `cf` are parallel [Prop. 11.9] and equal
  obtain ⟨ρ, hADρ, hCFρ, hpar⟩ := proposition_9 AD CF BE τ σ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, p₁, p₂⟩
  -- `ac` joins them: equal to `df` [Prop. 1.33]. `a`, `c` are on one side of the plane
  -- through `d`, `e`, `f`, which `ab`, `bc` don't meet. -- Missed by Euclid.
  obtain ⟨ω, hdω, heω, hfω⟩ := Space.plane_from_points d₁ e f₁
  euclid_apply same_side_of_no_meet a b AB DE τ ω
  euclid_apply same_side_of_no_meet c b BC EF σ ω
  obtain ⟨-, l₃⟩ := proposition_1_33 a d₁ c f₁ AD CF AC DF ρ ω (by euclid_finish)
    hpar
  -- the angles `abc`, `def` are equal [Prop. 1.8]
  euclid_apply proposition_1_8 b a c e d₁ f₁ AB AC BC DE DF EF
  euclid_apply angle_same_ray f e d₁ d DE
  euclid_apply angle_same_ray d₁ e f₁ f EF
  euclid_finish

end Elements.Book11
