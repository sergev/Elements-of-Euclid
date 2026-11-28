import Elements.Book11.Prop19

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The argument of 11.20 for one angle `bac`: less than `dab`, `cad` together. -/
theorem proposition_20_lemma : ∀ (a b c d : Space.Point), SolidAngle a b c d →
    Space.angle b a c < Space.angle d a b + Space.angle c a d := by
  intro a b c d h
  have hab := h.ne
  have hac := h.swap₁.ne
  have had := h.swap₂.swap₁.ne
  obtain ⟨AB, haAB, hbAB⟩ := Space.line_from_points a b hab
  obtain ⟨AC, haAC, hcAC⟩ := Space.line_from_points a c hac
  obtain ⟨AD, haAD, hdAD⟩ := Space.line_from_points a d had
  have hcAB := h.off_line AB haAB hbAB
  have hdAB := h.swap₂.off_line AB haAB hbAB
  have hdAC := h.swap₁.swap₂.off_line AC haAC hcAC
  have hbAC := h.swap₁.off_line AC haAC hcAC
  have hbAD := h.swap₂.swap₁.off_line AD haAD hdAD
  have hcAD := h.swap₂.swap₁.swap₂.off_line AD haAD hdAD
  have p₁ := (angle_pos c a d AC ⟨haAC, hcAC, hac, hdAC⟩).1
  have p₂ := angle_pos d a b AD ⟨haAD, hdAD, had, hbAD⟩
  -- if `bac` is not the greatest, clear
  by_cases h₁ : Space.angle b a c ≤ Space.angle d a b
  · linarith
  by_cases h₂ : Space.angle b a c ≤ Space.angle c a d
  · linarith
  rw [not_le] at h₁ h₂
  -- in the plane through `bac`, the angle `bae` equal to `dab` [Prop. 1.23]
  obtain ⟨π, haπ, hbπ, hcπ⟩ := Space.plane_from_points a b c
  obtain ⟨σ, haσ, hbσ, hdσ⟩ := Space.plane_from_points a b d
  obtain ⟨a', ha'⟩ := Space.pull_point a π haπ
  obtain ⟨b', hb'⟩ := Space.pull_point b π hbπ
  obtain ⟨c', hc'⟩ := Space.pull_point c π hcπ
  obtain ⟨AB', hAB'⟩ := Space.pull_line AB π (by euclid_finish)
  obtain ⟨AC', hAC'⟩ := Space.pull_line AC π (by euclid_finish)
  obtain ⟨a₁, ha₁⟩ := Space.pull_point a σ haσ
  obtain ⟨b₁, hb₁⟩ := Space.pull_point b σ hbσ
  obtain ⟨d₁, hd₁⟩ := Space.pull_point d σ hdσ
  obtain ⟨AB₁, hAB₁⟩ := Space.pull_line AB σ (by euclid_finish)
  obtain ⟨AD₁, hAD₁⟩ := Space.pull_line AD σ (by euclid_finish)
  obtain ⟨f', hfa, hf | hf, hfang⟩ :=
    Elements.Book1.proposition_23' a' b' a₁ d₁ b₁ c' AB' AD₁ AB₁ (by euclid_finish)
  · exfalso
    obtain ⟨FA', hf', ha''⟩ := line_from_points f' a' hfa
    have := Elements.Book1.not_on_line_of_angle f' a' b' FA' AB'
      ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩
    exact this hf
  -- `ae` cuts `bc` at `g` (the crossbar); `ad` is cut off equal to `ag`
  obtain ⟨BC', hbBC, hcBC⟩ := line_from_points b' c' (by euclid_finish)
  obtain ⟨AF', haAF, hfAF⟩ := line_from_points a' f' hfa.symm
  obtain ⟨g', hgAF, hbgc⟩ :=
    Elements.Book6.crossbar b' a' c' f' AB' AC' BC' AF' (by euclid_finish)
  obtain ⟨g, hg⟩ := Space.push_point g' π
  obtain ⟨d₂₁, hd₂AD, hd₂a, hd₂b, hd₂len⟩ :=
    Elements.Book6.lay_on_ray a₁ d₁ a' g' AD₁ (by euclid_finish)
  obtain ⟨d₂, hd₂⟩ := Space.push_point d₂₁ σ
  have hdπ := h π haπ hbπ hcπ
  have hd₂π : ¬ d₂.onPlane π := by euclid_finish
  have hgang : Space.angle b a g = Space.angle d a b := by euclid_finish
  have e₁ := angle_same_ray b a d₂ d AD (by euclid_finish)
  have e₂ := angle_same_ray c a d₂ d AD (by euclid_finish)
  -- `db` equal to `bg` [Prop. 1.4], so `dc` greater than `gc` [Prop. 1.20], and the angle
  -- `dac` greater than `gac` [Prop. 1.25]
  obtain ⟨BC, hBC⟩ := Space.push_line BC' π
  obtain ⟨AG, hAG⟩ := Space.push_line AF' π
  obtain ⟨DB, hdDB, hbDB⟩ := Space.line_from_points d₂ b (by euclid_finish)
  obtain ⟨DC, hdDC, hcDC⟩ := Space.line_from_points d₂ c (by euclid_finish)
  have := proposition_1_4 a d₂ b a g b AD DB AB AG BC AB (by euclid_finish)
  have := proposition_1_20 d₂ b c DB BC DC (by euclid_finish)
  have hbgc' : Space.dist b c = Space.dist b g + Space.dist g c := by euclid_finish
  have := proposition_1_25 a d₂ c a g c AD DC AC AG BC AC (by euclid_finish)
  -- the angle `bac` is `bag`, `gac` together
  have hsum : Space.angle b a c = Space.angle b a g + Space.angle g a c := by
    euclid_finish
  euclid_finish

/-- If a solid angle at `a` is contained by the three plane angles `bac`, `cad`, `dab`,
any two are greater than the remaining one. -/
theorem proposition_20 : ∀ (a b c d : Space.Point), SolidAngle a b c d →
    Space.angle b a c < Space.angle c a d + Space.angle d a b ∧
    Space.angle c a d < Space.angle d a b + Space.angle b a c ∧
    Space.angle d a b < Space.angle b a c + Space.angle c a d := by
  intro a b c d h
  have h₁ := proposition_20_lemma a b c d h
  have h₂ := proposition_20_lemma a c d b h.swap₁.swap₂
  have h₃ := proposition_20_lemma a d b c h.swap₂.swap₁
  refine ⟨by linarith, by linarith, by linarith⟩

end Elements.Book11
