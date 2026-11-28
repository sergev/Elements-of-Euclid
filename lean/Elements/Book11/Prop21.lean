import Elements.Book11.Prop20

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- A solid angle is contained by plane angles together less than four right angles.
Fitzpatrick's note: Euclid proves it for a solid angle `a` contained by three plane
angles `bac`, `cad`, `dab`, and so is it stated here. -/
theorem proposition_21 : ∀ (a b c d : Space.Point), SolidAngle a b c d →
    Space.angle b a c + Space.angle c a d + Space.angle d a b < ∟ + ∟ + ∟ + ∟ := by
  intro a b c d h
  -- the solid angles at `b`, `c`, `d`: any two plane angles greater than the third
  -- [Prop. 11.20]
  have hb := proposition_20_lemma b c d a h.swap₀.swap₁.swap₂
  have hc := proposition_20_lemma c b d a h.swap₁.swap₀.swap₁.swap₂
  have hd := proposition_20_lemma d c b a h.swap₂.swap₁.swap₀.swap₁.swap₂.swap₁
  -- the angles of the triangles `bcd`, `abc`, `acd`, `adb` make two right angles each
  -- [Prop. 1.32]
  have hab := h.ne
  have hac := h.swap₁.ne
  have had := h.swap₂.swap₁.ne
  have hbc := h.swap₀.swap₁.ne
  have hbd := h.swap₀.swap₂.swap₁.ne
  have hcd := h.swap₁.swap₀.swap₂.swap₁.ne
  obtain ⟨AB, haAB, hbAB⟩ := Space.line_from_points a b hab
  obtain ⟨AC, haAC, hcAC⟩ := Space.line_from_points a c hac
  obtain ⟨AD, haAD, hdAD⟩ := Space.line_from_points a d had
  obtain ⟨BC, hbBC, hcBC⟩ := Space.line_from_points b c hbc
  obtain ⟨BD, hbBD, hdBD⟩ := Space.line_from_points b d hbd
  obtain ⟨CD, hcCD, hdCD⟩ := Space.line_from_points c d hcd
  have := h.off_line AB haAB hbAB
  have := h.swap₂.off_line AB haAB hbAB
  have := h.swap₁.swap₂.off_line AC haAC hcAC
  have := h.swap₀.swap₁.swap₂.off_line BC hbBC hcBC
  have t₁ := proposition_1_32 b c d BC CD BD (by euclid_finish)
  have t₂ := proposition_1_32 a b c AB BC AC (by euclid_finish)
  have t₃ := proposition_1_32 a c d AC CD AD (by euclid_finish)
  have t₄ := proposition_1_32 a d b AD BD AB (by euclid_finish)
  euclid_finish

end Elements.Book11
