import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- 13.8 for one of the lines: `be`, subtending the angle at `a`, is cut by `ac` at `h` in
extreme and mean ratio, and its greater piece `eh` is equal to the side. -/
theorem proposition_8_one : ∀ (a b c d e h : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e ∧ between a h c ∧ between b h e →
    extremeMeanRatio e b h ∧ |(h─b)| < |(e─h)| ∧ |(e─h)| = |(a─b)| := by
  euclid_intros
  -- the circle `ABCDE` about the pentagon [Prop. 4.14]
  euclid_apply (pentagon_circle a b c d e AB BC CD DE EA) as (f, α)
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points b e as BE
  euclid_apply line_from_points a d as AD
  -- `ea`, `ab` equal to `ab`, `bc`, containing equal angles: `bac` is equal to `abe`
  -- [Props. 1.4, 1.5]
  euclid_apply Elements.Book1.proposition_4 a e b b a c EA BE AB AB AC BC
  euclid_apply proposition_5' b a c AB AC BC
  euclid_apply proposition_5' a b e AB BE EA
  -- `ahe` is double `bah` [Prop. 1.32]
  euclid_apply proposition_32 a b h e AB BE AC
  -- `eac` is double `bac`: the circumferences `ed`, `dc`, `cb` are equal [Prop. 3.28],
  -- and so are the angles `ead`, `dac`, `cab` standing on them [Prop. 3.27]
  euclid_apply Elements.Book3.proposition_28 c b d c f f BC CD α α
  euclid_apply Elements.Book3.proposition_28 d c e d f f CD DE α α
  euclid_apply Elements.Book3.arc_side c b f a BC α
  euclid_apply Elements.Book3.arc_side d c f a CD α
  euclid_apply Elements.Book3.arc_side e d f a DE α
  euclid_apply Elements.Book3.proposition_27 a c b a d c f f BC CD α α
  euclid_apply Elements.Book3.proposition_27 a d c a e d f f CD DE α α
  euclid_apply sum_angles_onlyif a e c d EA AC
  -- so `hae` is equal to `ahe`, and `he` to `ea`, that is, to `ab` [Prop. 1.6]
  euclid_apply Elements.Book1.proposition_6 e a h EA AC BE
  -- `bea` is equal to `bah`, `abe` common: `abe` is equiangular to `abh` [Prop. 1.32],
  -- and as `eb` to `ba`, so `ab` to `bh` [Prop. 6.4]
  euclid_apply extend_point BE b e as x
  euclid_apply proposition_32 a b e x AB BE EA
  have t₁ : ∠ b:e:a = ∠ b:a:h := by euclid_finish
  have t₂ : ∠ e:b:a = ∠ a:b:h := by euclid_finish
  have t₃ : ∠ e:a:b = ∠ a:h:b := by euclid_finish
  euclid_apply Elements.Book6.proposition_4 e b a a b h BE AB EA AB BE AC
  have h₁ := proposition_16 e b b a a b b h ‹(e─b) ∶ (b─a) ∷ (a─b) ∶ (b─h)›
  -- `ba` is equal to `eh`: as `be` to `eh`, so `eh` to `hb` [Props. 6.16, 6.17]
  have h₂ : |(e─b)| * |(h─b)| = |(e─h)| * |(e─h)| := by
    have q₁ : |(b─a)| = |(e─h)| := by euclid_finish
    have q₂ : |(a─b)| = |(e─h)| := by euclid_finish
    have q₃ : |(b─h)| = |(h─b)| := by euclid_finish
    rw [← q₃, h₁, q₁, q₂]
  have heb : e ≠ b := by euclid_finish
  have heh : e ≠ h := by euclid_finish
  have hhb : h ≠ b := by euclid_finish
  refine ⟨⟨by euclid_finish, proposition_17' e b e h h b ⟨heb, heh, hhb, h₂⟩⟩, ?_,
    by euclid_finish⟩
  -- `be` is greater than `eh`, so `eh` than `hb` [Prop. 5.14]
  have : |(e─h)| + |(h─b)| = |(e─b)| := between_if e h b (by euclid_finish)
  have : 0 < |(h─b)| := by euclid_finish
  have : 0 < |(e─h)| := by euclid_finish
  by_contra hn
  have t₁ : |(e─h)| * |(e─h)| ≤ |(e─h)| * |(h─b)| :=
    mul_le_mul_of_nonneg_left (not_lt.mp hn) (by euclid_finish)
  have t₂ : |(e─h)| * |(h─b)| < |(e─b)| * |(h─b)| :=
    mul_lt_mul_of_pos_right (by linarith) ‹_›
  linarith

/-- If straight lines `ac`, `be` subtend consecutive angles, at `b` and `a`, of an
equilateral and equiangular pentagon, they cut one another at `h` in extreme and mean
ratio, and their greater pieces `ch`, `eh` are equal to the side. The figure turned over,
`baedc`, gives `ac` from `be`. -/
theorem proposition_8 : ∀ (a b c d e h : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e ∧ between a h c ∧ between b h e →
    extremeMeanRatio c a h ∧ extremeMeanRatio e b h ∧ |(c─h)| = |(a─b)| ∧
      |(e─h)| = |(a─b)| := by
  rintro a b c d e h AB BC CD DE EA ⟨hP, hE, hQ, hac, hbe⟩
  obtain ⟨h₁, -, h₂⟩ :=
    proposition_8_one a b c d e h AB BC CD DE EA ⟨hP, hE, hQ, hac, hbe⟩
  -- similarly for `ac`
  obtain ⟨h₃, -, h₄⟩ := proposition_8_one b a e d c h AB EA DE CD BC
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, hbe, hac⟩
  exact ⟨h₃, h₁, by rw [h₄]; euclid_finish, h₂⟩

end Elements.Book13
