import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1

set_option maxHeartbeats 4000000 in
/-- 13.7 for consecutive angles: if the angles at `a`, `b`, `c` of an equilateral
pentagon are equal, so is the angle at `e`. -/
theorem proposition_7_consecutive : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    ∠ e:a:b = ∠ a:b:c ∧ ∠ a:b:c = ∠ b:c:d → ∠ d:e:a = ∠ e:a:b := by
  euclid_intros
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points b e as BE
  euclid_apply intersection_lines AC BE as f
  euclid_apply line_from_points f d as FD
  -- the triangles `abc`, `bae`: the base `ac` equal to `be`, `bca` to `bea`, and `abe` to
  -- `cab` [Prop. 1.4]
  euclid_apply proposition_4 b c a a e b BC AC AB EA BE AB
  -- so `af` is equal to `bf` [Prop. 1.6], and the remainder `fc` to `fe`
  euclid_apply proposition_6 f a b AC AB BE
  -- `fc`, `cd` equal to `fe`, `ed`, the base `fd` common: `fcd` equal to `fed`
  -- [Prop. 1.8]
  euclid_apply proposition_8 c f d e f d AC FD CD BE FD DE
  -- the whole `bcd` equal to the whole `aed`
  euclid_apply sum_angles_onlyif c b d a BC CD
  euclid_apply sum_angles_onlyif e a d b EA DE
  euclid_apply equal_angles c a f d d AC CD
  euclid_apply equal_angles e b f d d BE DE
  euclid_finish

set_option maxHeartbeats 4000000 in
/-- 13.7 for angles not consecutive: if the angles at `a`, `c`, `d` of an equilateral
pentagon are equal, so is the angle at `e`. -/
theorem proposition_7_apart : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    ∠ e:a:b = ∠ b:c:d ∧ ∠ b:c:d = ∠ c:d:e → ∠ d:e:a = ∠ e:a:b := by
  euclid_intros
  euclid_apply line_from_points b d as BD
  euclid_apply line_from_points b e as BE
  -- `ba`, `ae` equal to `bc`, `cd`, containing equal angles: the base `be` equal to `bd`,
  -- and `aeb` to `cdb` [Prop. 1.4]
  euclid_apply proposition_4 a b e c b d AB BE EA BC BD CD
  -- `bed` is equal to `bde` [Prop. 1.5]
  euclid_apply proposition_5' b e d BE DE BD
  -- the whole `aed` equal to the whole `cde`
  euclid_apply sum_angles_onlyif e a d b EA DE
  euclid_apply sum_angles_onlyif d c e b CD DE
  euclid_finish

/-- If three angles of an equilateral pentagon, consecutive (`a`, `b`, `c`) or not (`a`,
`c`, `d`), are equal, the pentagon is equiangular. In each case the angle at `e` is shown
equal; then three consecutive angles are equal, and the first case gives the rest. -/
theorem proposition_7 : ∀ (a b c d e : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    ((∠ e:a:b = ∠ a:b:c ∧ ∠ a:b:c = ∠ b:c:d) ∨
      (∠ e:a:b = ∠ b:c:d ∧ ∠ b:c:d = ∠ c:d:e)) →
    equiangularPentagon a b c d e := by
  rintro a b c d e AB BC CD DE EA ⟨hP, hE, h | h⟩
  · have h₁ := proposition_7_consecutive a b c d e AB BC CD DE EA ⟨hP, hE, h⟩
    -- similarly, `cde` with `e`, `a`, `b`
    have h₂ := proposition_7_consecutive e a b c d EA AB BC CD DE
      ⟨by euclid_finish, by euclid_finish, by linarith, h.1⟩
    refine ⟨h.1, h.2, by linarith, by linarith⟩
  · have h₁ := proposition_7_apart a b c d e AB BC CD DE EA ⟨hP, hE, h⟩
    -- `c`, `d`, `e` consecutive: `abc` too
    have h₂ := proposition_7_consecutive c d e a b CD DE EA AB BC
      ⟨by euclid_finish, by euclid_finish, h.2, by linarith⟩
    refine ⟨by linarith, by linarith, h.2, by linarith⟩

end Elements.Book13
