import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If an equilateral triangle is inscribed in a circle, the square on its side is three
times the square on the radius. Euclid: the circumference `be` is a sixth of the circle,
so `be` is the hexagon's side, equal to the radius `de` [Prop. 4.15 corr.]; here the
triangle `bde` is shown equiangular, as in 4.15, its angles two thirds of a right angle
[Props. 1.32, 3.31], and so `be` is equal to `de` [Prop. 1.6]. -/
theorem proposition_12 : ∀ (a b c d : Point) (α : Circle),
    d.isCentre α ∧ inscribedTriangle a b c α ∧ a ≠ b ∧ |(a─b)| = |(b─c)| ∧
    |(b─c)| = |(c─a)| → |(a─b)| * |(a─b)| = 3 * (|(d─a)| * |(d─a)|) := by
  euclid_intros
  have h₀ := length_pos_of_ne a b ‹a ≠ b›
  have hbc : b ≠ c := fun h => by
    have := zero_segment_onlyif b c h
    linarith
  have hca : c ≠ a := fun h => by
    have := zero_segment_onlyif c a h
    linarith
  euclid_apply line_from_points a b as AB
  euclid_apply line_from_points b c as BC
  euclid_apply line_from_points a c as AC
  -- the angles of the equilateral triangle are two thirds of a right angle
  -- [Props. 1.5, 1.32]
  euclid_apply proposition_5' a b c AB BC AC
  euclid_apply proposition_5' b c a BC AC AB
  euclid_apply extend_point BC b c as x
  euclid_apply proposition_32 a b c x AB BC AC
  have h₁ : 3 * ∠ b:a:c = 2 * ∟ := by
    have : ∠ a:c:b = ∠ b:a:c := by euclid_finish
    have : ∠ a:b:c = ∠ b:a:c := by euclid_finish
    have : ∠ a:b:c + ∠ b:c:a + ∠ c:a:b = ∟ + ∟ := by euclid_finish
    have : ∠ b:c:a = ∠ a:c:b := by euclid_finish
    have : ∠ c:a:b = ∠ b:a:c := by euclid_finish
    linarith
  have hR : (0 : ℝ) < ∟ := by
    have : 0 < ∠ b:a:c := by euclid_finish
    linarith
  -- the centre `d` is within the triangle: on a side's far side the angle would be obtuse
  -- [Prop. 3.31]
  have s₁ : d.sameSide c AB := by
    by_contra hn
    by_cases hdAB : d.onLine AB
    · have := Elements.Book3.proposition_31 c a b d AB α (by euclid_finish)
      have : ∠ a:c:b = ∠ b:a:c := by euclid_finish
      linarith
    · have := Elements.Book3.proposition_31'' a b c d AB α (by euclid_finish)
      have : ∠ a:c:b = ∠ b:a:c := by euclid_finish
      linarith
  have s₂ : d.sameSide b AC := by
    by_contra hn
    by_cases hdAC : d.onLine AC
    · have := Elements.Book3.proposition_31 b a c d AC α (by euclid_finish)
      have : ∠ a:b:c = ∠ b:a:c := by euclid_finish
      linarith
    · have := Elements.Book3.proposition_31'' a c b d AC α (by euclid_finish)
      have : ∠ a:b:c = ∠ b:a:c := by euclid_finish
      linarith
  -- `ad` drawn across to `e`; `ad` bisects the angle at `a` [Prop. 1.8]
  euclid_apply line_from_points d a as AE
  euclid_apply line_from_points d b as DB
  euclid_apply line_from_points d c as DC
  euclid_apply intersection_circle_line_extending_points α AE d a as e
  euclid_apply line_from_points b e as BE
  euclid_apply proposition_8 a b d a c d AB DB AE AC DC AE
  euclid_apply sum_angles_onlyif a b c d AB AC
  have h₂ : 3 * ∠ b:a:e = ∟ := by
    have : ∠ b:a:e = ∠ b:a:d := by euclid_finish
    have : ∠ b:a:d = ∠ d:a:c := by euclid_finish
    have : ∠ b:a:c = ∠ b:a:d + ∠ d:a:c := by euclid_finish
    linarith
  -- the angle `abe` in the semicircle is right [Prop. 3.31]: `aeb`, and so `dbe`, are two
  -- thirds of a right angle, and so is `bde` [Props. 1.5, 1.32]: `be` is equal to `de`
  -- [Prop. 1.6]
  euclid_apply Elements.Book3.proposition_31 b a e d AE α
  euclid_apply extend_point AB a b as y
  euclid_apply proposition_32 e a b y AE AB BE
  euclid_apply proposition_5' d b e DB BE AE
  euclid_apply extend_point AE e d as z
  euclid_apply proposition_32 b e d z BE AE DB
  have h₃ : ∠ d:b:e = ∠ b:d:e := by
    have : ∠ a:e:b = ∠ d:e:b := by euclid_finish
    have : ∠ d:b:e = ∠ d:e:b := by euclid_finish
    have : ∠ a:b:e + ∠ b:e:a + ∠ e:a:b = ∟ + ∟ := by euclid_finish
    have : ∠ b:e:d + ∠ e:d:b + ∠ d:b:e = ∟ + ∟ := by euclid_finish
    have : ∠ e:a:b = ∠ b:a:e := by euclid_finish
    have : ∠ b:e:a = ∠ a:e:b := by euclid_finish
    have : ∠ b:e:d = ∠ d:e:b := by euclid_finish
    have : ∠ e:d:b = ∠ b:d:e := by euclid_finish
    have : ∠ a:b:e = ∟ := by euclid_finish
    linarith
  euclid_apply proposition_6 e b d BE DB AE
  -- the square on `ae`, four times that on `ed`, is the squares on `ab`, `be`
  -- [Props. 3.31, 1.47]: the square on `ab` is three times that on `be`, that is, `de`
  euclid_apply proposition_47 b a e AB AE BE
  have u₁ : |(a─e)| = |(d─a)| + |(d─a)| := by euclid_finish
  have u₂ : |(b─e)| = |(d─a)| := by euclid_finish
  have u₃ : |(a─e)| * |(a─e)| = |(a─b)| * |(a─b)| + |(b─e)| * |(b─e)| := by
    euclid_finish
  rw [u₁, u₂] at u₃
  linarith

end Elements.Book13
