import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If the sides of the hexagon `cd` and of the decagon `bc` inscribed in one circle are
laid down straight on, the whole `bd` is cut in extreme and mean ratio at `c`, and the
hexagon's side `dc` is the greater piece. The hexagon's side is the radius
[Prop. 4.15 corr.]. -/
theorem proposition_9 : ∀ (b c d g : Point) (BC : Line) (α : Circle),
    g.isCentre α ∧ DecagonSide α g b c BC ∧ |(c─d)| = |(g─b)| ∧ between b c d →
    extremeMeanRatio d b c ∧ |(c─b)| < |(d─c)| := by
  rintro b c d g BC α ⟨hg, ⟨hb, hc, hBC, hgBC, h10⟩, hcd, hbcd⟩
  -- the centre `E` (`g`) [Prop. 3.1], `BE` drawn across to `A`
  euclid_apply line_from_points b g as BA
  euclid_apply intersection_circle_line_extending_points α BA g b as a
  euclid_apply line_from_points g c as GC
  euclid_apply line_from_points c a as CA
  euclid_apply line_from_points g d as GD
  -- the circumference `ACB` is five times `BC`: `AC` is four times `CB`
  euclid_apply Elements.Book6.semicircle_add g b a c BA α
  have harc : α.arc a c g = 4 * α.arc c b g := by
    rw [Elements.Book3.arc_symm a c g α, Elements.Book3.arc_symm c b g α]
    linarith
  -- as the circumference `AC` to `CB`, so the angle `AEC` to `CEB`: `AEC` is four times
  -- `CEB` [Prop. 6.33]
  euclid_apply Elements.Book6.proposition_33 a c c b g g CA BC α α
  have h₄ : ∠ a:g:c = 4 * ∠ c:g:b :=
    angle_eq_mul_of_arc ‹∡a:g:c ∶ ∡c:g:b ∷ ⌒α:a:c:g ∶ ⌒α:c:b:g› harc
  -- `ebc` is equal to `ecb` [Prop. 1.5]: `aec` is double `ecb` [Prop. 1.32]
  euclid_apply proposition_5' g b c BA BC GC
  euclid_apply proposition_32 c b g a BC BA GC
  -- `ec` is equal to `cd`, the side of the hexagon: `ced` is equal to `cde` [Prop. 1.5],
  -- and `ecb` is double `edc` [Prop. 1.32]
  euclid_apply proposition_5' c g d GC GD BC
  euclid_apply proposition_32 g d c b GD BC GC
  -- so `edc` is equal to `bec`; `ebd` common: `ebd` is equiangular to `ebc`
  euclid_apply extend_point BC b d as x
  euclid_apply proposition_32 g b d x BA BC GD
  have t₁ : ∠ b:d:g = ∠ b:g:c := by euclid_finish
  have t₂ : ∠ d:b:g = ∠ g:b:c := by euclid_finish
  have t₃ : ∠ d:g:b = ∠ g:c:b := by euclid_finish
  -- as `db` to `be`, so `eb` to `bc` [Prop. 6.4]
  euclid_apply Elements.Book6.proposition_4 d b g g b c BC BA GD BA BC GC
  have h₁ := proposition_16 d b b g g b b c ‹(d─b) ∶ (b─g) ∷ (g─b) ∶ (b─c)›
  -- `eb` is equal to `cd`: as `bd` to `dc`, so `dc` to `cb` [Props. 6.16, 6.17]
  have h₂ : |(d─b)| * |(c─b)| = |(d─c)| * |(d─c)| := by
    have q₁ : |(b─g)| = |(d─c)| := by euclid_finish
    have q₂ : |(g─b)| = |(d─c)| := by euclid_finish
    have q₃ : |(b─c)| = |(c─b)| := by euclid_finish
    rw [← q₃, h₁, q₁, q₂]
  have hdb : d ≠ b := by euclid_finish
  have hdc : d ≠ c := by euclid_finish
  have hcb : c ≠ b := by euclid_finish
  refine ⟨⟨by euclid_finish, proposition_17' d b d c c b ⟨hdb, hdc, hcb, h₂⟩⟩, ?_⟩
  -- `bd` is greater than `dc`, so `dc` than `cb` [Prop. 5.14]
  have : |(d─c)| + |(c─b)| = |(d─b)| := between_if d c b (by euclid_finish)
  have : 0 < |(c─b)| := by euclid_finish
  have : 0 < |(d─c)| := by euclid_finish
  by_contra hn
  have t₄ : |(d─c)| * |(d─c)| ≤ |(d─c)| * |(c─b)| :=
    mul_le_mul_of_nonneg_left (not_lt.mp hn) (by euclid_finish)
  have t₅ : |(d─c)| * |(c─b)| < |(d─b)| * |(c─b)| :=
    mul_lt_mul_of_pos_right (by linarith) ‹_›
  linarith

end Elements.Book13
