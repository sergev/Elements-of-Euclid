import Elements.Book13.Prop01
import Elements.Book13.Prop08

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- In an equilateral and equiangular pentagon with `f` equidistant from `a`, `b`, `c`,
`e` and within the angles at `a`, `b`, the straight line `bf` cuts the diagonal `ac` at
right angles at its middle `m`, and `m` falls between `b` and `f`: the angle `baf`, half
the pentagon's angle, is three fifths of a right angle, `bac` two fifths [Props. 1.8,
1.32, 1.4, 1.13]. Missed by Euclid. -/
theorem diagonal_foot : ∀ (a b c d e f : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e ∧ |(f─a)| = |(f─b)| ∧ |(f─b)| = |(f─c)| ∧
    |(f─a)| = |(f─e)| ∧ f.sameSide c AB ∧ f.sameSide a BC ∧ f.sameSide d EA →
    ∃ m : Point, between a m c ∧ between b m f ∧ |(a─m)| = |(m─c)| ∧ ∠ a:m:f = ∟ ∧
      ∠ b:m:a = ∟ := by
  euclid_intros
  have hθ := pentagon_angles a b c d e AB BC CD DE EA (by euclid_finish)
  euclid_apply line_from_points f a as FA
  euclid_apply line_from_points f b as FB
  euclid_apply line_from_points f c as FC
  euclid_apply line_from_points f e as FE
  euclid_apply line_from_points a c as AC
  -- `fb` bisects the angle at `b`, `fa` that at `a` [Prop. 1.8]
  have : ¬ f.onLine AB := by euclid_finish
  have : f ≠ b := by euclid_finish
  have : ¬ a.onLine FB := by euclid_finish
  euclid_apply Elements.Book1.proposition_8 b a f b c f AB FA FB BC FC FB
  euclid_apply Elements.Book1.proposition_8 a b f a e f AB FB FA EA FE FA
  euclid_apply sum_angles_onlyif a e b f EA AB
  -- `bac` is equal to `bca` [Prop. 1.5]
  euclid_apply Elements.Book1.proposition_5' b a c AB AC BC
  euclid_apply extend_point AB b a as x
  euclid_apply Elements.Book1.proposition_32 c b a x BC AB AC
  have t₁ : ∠ f:a:b = ∠ e:a:f := by euclid_finish
  have t₂ : ∠ e:a:b = ∠ e:a:f + ∠ f:a:b := by euclid_finish
  have t₃ : ∠ c:b:a = ∠ a:b:c := by euclid_finish
  have t₄ : ∠ a:c:b = ∠ b:a:c := by euclid_finish
  have t₅ : ∠ c:b:a + ∠ b:a:c + ∠ a:c:b = ∟ + ∟ := by euclid_finish
  have h₁ : 5 * ∠ f:a:b = 3 * ∟ := by linarith
  have h₂ : 5 * ∠ b:a:c = 2 * ∟ := by linarith
  have hR : (0 : ℝ) < ∟ := by euclid_finish
  -- `bf` cuts `ac` at `m`
  euclid_apply triple_incidence_1 AB FB BC b a f c
  euclid_apply intersection_lines_opposing a c FB AC
  euclid_apply intersection_lines FB AC as m
  -- `m` falls between `b` and `f`: else `f` would be within the angle `bac`, and `baf`
  -- less than `bac`
  have hm : between b m f := by
    have : b ≠ m := by euclid_finish
    have : m ≠ f := by
      intro hmf
      subst hmf
      have : ∠ m:a:b = ∠ b:a:c := by euclid_finish
      linarith
    rcases between_points b m f FB (by euclid_finish) with h | h | h
    · exact h
    · exfalso
      euclid_finish
    · exfalso
      euclid_apply sum_angles_onlyif a b c f AB AC
      have : ∠ b:a:c = ∠ f:a:b + ∠ f:a:c := by euclid_finish
      have : 0 ≤ ∠ f:a:c := by euclid_finish
      linarith
  -- `ba`, `bm` equal to `bc`, `bm`, the angles at `b` equal: `am` is equal to `mc`, and
  -- the angles at `m` right [Props. 1.4, 1.13]
  euclid_apply Elements.Book1.proposition_4 b a m b c m AB AC FB BC AC FB
  euclid_apply Elements.Book1.proposition_13 b m a c FB AC
  euclid_apply Elements.Book1.proposition_13 a m f b AC FB
  use m
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The diagonal `ac` of a regular pentagon is cut in extreme and mean ratio, its greater
piece the side [Prop. 13.8]; with half of it, `cm`, added, the square on the whole is
five times the square on `cm` [Prop. 13.1]. -/
theorem diagonal_five : ∀ (a b c d e m : Point) (AB BC CD DE EA : Line),
    pentagon a b c d e AB BC CD DE EA ∧ equilateralPentagon a b c d e ∧
    equiangularPentagon a b c d e ∧ between a m c ∧ |(a─m)| = |(m─c)| →
    (|(a─b)| + |(c─m)|) * (|(a─b)| + |(c─m)|) = 5 * (|(c─m)| * |(c─m)|) := by
  rintro a b c d e m AB BC CD DE EA ⟨hP, hE, hQ, hm, hm'⟩
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points b e as BE
  euclid_apply intersection_lines BE AC as p
  euclid_apply extend_point AC a c as z
  euclid_apply lay_on_ray c z c m AC as w
  obtain ⟨hp, -, hcp, -⟩ := proposition_8 a b c d e p AB BC CD DE EA
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish⟩
  have h₅ := proposition_1 c a p w ⟨hp, by euclid_finish, by euclid_finish⟩
  have r₁ : |(p─w)| = |(c─p)| + |(c─w)| := by
    have := between_if p c w (by euclid_finish)
    have : |(p─c)| = |(c─p)| := by euclid_finish
    linarith
  have : |(w─c)| = |(c─m)| := by euclid_finish
  have : |(c─w)| = |(c─m)| := by euclid_finish
  rw [hcp] at r₁
  rw [r₁] at h₅
  rw [‹|(w─c)| = |(c─m)|›, ‹|(c─w)| = |(c─m)|›] at h₅
  exact h₅

/-- The order of the points on the diameter `bh`: `b`, `m`, `f`, `k`, `k₁`, `h`. -/
theorem order_on_diameter : ∀ (b m f k k₁ h : Point),
    between b m f ∧ between h f b ∧ between f k₁ h ∧ between f k k₁ →
    between m f k ∧ between b f k := by
  euclid_intros
  constructor <;> euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- The figure of 13.11 as lengths: `bf` drawn across to `h`, `fk` a quarter of `fa` on
`fh`, `bf` cutting `ac` at `m`. The square on `mk` is five times that on `kf`, and the
square on `ab` is the rectangle on `hb`, `bm`. -/
theorem proposition_11_figure : ∀ (a b c d e f : Point) (AB BC CD DE EA : Line)
    (α : Circle),
    f.isCentre α ∧ pentagon a b c d e AB BC CD DE EA ∧ inscribedPentagon a b c d e α ∧
    equilateralPentagon a b c d e →
    ∃ h k m : Point, b ≠ h ∧ b ≠ m ∧ m ≠ k ∧ k ≠ f ∧ b ≠ k ∧
      |(b─h)| = |(f─a)| + |(f─a)| ∧ |(f─k)| + |(f─k)| + |(f─k)| + |(f─k)| = |(f─a)| ∧
      |(b─m)| + |(m─k)| = |(b─k)| ∧ |(b─k)| = |(f─a)| + |(f─k)| ∧
      |(m─k)| * |(m─k)| = 5 * (|(k─f)| * |(k─f)|) ∧
      |(a─b)| * |(a─b)| = |(h─b)| * |(b─m)| := by
  rintro a b c d e f AB BC CD DE EA α ⟨hf, hP, hI, hE⟩
  -- the centre `f` [Prop. 3.1], within the pentagon, as Prop. 4.13's
  have hQ := pentagon_equiangular a b c d e f AB BC CD DE EA α ⟨hP, hf, hI, hE⟩
  obtain ⟨f', α', hf', hI', s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀⟩ :=
    pentagon_circle a b c d e AB BC CD DE EA ⟨hP, hE, hQ⟩
  have : f'.isCentre α := Elements.Book3.proposition_9' a b c f' f α (by euclid_finish)
  obtain rfl : f = f' := centre_unique f f' α ⟨hf, this⟩
  -- `bf` cuts `ac` at right angles at its middle `m`, and so `ef` cuts `ad` at `m'`
  obtain ⟨m, m₁, m₂, m₃, m₄, m₅⟩ := diagonal_foot a b c d e f AB BC CD DE EA
    ⟨hP, hE, hQ, by euclid_finish, by euclid_finish, by euclid_finish, s₁, s₂, s₅⟩
  have h₅ := diagonal_five a b c d e m AB BC CD DE EA ⟨hP, hE, hQ, m₁, m₃⟩
  obtain ⟨m', n₁, n₂, -, -, -⟩ := diagonal_foot a e d c b f EA DE CD BC AB
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish, by euclid_finish, s₅, by euclid_finish, s₁⟩
  euclid_apply line_from_points f a as FA
  euclid_apply line_from_points f b as FB
  euclid_apply line_from_points f c as FC
  euclid_apply line_from_points f d as FD
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points a d as AD
  -- the diagonals `ac`, `ad` are equal [Prop. 1.4], and `af` bisects the angle `cad`
  -- [Prop. 1.8]
  euclid_apply Elements.Book1.proposition_4 b a c e a d AB AC BC EA AD DE
  euclid_apply Elements.Book1.proposition_8 a c f a d f AC FC FA AD FD FA
  -- `af` cuts `cd` at `l`, at right angles, and `cd` is double `cl` [Prop. 1.4]
  euclid_apply triple_incidence_1 AC FA AD a c f d
  euclid_apply intersection_lines_opposing c d FA CD
  euclid_apply intersection_lines FA CD as l
  euclid_apply Elements.Book1.proposition_4 a c l a d l AC CD FA AD CD FA
  euclid_apply Elements.Book1.proposition_13 a l c d FA CD
  -- `alc` is equal to `amf`, `lac` common: `acl` is equiangular to `amf` [Prop. 1.32],
  -- and as `lc` to `ca`, so `mf` to `fa` [Prop. 6.4]
  euclid_apply extend_point AC c a as x
  euclid_apply Elements.Book1.proposition_32 l c a x CD AC FA
  euclid_apply extend_point AC m a as y
  euclid_apply Elements.Book1.proposition_32 f m a y FB AC FA
  have t₁ : ∠ c:a:l = ∠ f:a:m := by euclid_finish
  have t₂ : ∠ a:c:l = ∠ a:f:m := by euclid_finish
  have t₃ : ∠ a:l:c = ∠ a:m:f := by euclid_finish
  euclid_apply Elements.Book6.proposition_4 a c l a f m AC CD FA FA FB AC
  have r₁ := proposition_16 a c c l a f f m ‹(a─c) ∶ (c─l) ∷ (a─f) ∶ (f─m)›
  -- `bf` drawn across to `h`; `fk` the fourth part of `af` [Prop. 1.10]
  euclid_apply intersection_circle_line_extending_points α FB f b as h
  euclid_apply Elements.Book1.proposition_10 f h FB as k₁
  euclid_apply Elements.Book1.proposition_10 f k₁ FB as k
  -- the angle `bah` in the semicircle is right [Prop. 3.31]: `abh` is equiangular to
  -- `abm`, and as `hb` to `ba`, so `ab` to `bm` [Props. 6.8, 6.4]
  euclid_apply Elements.Book3.proposition_31 a b h f FB α
  euclid_apply line_from_points a h as AH
  euclid_apply extend_point AB a b as v
  euclid_apply Elements.Book1.proposition_32 h a b v AH AB FB
  euclid_apply Elements.Book1.proposition_32 a b m f AB FB AC
  have t₄ : ∠ h:b:a = ∠ a:b:m := by euclid_finish
  have t₅ : ∠ b:a:h = ∠ b:m:a := by euclid_finish
  have t₆ : ∠ b:h:a = ∠ b:a:m := by euclid_finish
  euclid_apply Elements.Book6.proposition_4 h b a a b m FB AB AH AB FB AC
  have r₃ := proposition_16 h b b a a b b m ‹(h─b) ∶ (b─a) ∷ (a─b) ∶ (b─m)›
  -- the lengths: `dc` is double `lc`, `ca` double `cm`, `fa` four times `fk`
  have q₁ : |(c─l)| + |(c─l)| = |(a─b)| := by euclid_finish
  have q₂ : |(a─c)| = |(c─m)| + |(c─m)| := by euclid_finish
  have q₃ : |(f─k)| + |(f─k)| + |(f─k)| + |(f─k)| = |(f─a)| := by euclid_finish
  obtain ⟨b₁, b₂⟩ := order_on_diameter b m f k k₁ h
    ⟨m₂, by euclid_finish, by euclid_finish, by euclid_finish⟩
  have q₄ : |(m─k)| = |(f─m)| + |(f─k)| := by
    have := between_if m f k b₁
    have : |(m─f)| = |(f─m)| := by euclid_finish
    linarith
  have q₅ : |(a─f)| = |(f─a)| := by euclid_finish
  have q₆ : |(k─f)| = |(f─k)| := by euclid_finish
  have hw : 0 < |(c─m)| := by euclid_finish
  -- as `dc` to `cm`, so `mf` to `fk`; via composition, as `dc`, `cm` to `cm`, so `mk` to
  -- `kf` [Prop. 5.18], and so their squares: the square on `mk` is five times that on
  -- `kf`
  have r₄ : |(m─k)| * |(c─m)| = |(f─k)| * (|(a─b)| + |(c─m)|) := by
    rw [q₄]
    have e : (|(c─m)| + |(c─m)|) * |(f─m)| = |(c─l)| * (4 * |(f─k)|) := by
      rw [← q₂]; rw [q₅] at r₁; rw [r₁, ← q₃]; ring
    have : |(c─m)| * |(f─m)| = |(a─b)| * |(f─k)| := by
      linear_combination (1 / 2 : ℝ) * e + |(f─k)| * q₁
    linarith
  have r₅ : |(m─k)| * |(m─k)| = 5 * (|(k─f)| * |(k─f)|) := by
    rw [q₆]
    have : (|(m─k)| * |(c─m)|) * (|(m─k)| * |(c─m)|) =
        (5 * (|(f─k)| * |(f─k)|)) * (|(c─m)| * |(c─m)|) := by
      rw [r₄]; linear_combination (|(f─k)| * |(f─k)|) * h₅
    have hw2 : 0 < |(c─m)| * |(c─m)| := mul_pos hw hw
    apply mul_right_cancel₀ (ne_of_gt hw2)
    linear_combination this
  refine ⟨h, k, m, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, q₃, by euclid_finish, by euclid_finish, r₅, ?_⟩
  have : |(b─a)| = |(a─b)| := by euclid_finish
  rw [this] at r₃
  linarith

open Elements.Book5 Elements.Book10 in
set_option maxHeartbeats 4000000 in
/-- If an equilateral pentagon is inscribed in a circle with a rational diameter, the side
of the pentagon is minor. The figure is System E's (`proposition_11_figure`), the lines
Book 10's: `bk`, `km` are rational and commensurable in square only, `mb` a fourth
apotome, and the square on `ab` the rectangle on the rational `hb` and `bm` [Prop.
10.94]. -/
theorem proposition_11 : ∀ (ρ : Length) (a b c d e f : Point) (AB BC CD DE EA : Line)
    (α : Circle) (hab : a ≠ b) (hd : 0 < |(f─a)| + |(f─a)|),
    f.isCentre α ∧ pentagon a b c d e AB BC CD DE EA ∧ inscribedPentagon a b c d e α ∧
    equilateralPentagon a b c d e → Rational ρ ⟨|(f─a)| + |(f─a)|, hd⟩ →
    Minor ρ (Length.of a b hab) := by
  intro ρ a b c d e f AB BC CD DE EA α hab hd hF hρ
  obtain ⟨h, k, m, hbh, hbm, hmk, hkf, hbk, e₁, e₂, e₃, e₄, e₅, e₆⟩ :=
    proposition_11_figure a b c d e f AB BC CD DE EA α hF
  have q₁ := segment_symmetric k f
  have q₂ := segment_symmetric h b
  set BH := Length.of b h hbh
  set BK := Length.of b k hbk
  set KM := Length.of m k hmk
  set BM := Length.of b m hbm
  set KF := Length.of k f hkf
  set t := |(k─f)|
  have v₁ : BH.val = 8 * t := by show |(b─h)| = _; linarith
  have v₂ : BK.val = 5 * t := by show |(b─k)| = _; linarith
  have v₃ : KM.val * KM.val = 5 * (t * t) := e₅
  have v₄ : BM.val + KM.val = BK.val := e₃
  have ht : 0 < t := by show 0 < |(k─f)|; exact length_pos_of_ne k f hkf
  -- the diameter `bh` is rational, and so `kf`, its eighth, and `bk`, five times `kf`
  have hBH : Rational ρ BH := by
    have : BH = ⟨|(f─a)| + |(f─a)|, hd⟩ := Subtype.ext e₁
    rw [this]; exact hρ
  have hBH' : BH = (8 : ℕ+) • KF := Model.ext (by
    rw [Model.val_mult]; show BH.val = _ * KF.val; rw [v₁]; push_cast; rfl)
  have hBK' : BK = (5 : ℕ+) • KF := Model.ext (by
    rw [Model.val_mult]; show BK.val = _ * KF.val; rw [v₂]; push_cast; rfl)
  have hKF : Rational ρ KF := Rational.of_comm hBH (Commensurable.of_measures ⟨8, hBH'⟩)
  have hBK : Rational ρ BK :=
    Rational.of_comm hKF (Commensurable.of_measures ⟨5, hBK'⟩).symm
  have hBKH : Commensurable BK BH := ⟨KF, ⟨5, hBK'⟩, ⟨8, hBH'⟩⟩
  -- the square on `mk` is five times that on `kf`: rational, and `mk` is rational
  have hsq : sq KM = (5 : ℕ+) • sq KF := Model.ext (by
    rw [Model.val_mult]; show KM.val * KM.val = _; rw [v₃]; push_cast; rfl)
  have hKM : Rational ρ KM := Rational.of_sq (RationalArea.of_comm hKF.sq_rational
    (Commensurable.of_measures ⟨5, hsq⟩).symm)
  -- the square on `bk` is five times that on `km`, not as a square number to a square
  -- number: `bk`, `km` are commensurable in square only [Prop. 10.9]
  have sq4 : Elements.Book7.SquareNumber ((4 : ℕ+) : ℕ) := ⟨2, by decide, rfl⟩
  have hI : InSquareOnly BK KM := by
    refine inSquareOnly_of_ratio (m := 20) (n := 4) ?_ (not_square_ratio_of
      (Or.inr ⟨sq4, by decide, not_square_of_between (k := 4) (by decide) (by decide)⟩))
    rw [proportion_iff_mul]
    show (((20 : ℕ+) : ℕ) : ℝ) * (KM.val * KM.val) =
      (((4 : ℕ+) : ℕ) : ℝ) * (BK.val * BK.val)
    rw [v₃, v₂]; push_cast; ring
  have hlt : KM < BK := by
    show KM.val < BK.val
    have := BM.2
    linarith
  -- `mb` is an apotome [Prop. 10.73]; the square on `bk` exceeds that on `km` by the
  -- square on `n`, as five to four [Prop. 5.19 corr.]: `n` is incommensurable with `bk`
  -- [Prop. 10.9], and `mb` a fourth apotome, `bk` commensurable with `bh` [Def. 10.III.4]
  obtain ⟨n, hn⟩ := Length.exceeds hlt
  have hnv : n.val * n.val = 20 * (t * t) := by
    have : KM.val * KM.val + n.val * n.val = BK.val * BK.val := congrArg Subtype.val hn
    rw [v₃, v₂] at this; linarith
  have hN : ¬ Commensurable n BK := by
    have sq4' : Elements.Book7.SquareNumber ((4 : ℕ+) : ℕ) := sq4
    refine (inSquareOnly_of_ratio (m := 4) (n := 5) ?_ (not_square_ratio_of
      (Or.inl ⟨sq4', by decide, not_square_of_between (k := 2) (by decide)
        (by decide)⟩))).2
    rw [proportion_iff_mul]
    show (((4 : ℕ+) : ℕ) : ℝ) * (BK.val * BK.val) = (((5 : ℕ+) : ℕ) : ℝ) * (n.val * n.val)
    rw [hnv, v₂]; push_cast; ring
  have hFA : FourthApotome ρ BH BM :=
    ⟨BK, KM, ⟨⟨hBK, hKM, hI, hlt⟩, ⟨n, hn, hN⟩, hBKH⟩, Model.ext (by
      rw [Model.val_add]; exact v₄)⟩
  -- the square on `ab` is the rectangle on `hb`, `bm` [Props. 6.8, 6.4]: `ab` is minor
  -- [Prop. 10.94]
  have hsq' : sq (Length.of a b hab) = rect BH BM := Model.ext (by
    show |(a─b)| * |(a─b)| = |(b─h)| * |(b─m)|
    rw [← q₂]; exact e₆)
  exact Elements.Book10.proposition_94 hBH hFA hsq'

end Elements.Book13
