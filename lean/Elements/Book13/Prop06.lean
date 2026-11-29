import Elements.Book13.Prop01

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book5 Elements.Book6 Elements.Book10

set_option maxHeartbeats 1000000 in
/-- If a rational straight line `ab` is cut in extreme and mean ratio at `c`, each piece
is an apotome: the greater `ac`, and the lesser `cb` a first apotome, relative to `ab`.
The figure is System E's, the lines Book 10's `Length` (`Length.of`). -/
theorem proposition_6 : ∀ (ρ : Length) (a b c : Point) (hab : a ≠ b) (hac : a ≠ c)
    (hcb : c ≠ b), extremeMeanRatio a b c → Rational ρ (Length.of a b hab) →
    Apotome ρ (Length.of a c hac) ∧ Apotome ρ (Length.of c b hcb) ∧
      FirstApotome ρ (Length.of a b hab) (Length.of c b hcb) := by
  intro ρ a b c hab hac hcb hE hρ
  obtain ⟨hb, hp⟩ := hE
  -- `ba` produced, and `ad` made half of `ba`
  euclid_apply line_from_points a b as AB
  euclid_apply (Elements.Book1.proposition_10 a b AB) as m
  euclid_apply extend_point AB b a as y
  euclid_apply (lay_on_ray a y a m AB) as d
  have hda : d ≠ a := by euclid_finish
  have hd : between d a c := by euclid_finish
  have hdc : d ≠ c := by euclid_finish
  have hh : |(a─d)| + |(a─d)| = |(a─b)| := by euclid_finish
  -- the square on `cd` is five times the square on `da` [Prop. 13.1]
  have h₅ := proposition_1 a b c d ⟨⟨hb, hp⟩, hd, hh⟩
  have hcd : c ≠ d := Ne.symm hdc
  set CD := Length.of c d hcd
  set DA := Length.of d a hda
  have q : |(d─a)| = |(a─d)| := by euclid_finish
  have hsq : sq CD = (5 : ℕ+) • sq DA := Model.ext (by
    rw [Model.val_mult]
    show |(c─d)| * |(c─d)| = ((5 : ℕ+) : ℝ) * (|(d─a)| * |(d─a)|)
    rw [h₅]; push_cast; ring)
  -- `da` is rational, being half of the rational `ab`
  have hDA : Rational ρ DA := Rational.of_comm hρ (Commensurable.of_measures ⟨2,
    Model.ext (by
      rw [Model.val_mult]
      show |(a─b)| = ((2 : ℕ+) : ℝ) * |(d─a)|
      rw [q, ← hh]; push_cast; ring)⟩)
  -- the square on `cd` has to that on `da` the ratio of a number to a number: they are
  -- commensurable [Prop. 10.6], and the square on `cd` is rational [Def. 10.4]
  have hCD : Rational ρ CD := Rational.of_sq (RationalArea.of_comm hDA.sq_rational
    (Commensurable.of_measures ⟨5, hsq⟩).symm)
  -- not as a square number to a square number: `cd`, `da` are incommensurable in length
  -- [Prop. 10.9], commensurable in square only
  have hr : Proportion ((20 : ℕ+) : Number) ((4 : ℕ+) : Number) (sq CD) (sq DA) := by
    rw [proportion_iff_mul, hsq, Model.val_mult]
    show (((20 : ℕ+) : ℕ) : ℝ) * _ = (((4 : ℕ+) : ℕ) : ℝ) * (((5 : ℕ+) : ℝ) * _)
    push_cast; ring
  have sq4 : Elements.Book7.SquareNumber ((4 : ℕ+) : ℕ) := ⟨2, by decide, rfl⟩
  have hI : InSquareOnly CD DA := inSquareOnly_of_ratio hr (not_square_ratio_of
    (Or.inr ⟨sq4, by decide, not_square_of_between (k := 4) (by decide) (by decide)⟩))
  have hlt : DA < CD := by
    show |(d─a)| < |(c─d)|
    have : |(d─a)| + |(a─c)| = |(d─c)| := between_if d a c hd
    have : 0 < |(a─c)| := by euclid_finish
    have : |(d─c)| = |(c─d)| := by euclid_finish
    linarith
  -- `ac` is the excess of `cd` over `da`: an apotome [Prop. 10.73]
  have hAC : Apotome ρ (Length.of a c hac) := ⟨CD, DA, ⟨hCD, hDA, hI, hlt⟩, Model.ext (by
    rw [Model.val_add]
    show |(a─c)| + |(d─a)| = |(c─d)|
    have : |(d─a)| + |(a─c)| = |(d─c)| := between_if d a c hd
    have : |(d─c)| = |(c─d)| := by euclid_finish
    linarith)⟩
  -- the rectangle on `ab`, `bc` is the square on `ac` [Def. 6.3, Prop. 6.17]: the square
  -- on the apotome `ac` applied to the rational `ab` makes `bc` the breadth, a first
  -- apotome [Prop. 10.97]
  have hg : rect (Length.of a b hab) (Length.of c b hcb) = sq (Length.of a c hac) :=
    Subtype.ext (proposition_17 a b a c c b hp)
  have hF := Elements.Book10.proposition_97 hAC hρ hg
  obtain ⟨x₁, y₁, ⟨hxy, -, -⟩, hl⟩ := id hF
  exact ⟨hAC, ⟨x₁, y₁, hxy, hl⟩, hF⟩

end Elements.Book13
