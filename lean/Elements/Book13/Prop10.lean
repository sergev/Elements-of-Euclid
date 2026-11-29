import Elements.Book13.Lemmas

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book3 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- If an equilateral pentagon is inscribed in a circle, the square on its side is the
squares on the sides of the hexagon and the decagon inscribed in the same circle. The
hexagon's side is the radius `fa` [Prop. 4.15 corr.], `pq` any decagon's side. Euclid
finds that `gb` is double `bm` from `cg` equal to `gd`; here the five circumferences make
the circle (`pentagon_arcs`), and the semicircle `abg` gives `bg`. -/
theorem proposition_10 : ∀ (a b c d e f p q : Point) (AB BC CD DE EA PQ : Line)
    (α : Circle),
    f.isCentre α ∧ pentagon a b c d e AB BC CD DE EA ∧ inscribedPentagon a b c d e α ∧
    equilateralPentagon a b c d e ∧ DecagonSide α f p q PQ →
    |(a─b)| * |(a─b)| = |(f─a)| * |(f─a)| + |(p─q)| * |(p─q)| := by
  rintro a b c d e f p q AB BC CD DE EA PQ α ⟨hf, hP, hI, hE, hp, hq, hPQ, hfPQ, hD⟩
  -- the centre `f` [Prop. 3.1]: within the pentagon, as Prop. 4.13's
  have hQ := pentagon_equiangular a b c d e f AB BC CD DE EA α ⟨hP, hf, hI, hE⟩
  obtain ⟨f', α', hf', hI', s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀⟩ :=
    pentagon_circle a b c d e AB BC CD DE EA ⟨hP, hE, hQ⟩
  have : f'.isCentre α := proposition_9' a b c f' f α (by euclid_finish)
  obtain rfl : f = f' := centre_unique f f' α ⟨hf, this⟩
  -- the circumferences `ab`, `bc`, `cd`, `de`, `ea` are equal [Prop. 3.28], each a fifth
  -- of the circle
  have hu : 5 * α.arc a b f = α.circumference := by
    have := pentagon_arcs a b c d e f AB BC CD DE EA α
      ⟨hP, hI, s₁, s₂, s₈, by euclid_finish, s₅⟩
    have := proposition_28 a b b c f f AB BC α α (by euclid_finish)
    have := proposition_28 b c c d f f BC CD α α (by euclid_finish)
    have := proposition_28 c d d e f f CD DE α α (by euclid_finish)
    have := proposition_28 d e e a f f DE EA α α (by euclid_finish)
    linarith
  -- `fh` perpendicular to `ab`, drawn across to `k`: the circumference `ab` is double
  -- `bk` [Props. 1.5, 1.26, 3.26], and `ak` is the side of the decagon
  obtain ⟨h, k, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := bisect_arc a b f AB α
    ⟨hf, by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
  euclid_apply line_from_points a k as AK
  have hfAK : ¬ f.onLine AK := by euclid_finish
  have hK : 10 * α.arc a k f = α.circumference := by linarith
  -- `fl` perpendicular to `ak`, drawn across to `m`: `ak` is double `km`
  obtain ⟨l, m, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ :=
    bisect_arc a k f AK α ⟨hf, by euclid_finish, h₅, by euclid_finish, hfAK⟩
  euclid_apply line_from_points f b as FB
  euclid_apply line_from_points f k as FK
  euclid_apply line_from_points f l as FL
  -- `af` drawn across to `g`
  euclid_apply line_from_points f a as FA
  euclid_apply intersection_circle_line_extending_points α FA f a as g
  -- the circumference `bm` is `bk` and `km`, three quarters of `ab`; `bg`, with `ab` the
  -- semicircle, is three halves of `ab`: `gb` is double `bm`
  euclid_apply center_add f b k m FB FK α
  euclid_apply semicircle_add f a g b FA α
  have harc : α.arc b g f = 2 * α.arc b m f := by
    rw [arc_symm b k f α, arc_symm k m f α] at *
    linarith
  -- so the angle `gfb` is double `bfm` [Prop. 6.33]
  euclid_apply line_from_points b g as BG
  euclid_apply line_from_points b m as BM
  euclid_apply proposition_33 b g b m f f BG BM α α
  have h₂₁ : ∠ b:f:g = 2 * ∠ b:f:m :=
    angle_eq_mul_of_arc ‹∡b:f:g ∶ ∡b:f:m ∷ ⌒α:b:g:f ∶ ⌒α:b:m:f› harc
  -- and `gfb` is double `fab` [Props. 1.5, 1.32]: `bfn` is equal to `fab`
  euclid_apply proposition_5' f a b FA AB FB
  euclid_apply proposition_32 b a f g AB FA FB
  -- `fm` cuts `ab` at `n`
  euclid_apply intersection_lines FL AB as n
  have hn : between f n l := by euclid_finish
  have hn' : between a n b := by euclid_finish
  -- `abf` is equiangular to `bfn` [Prop. 1.32]: as `ab` to `bf`, so `fb` to `bn`
  -- [Prop. 6.4], and the rectangle on `ab`, `bn` is the square on `bf` [Prop. 6.17]
  euclid_apply proposition_32 f b n a FB AB FL
  have t₁ : ∠ b:a:f = ∠ b:f:n := by euclid_finish
  have t₂ : ∠ a:b:f = ∠ f:b:n := by euclid_finish
  have t₃ : ∠ a:f:b = ∠ f:n:b := by euclid_finish
  euclid_apply Elements.Book6.proposition_4 a b f f b n AB FB FA FB AB FL
  have r₁ := proposition_16 a b b f f b b n ‹(a─b) ∶ (b─f) ∷ (f─b) ∶ (b─n)›
  -- `al` is equal to `lk`, `ln` common and at right angles: `kn` is equal to `an`, and
  -- `lkn` to `lan` [Prop. 1.4]; `lan` is equal to `kbn` [Props. 3.29, 1.5]
  euclid_apply line_from_points k n as KN
  euclid_apply line_from_points k b as KB
  euclid_apply Elements.Book1.proposition_4 l a n l k n AK AB FL AK KN FL
  euclid_apply proposition_5' k a b AK AB KB
  -- the angle at `a` common: `kba` is equiangular to `kna` [Prop. 1.32]: as `ba` to
  -- `ak`, so `ka` to `an` [Prop. 6.4], the rectangle on `ba`, `an` the square on `ak`
  euclid_apply extend_point AB a b as x
  euclid_apply proposition_32 k a b x AK AB KB
  euclid_apply extend_point AK a k as y
  euclid_apply proposition_32 n a k y AB AK KN
  have t₄ : ∠ b:a:k = ∠ k:a:n := by euclid_finish
  have t₅ : ∠ a:b:k = ∠ a:k:n := by euclid_finish
  have t₆ : ∠ a:k:b = ∠ a:n:k := by euclid_finish
  euclid_apply Elements.Book6.proposition_4 a b k a k n AB KB AK AK KN AB
  have r₂ := proposition_16 k a a b n a a k ‹(k─a) ∶ (a─b) ∷ (n─a) ∶ (a─k)›
  -- the rectangles on `ab`, `bn` and `ba`, `an` are the square on `ba` [Prop. 2.2]
  have r₃ := Elements.Book2.proposition_2 a b n hn'
  -- `bf` is the side of the hexagon [Prop. 4.15 corr.], `ak`, like `pq`, of the decagon
  -- [Prop. 3.29]
  have r₄ : α.arc a k f = α.arc p q f := by linarith
  have r₅ := Elements.Book3.proposition_29 a k p q f f AK PQ α α
    ⟨hf, hf, by euclid_finish, h₅, hp, hq, by euclid_finish, by euclid_finish,
      by euclid_finish, hfAK, hfPQ, r₄⟩
  have q₁ : |(b─f)| = |(f─a)| := by euclid_finish
  have q₂ : |(f─b)| = |(f─a)| := by euclid_finish
  have q₃ : |(k─a)| = |(a─k)| := by euclid_finish
  have q₄ : |(n─a)| = |(a─n)| := by euclid_finish
  have q₅ : |(b─a)| = |(a─b)| := by euclid_finish
  rw [q₁, q₂] at r₁
  rw [q₃, q₄] at r₂
  rw [q₅] at r₃
  rw [← r₅]
  linarith

end Elements.Book13
