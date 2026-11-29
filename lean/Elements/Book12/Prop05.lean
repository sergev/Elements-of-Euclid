import Elements.Book12.Prop04

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- A pyramid is a solid. -/
theorem pyramid_pos {a b c d : Space.Point} (S : SolidAngle d a b c) :
    0 < Space.volume a b c d := by
  obtain ⟨AB, BC, CA, AD, BD, CD, T₁, -⟩ := pyramid_faces a b c d S
  obtain ⟨π, ha, hb, hc⟩ := Space.plane_from_points a b c
  exact Space.volume_pos a b c d AB π ⟨T₁.2.2.1, T₁.1, T₁.2.1,
    S.swap₀.swap₁.swap₂.off_line AB T₁.1 T₁.2.1, ha, hb, hc, fun hd => S π hd ha hb hc⟩

/-- The pyramids left in the pyramid `abcd` cut `n` times, together: twice those left in
the pyramid at `a` (`prismsIn`). -/
noncomputable def leftIn : ℕ → Space.Point → Space.Point → Space.Point → Space.Point → ℝ
  | 0, a, b, c, d => Space.volume a b c d
  | n + 1, a, b, c, d => 2 * leftIn n a (mid a b) (mid a c) (mid a d)

/-- 12.3: a pyramid is its two prisms and twice the pyramid at `a`, which is less than
half the prisms. -/
theorem cut_whole {a b c d : Space.Point} (S : SolidAngle d a b c) :
    Space.volume a b c d =
      prisms₁ a b c d + 2 * Space.volume a (mid a b) (mid a c) (mid a d) ∧
    2 * Space.volume a (mid a b) (mid a c) (mid a d) < prisms₁ a b c d := by
  obtain ⟨h₁, -, -, -, h₅, h₆⟩ := proposition_3 a b c d _ _ _ _ _ _ (mids S)
  have h₁' : Space.volume a (mid a b) (mid a c) (mid a d) =
      Space.volume (mid a d) (mid b d) (mid c d) d := h₁
  have h₅' : Space.volume a b c d = Space.volume a (mid a b) (mid a c) (mid a d) +
      Space.volume (mid a d) (mid b d) (mid c d) d +
      size (prism (mid b d) (mid b c) b (mid a d) (mid a c) (mid a b)) +
      size (prism (mid a c) (mid b c) c (mid a d) (mid b d) (mid c d)) := h₅
  have h₆' : Space.volume a b c d <
      2 * (size (prism (mid b d) (mid b c) b (mid a d) (mid a c) (mid a b)) +
        size (prism (mid a c) (mid b c) c (mid a d) (mid b d) (mid c d))) := h₆
  unfold prisms₁
  constructor <;> linarith

theorem corner_mids {a b c d : Space.Point} (S : SolidAngle d a b c) :
    SolidAngle (mid a d) a (mid a b) (mid a c) := by
  obtain ⟨-, he, -, -, -, hg, -, hh, -⟩ := mids S
  exact corner_solid a b c d _ _ _ ⟨S, he, hg, hh⟩

/-- The pyramid is the prisms of `n` cuts and the pyramids left [C.N. 2]. -/
theorem whole_eq (n : ℕ) : ∀ (a b c d : Space.Point), SolidAngle d a b c →
    Space.volume a b c d = prismsIn n a b c d + leftIn n a b c d := by
  induction n with
  | zero => intro a b c d _; simp [prismsIn, leftIn]
  | succ n ih =>
    intro a b c d S
    have := ih a (mid a b) (mid a c) (mid a d) (corner_mids S)
    have := (cut_whole S).1
    simp only [prismsIn, leftIn]
    linarith

theorem left_pos (n : ℕ) : ∀ (a b c d : Space.Point), SolidAngle d a b c →
    0 < leftIn n a b c d := by
  induction n with
  | zero => intro a b c d S; exact pyramid_pos S
  | succ n ih =>
    intro a b c d S
    have := ih a (mid a b) (mid a c) (mid a d) (corner_mids S)
    simp only [leftIn]
    linarith

/-- The prisms of each cut are more than half the pyramids left by the cut before [Prop.
12.3]. -/
theorem left_step (n : ℕ) : ∀ (a b c d : Space.Point), SolidAngle d a b c →
    ∃ T : ℝ, leftIn (n + 1) a b c d + T = leftIn n a b c d ∧
      leftIn (n + 1) a b c d < T := by
  induction n with
  | zero =>
    intro a b c d S
    obtain ⟨h₁, h₂⟩ := cut_whole S
    exact ⟨prisms₁ a b c d, by simp only [leftIn]; linarith,
      by simp only [leftIn]; linarith⟩
  | succ n ih =>
    intro a b c d S
    obtain ⟨T, h₁, h₂⟩ := ih a (mid a b) (mid a c) (mid a d) (corner_mids S)
    refine ⟨2 * T, ?_, ?_⟩
    · show 2 * leftIn (n + 1) _ _ _ _ + 2 * T = 2 * leftIn n _ _ _ _
      linarith
    · show 2 * leftIn (n + 1) _ _ _ _ < 2 * T
      linarith

/-- Exhaustion: cutting the pyramids left again and again, there is left less than any
given solid `e`, the prisms of each cut being more than half [Props. 12.3, 10.1]. -/
theorem exhaust_pyramid {a b c d : Space.Point} (S : SolidAngle d a b c) (e : ℝ)
    (he : 0 < e) : ∃ n : ℕ, prismsIn (n + 1) a b c d < Space.volume a b c d ∧
      Space.volume a b c d - prismsIn (n + 1) a b c d < e := by
  have result : ∀ n, leftIn (n + 1) a b c d < e →
      ∃ n : ℕ, prismsIn (n + 1) a b c d < Space.volume a b c d ∧
        Space.volume a b c d - prismsIn (n + 1) a b c d < e := by
    intro n hn
    have h₁ := whole_eq (n + 1) a b c d S
    have h₂ := left_pos (n + 1) a b c d S
    exact ⟨n, by linarith, by linarith⟩
  by_cases hlt : e < Space.volume a b c d
  · let x : ℕ → Volume := fun n => Kind.of (leftIn n a b c d) (left_pos n a b c d S)
    have hstep : ∀ n, ∃ t, x (n + 1) + t = x n ∧ x (n + 1) < t := by
      intro n
      obtain ⟨T, h₁, h₂⟩ := left_step n a b c d S
      have hT : 0 < T := by have := left_pos (n + 1) a b c d S; linarith
      refine ⟨Kind.of T hT, ?_, Kind.of_lt.mpr h₂⟩
      show Kind.of _ _ + Kind.of _ _ = Kind.of _ _
      rw [Kind.of_add]
      exact Kind.of_inj.mpr h₁
    obtain ⟨n, hn⟩ := Elements.Book10.proposition_1 (a := x 0) (c := Kind.of e he)
      (Kind.of_lt.mpr hlt) x rfl hstep
    have hn' : leftIn n a b c d < e := Kind.of_lt.mp hn
    cases n with
    | zero => exact absurd hn' (not_lt.mpr hlt.le)
    | succ k => exact result k hn'
  · obtain ⟨T, h₁, h₂⟩ := left_step 0 a b c d S
    have h₃ : leftIn 0 a b c d = Space.volume a b c d := rfl
    exact result 0 (by linarith)

/-- A fourth proportional to two areas and a solid: a fact of the model, as
`Area.fourth`. -/
theorem solid_fourth (p q : Area) (r : Volume) : ∃ s : Volume, Proportion p q r s :=
  Positive.fourth p q r

/--
The first half of 12.5: the base `abc` is not to the base `def` as the pyramid `abcg` to
a solid `W` less than the pyramid `defh`. For if so, let `defh` be cut as in 12.3, and
the pyramids left, and so on, until the pyramids left are less than the excess of `defh`
over `W` [Props. 12.3, 10.1]: the prisms in it are greater than `W`. Let `abcg` be cut
as many times: as base to base, so the prisms in `abcg` to those in `defh` [Prop. 12.4],
so as `abcg` to `W`, so the prisms to the prisms [Prop. 5.11]; the prisms in `defh` are
greater than `W`, so those in `abcg` are greater than the pyramid [Prop. 5.14]: but
less.
-/
theorem proposition_5_less : ∀ (a b c g d e f h : Space.Point) (π ρ : Space.Plane)
    (t : ℝ) (W : Volume), SolidAngle g a b c ∧ SolidAngle h d e f ∧
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ d.onPlane ρ ∧ e.onPlane ρ ∧ f.onPlane ρ ∧
    ApexHeight g π t ∧ ApexHeight h ρ t ∧ tri a b c ∶ tri d e f ∷ pyramid a b c g ∶ W →
    ¬ size W < size (pyramid d e f h) := by
  rintro a b c g d e f h π ρ t W ⟨S, S', ha, hb, hc, hd, he, hf, H, H', hprop⟩ hW
  obtain ⟨n, h₁, h₂⟩ := exhaust_pyramid S' (size (pyramid d e f h) - size W)
    (sub_pos.mpr hW)
  have h₃ : size W < size (prisms (n + 1) d e f h) := by
    have : size (pyramid d e f h) = Space.volume d e f h := rfl
    have : size (prisms (n + 1) d e f h) = prismsIn (n + 1) d e f h := rfl
    linarith
  have h₄ := proposition_4 n a b c g d e f h π ρ t
    ⟨S, S', ha, hb, hc, hd, he, hf, H, H'⟩
  have h₅ : prisms (n + 1) a b c g ∶ prisms (n + 1) d e f h ∷ pyramid a b c g ∶ W :=
    h₄.symm.trans hprop
  have h₆ := h₅.lt_first h₃
  have h₇ := whole_eq (n + 1) a b c g S
  have h₈ := left_pos (n + 1) a b c g S
  have : size (pyramid a b c g) = Space.volume a b c g := rfl
  have : size (prisms (n + 1) a b c g) = prismsIn (n + 1) a b c g := rfl
  linarith

/--
Pyramids of the same height, with triangles as bases, are to one another as their bases.
The pyramids `abcg`, `defh` have the bases `abc`, `def` on the planes `π`, `ρ` and the
apexes `g`, `h`. Let the base `abc` be to the base `def` as the pyramid `abcg` to a solid
`W` (a fourth proportional, a fact of the model). `W` is not less than the pyramid `defh`
(`proposition_5_less`). Nor greater: for then, inversely, the base `def` is to the base
`abc` as `W` to `abcg`, that is, as `defh` to a solid `T` less than `abcg` [Prop. 5.14],
which was shown impossible. So `W` is equal to `defh`.
-/
theorem proposition_5 : ∀ (a b c g d e f h : Space.Point) (π ρ : Space.Plane) (t : ℝ),
    SolidAngle g a b c ∧ SolidAngle h d e f ∧
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ d.onPlane ρ ∧ e.onPlane ρ ∧ f.onPlane ρ ∧
    ApexHeight g π t ∧ ApexHeight h ρ t →
    tri a b c ∶ tri d e f ∷ pyramid a b c g ∶ pyramid d e f h := by
  rintro a b c g d e f h π ρ t ⟨S, S', ha, hb, hc, hd, he, hf, H, H'⟩
  -- the bases and the pyramids are magnitudes
  obtain ⟨hp, hq, -⟩ := proposition_4_lemma a b c g d e f h π ρ t
    ⟨S, S', ha, hb, hc, hd, he, hf, H, H'⟩
  have hr : 0 < size (pyramid a b c g) := pyramid_pos S
  have hs : 0 < size (pyramid d e f h) := pyramid_pos S'
  -- as the base `abc` is to the base `def`, so let the pyramid `abcg` be to `W`
  obtain ⟨W, hW⟩ := solid_fourth (mag (tri a b c) hp) (mag (tri d e f) hq)
    (mag (pyramid a b c g) hr)
  have hprop : tri a b c ∶ tri d e f ∷ pyramid a b c g ∶ W := ⟨hp, hq, hr, W.2, hW⟩
  rcases lt_trichotomy (size W) (size (pyramid d e f h)) with hlt | heq | hgt
  · exact absurd hlt (proposition_5_less a b c g d e f h π ρ t W
      ⟨S, S', ha, hb, hc, hd, he, hf, H, H', hprop⟩)
  · exact Proportional.of_size hprop rfl rfl rfl heq
  · -- as `W` is to `abcg`, so is `defh` to a solid `T` less than `abcg`
    obtain ⟨T, hT⟩ := volume_fourth W (mag (pyramid a b c g) hr)
      (mag (pyramid d e f h) hs)
    have hTlt : size T < size (pyramid a b c g) :=
      (Elements.Book5.proposition_14 hT).1 (show mag (pyramid d e f h) hs < W from hgt)
    have hT' : W ∶ pyramid a b c g ∷ pyramid d e f h ∶ T := ⟨W.2, hr, hs, T.2, hT⟩
    exact absurd hTlt (proposition_5_less d e f h a b c g ρ π t T
      ⟨S', S, hd, he, hf, ha, hb, hc, H', H, hprop.inv.trans hT'⟩)

end Elements.Book12
