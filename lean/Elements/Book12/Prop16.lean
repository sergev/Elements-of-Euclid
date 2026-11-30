import Elements.Book12.Lemmas

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The foot `m` on `oy` of the perpendicular from `x`, with `ox` equal to `oy` and the
angle at `o` acute, falls between `o` and `y` [Props. 1.17, 1.19]. -/
theorem foot_between : ∀ (o y x m : Point) (OY : Line),
    distinctPointsOnLine o y OY ∧ ¬ x.onLine OY ∧ m.onLine OY ∧ m ≠ o ∧
    |(o─y)| = |(o─x)| ∧ ∠ o:m:x = ∟ ∧ ∠ y:o:x < ∟ → between o m y := by
  rintro o y x m OY ⟨⟨hoY, hyY, hoy⟩, hx, hmY, hmo, hr, hm, hθ⟩
  have hmx : m ≠ x := fun h => by subst h; contradiction
  euclid_apply line_from_points m x as MX
  euclid_apply line_from_points o x as OX
  -- the angles of `omx` [Prop. 1.32]: those at `o`, `x` are acute
  have T : formTriangle o m x OY MX OX := by euclid_finish
  have s₁ := Elements.Book6.triangle_angles o m x OY MX OX T
  have p₁ : 0 < ∠ o:x:m := by euclid_finish
  have p₂ : 0 < ∠ m:o:x := by euclid_finish
  -- the hypotenuse `ox` is greater than `om` [Prop. 1.19]
  have h₁ := Elements.Book1.proposition_19 o m x OY MX OX ⟨T, by euclid_finish⟩
  by_cases hmy : m = y
  · subst hmy; exfalso; linarith
  rcases between_points o m y OY ⟨hmo.symm, hmy, hoy.symm, hoY, hmY, hyY⟩
    with h | h | h
  · exact h
  · exfalso
    have := Elements.Book1.proposition_13 x o m y OX OY
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
    euclid_finish
  · euclid_finish

/-- Of two equal straight lines `ox`, `oa` from the centre, that making the less angle
with the radius `oy` (`od`) has its foot `m` (`g`) on it the further from the centre: the
chords `yx`, `da` [Prop. 1.24], and the squares on the sides [Prop. 1.47]. -/
theorem foot_farther : ∀ (o y x m d a g : Point) (OY OD : Line),
    distinctPointsOnLine o y OY ∧ ¬ x.onLine OY ∧ m.onLine OY ∧ m ≠ o ∧ ∠ o:m:x = ∟ ∧
    distinctPointsOnLine o d OD ∧ ¬ a.onLine OD ∧ between o g d ∧ ∠ o:g:a = ∟ ∧
    |(o─y)| = |(o─x)| ∧ |(o─d)| = |(o─y)| ∧ |(o─a)| = |(o─y)| ∧ ∠ y:o:x < ∠ d:o:a ∧
    ∠ d:o:a < ∟ → |(o─g)| < |(o─m)| := by
  euclid_intros
  have hm := foot_between o y x m OY
    ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, by linarith⟩
  euclid_apply line_from_points o x as OX
  euclid_apply line_from_points o a as OA
  euclid_apply line_from_points y x as YX
  euclid_apply line_from_points d a as DA
  euclid_apply line_from_points m x as MX
  euclid_apply line_from_points g a as GA
  have c := Elements.Book1.proposition_24 o d a o y x OD DA OA OY YX OX
    ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, by linarith⟩
  have r₁ := right_angle_on_lines o m x y x OY MX (by euclid_finish)
  have r₂ := right_angle_on_lines o g a d a OD GA (by euclid_finish)
  have q₁ := Elements.Book1.proposition_47 m o x OY OX MX
    ⟨by euclid_finish, by euclid_finish⟩
  have q₂ := Elements.Book1.proposition_47 m y x OY YX MX
    ⟨by euclid_finish, by euclid_finish⟩
  have q₃ := Elements.Book1.proposition_47 g o a OD OA GA
    ⟨by euclid_finish, by euclid_finish⟩
  have q₄ := Elements.Book1.proposition_47 g d a OD DA GA
    ⟨by euclid_finish, by euclid_finish⟩
  have e₁ : |(o─y)| = |(o─m)| + |(m─y)| := by euclid_finish
  have e₂ : |(o─d)| = |(o─g)| + |(g─d)| := by euclid_finish
  have s₃ : |(y─m)| = |(o─y)| - |(o─m)| := by euclid_finish
  have s₄ : |(d─g)| = |(o─y)| - |(o─g)| := by euclid_finish
  have n₁ : 0 ≤ |(y─x)| := by euclid_finish
  have n₂ : 0 < |(o─y)| := by euclid_finish
  -- the squares on `yx`, `da` are double the square on the radius, less twice the
  -- rectangles of the radius with `om`, `og`
  rw [← ‹|(o─y)| = |(o─x)|›] at q₁
  rw [‹|(o─a)| = |(o─y)|›] at q₃
  rw [s₃] at q₂
  rw [s₄] at q₄
  by_contra hge
  linarith [mul_self_lt_mul_self n₁ c, mul_le_mul_of_nonneg_left (not_lt.mp hge) n₂.le]

/-- The tangent to the lesser circle `β` at `g`, on the radius `od` of the greater `α`,
meets `α` at `a`: the angle `doa` is acute [Props. 1.11, 1.17]. -/
theorem tangent_corner : ∀ (o g e : Point) (α β : Circle),
    o.isCentre α ∧ o.isCentre β ∧ g.onCircle β ∧ e.onCircle α ∧ |(o─g)| < |(o─e)| →
    ∃ (d a : Point) (OD : Line), distinctPointsOnLine o d OD ∧ d.onCircle α ∧
      a.onCircle α ∧ ¬ a.onLine OD ∧ between o g d ∧ ∠ o:g:a = ∟ ∧ 0 < ∠ d:o:a ∧
      ∠ d:o:a < ∟ := by
  euclid_intros
  euclid_apply line_from_points o g as OD
  euclid_apply intersection_circle_line_extending_points α OD g o as d
  euclid_apply Elements.Book1.proposition_11 o d g OD as f
  euclid_apply line_from_points g f as GF
  euclid_apply intersection_circle_line_extending_points α GF g f as a
  have r := right_angle_on_lines o g f o a OD GF (by euclid_finish)
  euclid_apply line_from_points o a as OA
  euclid_apply line_from_points g a as GA
  have T : formTriangle o g a OD GA OA := by euclid_finish
  have s₁ := Elements.Book6.triangle_angles o g a OD GA OA T
  have p₁ : 0 < ∠ g:a:o := by euclid_finish
  have p₂ : 0 < ∠ a:o:g := by euclid_finish
  have e₁ : ∠ d:o:a = ∠ g:o:a := by euclid_finish
  refine ⟨d, a, OD, by euclid_finish, ‹_›, ‹_›, by euclid_finish, by euclid_finish, r,
    by euclid_finish, by euclid_finish⟩

/-- A right angle cut in half, and its half in half, and so on, leaves an angle less than
any given angle [Prop. 10.1]. -/
theorem halves_below {φ : ℝ} (h₀ : 0 < φ) (h₁ : φ < ∟) : ∃ k : ℕ, ∟ / 2 ^ k < φ := by
  have hr : (0 : ℝ) < ∟ := lt_trans h₀ h₁
  let x : ℕ → AngleSize := fun n => ⟨∟ / 2 ^ n, by positivity⟩
  obtain ⟨k, hk⟩ := Elements.Book10.proposition_1' (a := (⟨∟, hr⟩ : AngleSize))
    (c := (⟨φ, h₀⟩ : AngleSize)) h₁ x (Subtype.ext (by simp [x])) (fun n => by
      apply Subtype.ext
      show ∟ / 2 ^ (n + 1) + ∟ / 2 ^ (n + 1) = ∟ / 2 ^ n
      rw [pow_succ]; field_simp; ring)
  exact ⟨k, hk⟩

/-- 12.16 as 12.17 uses it: the polygon of `4 · 2ᵏ` sides in `α` with each side `v i`,
`v (i + 1)` making with the radius `o (v i)` an angle so small that the perpendicular
from `v (i + 1)` falls on it beyond the lesser circle (Fitzpatrick's note: the chord `LN`
does not touch the lesser circle either). -/
theorem proposition_16' : ∀ (o g e : Point) (α β : Circle),
    o.isCentre α ∧ o.isCentre β ∧ g.onCircle β ∧ e.onCircle α ∧ |(o─g)| < |(o─e)| →
    ∃ (k : ℕ) (v : ℕ → Point) (L : ℕ → Line), ∟ / 2 ^ k < ∟ ∧ IsGon α o k v L ∧
      ∀ (i : ℕ) (m : Point) (M : Line), o.onLine M → (v i).onLine M → m.onLine M →
        m ≠ o → ∠ o:m:(v (i + 1)) = ∟ → |(o─g)| < |(o─m)| := by
  rintro o g e α β ⟨ho, hβ, hg, he, hlt⟩
  obtain ⟨d, a, OD, hOD, hd, ha, haOD, hgd, hga, p₀, p₁⟩ :=
    tangent_corner o g e α β ⟨ho, hβ, hg, he, hlt⟩
  -- the circumference cut in half continually [Prop. 10.1]
  obtain ⟨k, hk⟩ := halves_below p₀ p₁
  obtain ⟨v, L, G, -⟩ := stages ho k
  refine ⟨k, v, L, by linarith, G, fun i m M hoM hvM hmM hmo hr => ?_⟩
  have hv := G.2.2.1 i
  have hv' := G.2.2.1 (i + 1)
  have hL := G.2.2.2.1 i
  have hθ : ∠ (v i):o:(v (i + 1)) = ∟ / 2 ^ k := G.2.2.2.2.2 i
  have hθ' : ∟ / 2 ^ k ≤ ∟ := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have hvo : v i ≠ o := by euclid_finish
  have hx : ¬ (v (i + 1)).onLine M := by
    intro h
    have hb : between (v i) o (v (i + 1)) := by euclid_finish
    have := flat_angle_onlyif _ _ _ hb
    linarith
  exact foot_farther o (v i) (v (i + 1)) m d a g M OD ⟨⟨hoM, hvM, hvo.symm⟩, hx, hmM, hmo,
    hr, hOD, haOD, hgd, hga, by euclid_finish, by euclid_finish, by euclid_finish,
    by linarith, p₁⟩

/--
There being two circles about the same centre, to inscribe an equilateral and even-sided
polygon in the greater circle, not touching the lesser circle. The circles `α`, `β` are
about `o`; `g` is on `β`, inside `α`. Let `og` be produced to `d` on `α`, and `ga` drawn
at right angles to it: it touches `β` [Prop. 3.16 corollary]. Cutting the circumference
in half, and its half in half, continually, leaves less than `ad` [Prop. 10.1]: the right
angle at the centre is halved until less than the angle `doa` (`halves_below`; equal
circumferences stand on equal angles, Prop. 3.27). The polygon of `4 · 2ᵏ` sides
(`stages`) is equilateral [Prop. 4.1]. Its side `yx` makes with the radius `oy` an angle
less than `doa`, so the perpendicular `xm` falls on `oy` beyond `g` (`foot_farther`), and
does not touch `β` [Prop. 1.28]; so much less does the side, beyond `xm` from the
centre.
-/
theorem proposition_16 : ∀ (o g e : Point) (α β : Circle),
    o.isCentre α ∧ o.isCentre β ∧ g.onCircle β ∧ e.onCircle α ∧ |(o─g)| < |(o─e)| →
    ∃ (k : ℕ) (v : ℕ → Point) (L : ℕ → Line), IsGon α o k v L ∧
      ∀ (i : ℕ) (p : Point), p = v i ∨ between (v i) p (v (i + 1)) → p.outsideCircle β
    := by
  rintro o g e α β ⟨ho, hβ, hg, he, hlt⟩
  obtain ⟨k, v, L, hθ', G, H⟩ := proposition_16' o g e α β ⟨ho, hβ, hg, he, hlt⟩
  refine ⟨k, v, L, G, fun i p hp => ?_⟩
  have hv := G.2.2.1 i
  have hv' := G.2.2.1 (i + 1)
  have hL := G.2.2.2.1 i
  have hθ : ∠ (v i):o:(v (i + 1)) = ∟ / 2 ^ k := G.2.2.2.2.2 i
  rcases hp with rfl | hb
  · euclid_finish
  -- the perpendicular `xm` from `x` to the radius `oy`
  have hvo : v i ≠ o := by euclid_finish
  obtain ⟨M, hoM, hvM⟩ := line_from_points o (v i) hvo.symm
  have r₀ := (angle_range (Angle.ofPoints (v i) o (v (i + 1)))).1
  have hx : ¬ (v (i + 1)).onLine M := by
    intro h
    have hb : between (v i) o (v (i + 1)) := by euclid_finish
    have := flat_angle_onlyif _ _ _ hb
    change ∠ (v i):o:(v (i + 1)) ≥ 0 at r₀
    linarith
  obtain ⟨h, hM, hh⟩ := Elements.Book1.proposition_12 o (v i) (v (i + 1)) M
    ⟨⟨hoM, hvM, hvo.symm⟩, hx⟩
  obtain ⟨m, hmM, hmo, hr⟩ : ∃ m, m.onLine M ∧ m ≠ o ∧ ∠ o:m:(v (i + 1)) = ∟ := by
    rcases hh with ⟨hho, hr⟩ | ⟨hhy, hr⟩
    · exact ⟨h, hM, hho, hr⟩
    · by_cases hho : h = o
      · subst hho; linarith
      have hhx : h ≠ v (i + 1) := fun e => hx (e ▸ hM)
      obtain ⟨N, hN⟩ := line_from_points h (v (i + 1)) hhx
      exact ⟨h, hM, hho, right_angle_on_lines (v i) h (v (i + 1)) o (v (i + 1)) M N
        (by euclid_finish)⟩
  have hgm := H i m M hoM hvM hmM hmo hr
  have hbm := foot_between o (v i) (v (i + 1)) m M ⟨⟨hoM, hvM, hvo.symm⟩, hx, hmM, hmo,
    by euclid_finish, hr, by linarith⟩
  -- `p` is beyond `xm` from the centre
  have hmx : m ≠ v (i + 1) := fun e => hx (e ▸ hmM)
  obtain ⟨N, hmN, hxN⟩ := line_from_points m (v (i + 1)) hmx
  have hoN : ¬ o.onLine N := fun h' => hx (by euclid_finish)
  have hpo : ¬ p.sameSide o N := by euclid_finish
  have hpN : ¬ p.onLine N := by euclid_finish
  obtain ⟨OP, hoOP, hpOP⟩ := line_from_points o p (by euclid_finish)
  have hcross : OP.intersectsLine N := by euclid_finish
  obtain ⟨z, hzOP, hzN⟩ := intersection_lines OP N hcross
  have hz : between o z p := by euclid_finish
  have hoz : |(o─m)| ≤ |(o─z)| := by
    by_cases hzm : z = m
    · subst hzm; exact le_refl _
    have rz := right_angle_on_lines o m (v (i + 1)) o z M N (by euclid_finish)
    obtain ⟨MZ, hMZ⟩ := line_from_points m z (Ne.symm hzm)
    obtain ⟨OZ, hOZ⟩ := line_from_points o z (by euclid_finish)
    have T : formTriangle o m z M MZ OZ := by euclid_finish
    have s₁ := Elements.Book6.triangle_angles o m z M MZ OZ T
    have p₁ : 0 < ∠ m:z:o := by euclid_finish
    have := Elements.Book1.proposition_19 o m z M MZ OZ ⟨T, by euclid_finish⟩
    linarith
  have : |(o─p)| = |(o─z)| + |(z─p)| := by euclid_finish
  have : 0 < |(z─p)| := by euclid_finish
  euclid_finish

end Elements.Book12
