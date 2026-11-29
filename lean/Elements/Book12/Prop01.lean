import Elements.Book12.Lemmas

set_option systemE.smt false

-- one theorem at a time: saturation keeps its step's state in global refs
set_option Elab.async false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! Chords and diameters -/

/-- The angle at the end `m` of the diameter from `b`, on the chord `ab`: `bam` is a
right angle [Prop. 3.31], `amb` is less than a right angle [Prop. 1.17], and is equal to
the angle `acb` in the same segment [Prop. 3.21], or with the angle in the opposite
segment makes two right angles [Prop. 3.22]. -/
theorem angle_on_diameter : ∀ (a b c m o : Point) (AB BC CA : Line) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ m.onCircle α ∧
    between b o m ∧ a ≠ m ∧ formTriangle a b c AB BC CA →
    ∠ b:a:m = ∟ ∧ ∠ a:m:b < ∟ ∧
      (∠ a:m:b = ∠ a:c:b ∨ ∠ a:m:b + ∠ a:c:b = ∟ + ∟) := by
  rintro a b c m o AB BC CA α ⟨ho, ha, hb, hc, hm, hbm, ham, T⟩
  obtain ⟨BM, hBM⟩ := line_from_points b m (by euclid_finish)
  obtain ⟨AM, hAM⟩ := line_from_points a m ham
  have haBM : ¬ a.onLine BM :=
    not_on_line_of_on_circle b m a BM α (by euclid_finish)
  have r₁ := Elements.Book3.proposition_31 a b m o BM α (by euclid_finish)
  have r₂ : ∠ a:m:b < ∟ := by
    have := Elements.Book1.proposition_17 b a m AB AM BM (by euclid_finish)
    euclid_finish
  refine ⟨r₁, r₂, ?_⟩
  by_cases hcm : c = m
  · left; rw [hcm]
  by_cases hs : c.sameSide m AB
  · left
    exact Elements.Book3.proposition_21 m a b c o AB α (by euclid_finish)
  · right
    obtain ⟨MC, hMC⟩ := line_from_points m c (Ne.symm hcm)
    have hmAB : ¬ m.onLine AB :=
      not_on_line_of_on_circle a b m AB α (by euclid_finish)
    obtain ⟨x, hx⟩ := intersection_lines AB MC (by
      euclid_apply (intersection_lines_opposing m c AB MC)
      euclid_finish)
    have h₁ : between m x c := by
      euclid_apply (pasch_4 m x c AB MC)
      euclid_finish
    have h₂ : x.insideCircle α := by
      euclid_apply (circle_points_between m c x α)
      euclid_finish
    have h₃ : between a x b := by
      euclid_apply (circle_line_intersections x a b AB α)
      euclid_finish
    have := (Elements.Book3.proposition_22 a m b c o AB MC α (by euclid_finish)).1
    euclid_finish

/-- Chords `ab`, `de` of two circles, on which stand equal angles `acb`, `dfe`, are as
the diameters `bm`, `en`: the triangles `abm`, `den` are equiangular [Prop. 6.4]. -/
theorem chord_diameter : ∀ (a b c m o d e f n p : Point) (AB BC CA DE EF FD : Line)
    (α β : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ m.onCircle α ∧
    between b o m ∧ formTriangle a b c AB BC CA ∧
    p.isCentre β ∧ d.onCircle β ∧ e.onCircle β ∧ f.onCircle β ∧ n.onCircle β ∧
    between e p n ∧ formTriangle d e f DE EF FD ∧ ∠ a:c:b = ∠ d:f:e →
    (a─b) ∶ (b─m) ∷ (d─e) ∶ (e─n) := by
  rintro a b c m o d e f n p AB BC CA DE EF FD α β
    ⟨ho, ha, hb, hc, hm, hbm, T, hp, hd, he, hf, hn, hen, T', hang⟩
  have r := Elements.Book1.right_angle_pos
  by_cases h₁ : a = m
  · -- `ab` is a diameter: so is `de`
    subst h₁
    obtain ⟨OB, hOB⟩ := line_from_points b a (by euclid_finish)
    have k₁ := Elements.Book3.proposition_31 c b a o OB α (by euclid_finish)
    have h₂ : d = n := by
      by_contra h₂
      obtain ⟨-, q₂, q₃⟩ := angle_on_diameter d e f n p DE EF FD β
        ⟨hp, hd, he, hf, hn, hen, h₂, T'⟩
      have k₂ : ∠ a:c:b = ∟ := by euclid_finish
      rcases q₃ with q₃ | q₃ <;> linarith
    subst h₂
    exact Proportional.of_equals (size_segment_pos.mpr (by euclid_finish))
      (size_segment_pos.mpr (by euclid_finish)) (size_segment_symm a b)
      (size_segment_symm d e)
  · have h₂ : d ≠ n := by
      intro h₂
      subst h₂
      obtain ⟨PE, hPE⟩ := line_from_points e d (by euclid_finish)
      have k₁ := Elements.Book3.proposition_31 f e d p PE β (by euclid_finish)
      obtain ⟨-, q₂, q₃⟩ := angle_on_diameter a b c m o AB BC CA α
        ⟨ho, ha, hb, hc, hm, hbm, h₁, T⟩
      have k₂ : ∠ d:f:e = ∟ := by euclid_finish
      rcases q₃ with q₃ | q₃ <;> linarith
    obtain ⟨r₁, r₂, r₃⟩ := angle_on_diameter a b c m o AB BC CA α
      ⟨ho, ha, hb, hc, hm, hbm, h₁, T⟩
    obtain ⟨r₁', r₂', r₃'⟩ := angle_on_diameter d e f n p DE EF FD β
      ⟨hp, hd, he, hf, hn, hen, h₂, T'⟩
    have h₃ : ∠ a:m:b = ∠ d:n:e := by
      rcases r₃ with r₃ | r₃ <;> rcases r₃' with r₃' | r₃' <;> linarith
    obtain ⟨BM, hBM⟩ := line_from_points b m (by euclid_finish)
    obtain ⟨AM, hAM⟩ := line_from_points a m h₁
    obtain ⟨EN, hEN⟩ := line_from_points e n (by euclid_finish)
    obtain ⟨DN, hDN⟩ := line_from_points d n h₂
    have T₁ : formTriangle a b m AB BM AM := by
      have := not_on_line_of_on_circle b m a BM α (by euclid_finish)
      euclid_finish
    have T₂ : formTriangle d e n DE EN DN := by
      have := not_on_line_of_on_circle e n d EN β (by euclid_finish)
      euclid_finish
    have s₁ := triangle_angles a b m AB BM AM T₁
    have s₂ := triangle_angles d e n DE EN DN T₂
    have h₄ : equiangularTriangles a b m d e n := by euclid_finish
    exact (proposition_4 a b m d e n AB BM AM DE EN DN ⟨T₁, T₂, h₄⟩).2.1

/-- Prop. 6.20, one step: in similar polygons, if the triangles `abc`, `a'b'c'` on the
diagonals from `a`, `a'` are similar, so are the next, `acd`, `a'c'd'`: the angles
`acd`, `a'c'd'` are the remainders of equal angles, and the sides about them are
proportional via equality [Props. 5.22, 6.6]. -/
theorem fan_step : ∀ (a b c d a' b' c' d' : Point)
    (AB BC AC CD AB' BC' AC' CD' : Line),
    formTriangle a b c AB BC AC ∧ distinctPointsOnLine c d CD ∧
    a.sameSide d BC ∧ a.sameSide b CD ∧
    formTriangle a' b' c' AB' BC' AC' ∧ distinctPointsOnLine c' d' CD' ∧
    a'.sameSide d' BC' ∧ a'.sameSide b' CD' ∧
    similarTriangles a b c a' b' c' ∧ ∠ b:c:d = ∠ b':c':d' ∧
    (b─c) ∶ (c─d) ∷ (b'─c') ∶ (c'─d') →
    ∃ AD AD' : Line, formTriangle a c d AC CD AD ∧ formTriangle a' c' d' AC' CD' AD' ∧
      similarTriangles a c d a' c' d' := by
  rintro a b c d a' b' c' d' AB BC AC CD AB' BC' AC' CD'
    ⟨T, hCD, s₁, s₂, T', hCD', s₁', s₂', ⟨hang, -, hr, -⟩, hbcd, hsides⟩
  obtain ⟨AD, hAD⟩ := line_from_points a d (by euclid_finish)
  obtain ⟨AD', hAD'⟩ := line_from_points a' d' (by euclid_finish)
  have T₁ : formTriangle a c d AC CD AD := by euclid_finish
  have T₂ : formTriangle a' c' d' AC' CD' AD' := by euclid_finish
  have h₁ : ∠ a:c:d = ∠ a':c':d' := by
    euclid_apply (sum_angles_onlyif c b d a BC CD)
    euclid_apply (sum_angles_onlyif c' b' d' a' BC' CD')
    euclid_finish
  have h₂ : (a─c) ∶ (c─d) ∷ (a'─c') ∶ (c'─d') :=
    (hr.inv.exAequali hsides).congr (by size_perm) rfl (by size_perm) rfl
  have h₃ := proposition_6 c a d c' a' d' AC AD CD AC' AD' CD' ⟨by euclid_finish,
    by euclid_finish, h₁, h₂⟩
  have h₄ : equiangularTriangles a c d a' c' d' := by euclid_finish
  exact ⟨AD, AD', T₁, T₂, proposition_4 a c d a' c' d' AC CD AD AC' CD' AD' ⟨T₁, T₂, h₄⟩⟩

/-- Prop. 6.20, the first triangles: `abc`, `a'b'c'` with equal angles at `b`, `b'` and
the sides about them proportional are similar [Prop. 6.6]. -/
theorem fan_base : ∀ (a b c a' b' c' : Point) (AB BC AB' BC' : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine b c BC ∧ c.sameSide c AB ∧
    distinctPointsOnLine a' b' AB' ∧ distinctPointsOnLine b' c' BC' ∧ c'.sameSide c' AB' ∧
    ∠ a:b:c = ∠ a':b':c' ∧ (a─b) ∶ (b─c) ∷ (a'─b') ∶ (b'─c') →
    ∃ AC AC' : Line, formTriangle a b c AB BC AC ∧ formTriangle a' b' c' AB' BC' AC' ∧
      similarTriangles a b c a' b' c' := by
  rintro a b c a' b' c' AB BC AB' BC' ⟨hAB, hBC, hc, hAB', hBC', hc', hang, hr⟩
  obtain ⟨AC, hAC⟩ := line_from_points a c (by euclid_finish)
  obtain ⟨AC', hAC'⟩ := line_from_points a' c' (by euclid_finish)
  have T₁ : formTriangle a b c AB BC AC := by euclid_finish
  have T₂ : formTriangle a' b' c' AB' BC' AC' := by euclid_finish
  have h₃ := proposition_6 b a c b' a' c' AB AC BC AB' AC' BC' ⟨by euclid_finish,
    by euclid_finish, hang, hr⟩
  have h₄ : equiangularTriangles a b c a' b' c' := by euclid_finish
  exact ⟨AC, AC', T₁, T₂, proposition_4 a b c a' b' c' AB BC AC AB' BC' AC' ⟨T₁, T₂, h₄⟩⟩

/-- Diameters of a circle are equal. -/
theorem diameters_equal : ∀ (a b c d o : Point) (α : Circle),
    o.isCentre α ∧ a.onCircle α ∧ b.onCircle α ∧ c.onCircle α ∧ d.onCircle α ∧
    between a o b ∧ between c o d → |(a─b)| = |(c─d)| := by
  euclid_intros
  euclid_apply (between_if a o b)
  euclid_apply (between_if c o d)
  euclid_finish

/-- Squares are in the squared ratio of their sides [Prop. 6.20]. -/
theorem squares_ratio : ∀ (b d x y f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF →
    SquaredRatio' (□b:d:x:y) (□f:h:z:u) (d─x) (h─z) := by
  rintro b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂⟩
  have Q₁ : quadrilateral d x y b DX XY YB BD := by euclid_finish
  have Q₂ : quadrilateral f h z u FH HZ ZU UF := S₂.1
  have Q₂' : quadrilateral h z u f HZ ZU UF FH := by euclid_finish
  have p₁ : 0 < size (b─d) := size_segment_pos.mpr (by euclid_finish)
  have p₂ : 0 < size (d─x) := size_segment_pos.mpr (by euclid_finish)
  have p₃ : 0 < size (x─y) := size_segment_pos.mpr (by euclid_finish)
  have p₄ : 0 < size (y─b) := size_segment_pos.mpr (by euclid_finish)
  have p₅ : 0 < size (f─h) := size_segment_pos.mpr (by euclid_finish)
  have p₆ : 0 < size (h─z) := size_segment_pos.mpr (by euclid_finish)
  have p₇ : 0 < size (z─u) := size_segment_pos.mpr (by euclid_finish)
  have p₈ : 0 < size (u─f) := size_segment_pos.mpr (by euclid_finish)
  have e₁ : size (b─d) = size (d─x) := S₁.2.1
  have e₂ : size (d─x) = size (x─y) := S₁.2.2.1
  have e₃ : size (x─y) = size (y─b) := S₁.2.2.2.1
  have e₅ : size (f─h) = size (h─z) := S₂.2.1
  have e₆ : size (h─z) = size (z─u) := S₂.2.2.1
  have e₇ : size (z─u) = size (u─f) := S₂.2.2.2.1
  have hs : similarQuadrilaterals d x y b h z u f :=
    ⟨by euclid_finish, Proportional.of_equals p₁ p₅ e₁ e₅,
      Proportional.of_equals p₂ p₆ e₂ e₆, Proportional.of_equals p₃ p₇ e₃ e₇,
      Proportional.of_equals p₄ p₈ (by rw [← e₃, ← e₂, ← e₁])
        (by rw [← e₇, ← e₆, ← e₅])⟩
  exact (proposition_20_corollary d x y b h z u f DX XY YB BD HZ ZU UF FH
    ⟨Q₁, Q₂', hs⟩).2.2.2.2

/-! Prop. 6.20 for polygons of any number of sides -/

section
variable {n : ℕ} {v w : ℕ → Point} {L M : ℕ → Line}

/-- `v 0` is on the same side of the side from `v (k + 1)` as the vertex after it. -/
theorem ConvexPolygon.side₁ (h : ConvexPolygon n v L) {k : ℕ} (hk : k ≤ n) :
    (v 0).sameSide (v (k + 3)) (L (k + 1)) := by
  have := h.2.2.2 (k + 1) (n - k) (by omega)
  rwa [show k + 1 + 2 + (n - k) = 0 + (n + 3) by omega, h.1 0] at this

/-- `v 0` is on the same side of the side from `v (k + 2)` as the vertex before it. -/
theorem ConvexPolygon.side₂ (h : ConvexPolygon n v L) {k : ℕ} (hk : k + 1 ≤ n) :
    (v 0).sameSide (v (k + 1)) (L (k + 2)) := by
  have h₁ := h.2.2.2 (k + 2) (n - 1 - k) (by omega)
  have h₂ := h.2.2.2 (k + 2) n (by omega)
  rw [show k + 2 + 2 + (n - 1 - k) = 0 + (n + 3) by omega, h.1 0] at h₁
  rw [show k + 2 + 2 + n = k + 1 + (n + 3) by omega, h.1 (k + 1)] at h₂
  generalize v (k + 2 + 2) = x at h₁ h₂
  generalize v (k + 1) = y at h₂ ⊢
  generalize v 0 = z at h₁ ⊢
  generalize L (k + 2) = N at h₁ h₂ ⊢
  euclid_finish

/-- The triangles `v 0`, `v (k + 1)`, `v (k + 2)` of two polygons are similar. -/
def FanSimilar (v w : ℕ → Point) (L M : ℕ → Line) (k : ℕ) : Prop :=
  ∃ A B A' B' : Line, formTriangle (v 0) (v (k + 1)) (v (k + 2)) A (L (k + 1)) B ∧
    formTriangle (w 0) (w (k + 1)) (w (k + 2)) A' (M (k + 1)) B' ∧
    similarTriangles (v 0) (v (k + 1)) (v (k + 2)) (w 0) (w (k + 1)) (w (k + 2))

/-- Prop. 6.20: similar polygons are divided into similar triangles, by the straight
lines from `v 0` and `w 0`. Euclid's pentagons; "similarly" for any number of sides. -/
theorem fan_similar (hv : ConvexPolygon n v L) (hw : ConvexPolygon n w M)
    (hs : SimilarPolygons v w) : ∀ k, k ≤ n → FanSimilar v w L M k := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨AC, AC', T₁, T₂, h⟩ := fan_base (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) (L 0)
      (L 1) (M 0) (M 1) ⟨hv.2.2.1 0, hv.2.2.1 1, hv.2.2.2 0 0 (by omega), hw.2.2.1 0,
        hw.2.2.1 1, hw.2.2.2 0 0 (by omega), (hs 0).1, (hs 0).2⟩
    exact ⟨L 0, AC, M 0, AC', T₁, T₂, h⟩
  | succ k ih =>
    intro hk
    obtain ⟨A, B, A', B', T₁, T₂, h⟩ := ih (by omega)
    obtain ⟨AD, AD', T₃, T₄, h'⟩ := fan_step (v 0) (v (k + 1)) (v (k + 2)) (v (k + 3))
      (w 0) (w (k + 1)) (w (k + 2)) (w (k + 3)) A (L (k + 1)) B (L (k + 2)) A'
      (M (k + 1)) B' (M (k + 2))
      ⟨T₁, hv.2.2.1 (k + 2), hv.side₁ (by omega), hv.side₂ hk, T₂, hw.2.2.1 (k + 2),
        hw.side₁ (by omega), hw.side₂ hk, h, (hs (k + 1)).1, (hs (k + 1)).2⟩
    exact ⟨B, AD, B', AD', T₃, T₄, h'⟩

/-- The sides of similar polygons are all in one ratio [Prop. 5.16]. -/
theorem sides_ratio (hs : SimilarPolygons v w) :
    ∀ i, (v i─v (i + 1)) ∶ (w i─w (i + 1)) ∷ (v 0─v 1) ∶ (w 0─w 1) := by
  intro i
  induction i with
  | zero => exact Proportional.refl (hs 0).2.1 (hs 0).2.2.2.1
  | succ i ih => exact (hs i).2.alt.symm.trans ih

end

/-- The diameter from a point of a circle. -/
theorem exists_diameter : ∀ (a o : Point) (α : Circle), o.isCentre α ∧ a.onCircle α →
    ∃ m : Point, m.onCircle α ∧ between a o m := by
  rintro a o α ⟨ho, ha⟩
  obtain ⟨OA, hOA⟩ := line_from_points o a (by euclid_finish)
  obtain ⟨m, hm⟩ := intersection_circle_line_extending_points α OA o a (by euclid_finish)
  exact ⟨m, by euclid_finish⟩

/--
Similar polygons inscribed in circles are to one another as the squares on the diameters
of the circles. The polygons `v`, `w` of `n + 3` sides are in the circles `α`, `β`, with
the diameters `bd`, `fh` and the squares `bdxy`, `fhzu` on them.
-/
theorem proposition_1 : ∀ (n : ℕ) (v w : ℕ → Point) (L M : ℕ → Line) (α β : Circle)
    (o b d x y p f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    Inscribed n v L α ∧ Inscribed n w M β ∧ SimilarPolygons v w ∧
    o.isCentre α ∧ b.onCircle α ∧ d.onCircle α ∧ between b o d ∧
    p.isCentre β ∧ f.onCircle β ∧ h.onCircle β ∧ between f p h ∧
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF →
    polygon n v ∶ polygon n w ∷ □b:d:x:y ∶ □f:h:z:u := by
  rintro n v w L M α β o b d x y p f h z u BD DX XY YB FH HZ ZU UF
    ⟨⟨hv, vα⟩, ⟨hw, wβ⟩, hs, ho, hb, hd, hbd, hp, hf, hh, hfh, S₁, S₂⟩
  -- the polygons are divided into similar triangles [Prop. 6.20]
  have F := fan_similar hv hw hs
  -- let the diameters `v 1 m`, `w 1 m'` be drawn: the angle at `v 2` is equal to that
  -- at `w 2`, so as `v 0 v 1` is to the diameter, so is `w 0 w 1` to the diameter
  -- [Props. 3.21, 3.31, 6.4]
  obtain ⟨A, B, A', B', T₁, T₂, h₀⟩ := F 0 (Nat.zero_le n)
  obtain ⟨m, hm, hvm⟩ := exists_diameter (v 1) o α ⟨ho, vα 1⟩
  obtain ⟨m', hm', hwm⟩ := exists_diameter (w 1) p β ⟨hp, wβ 1⟩
  have c₁ := chord_diameter (v 0) (v 1) (v 2) m o (w 0) (w 1) (w 2) m' p A (L 1) B A'
    (M 1) B' α β ⟨ho, vα 0, vα 1, vα 2, hm, hvm, T₁, hp, wβ 0, wβ 1, wβ 2, hm', hwm, T₂,
      h₀.1.2.2⟩
  have e₁ : size (v 1─m) = size (d─x) :=
    (diameters_equal (v 1) m b d o α ⟨ho, vα 1, hm, hb, hd, hvm, hbd⟩).trans S₁.2.1
  have e₂ : size (w 1─m') = size (h─z) :=
    (diameters_equal (w 1) m' f h p β ⟨hp, wβ 1, hm', hf, hh, hwm, hfh⟩).trans S₂.2.1
  -- alternately, as `v 0 v 1` is to `w 0 w 1`, so is diameter to diameter [Prop. 5.16]
  have R : (v 0─v 1) ∶ (w 0─w 1) ∷ (d─x) ∶ (h─z) := c₁.alt.congr rfl rfl e₁ e₂
  -- the squares on the diameters are in the squared ratio of the diameters [Prop. 6.20]
  have sq := squares_ratio b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂⟩
  -- and each triangle to its like in the squared ratio of corresponding sides [Prop.
  -- 6.19], which is that of the diameters: so as triangle to triangle, so square to
  -- square
  have tri : ∀ k, k ≤ n → △v 0:v (k + 1):v (k + 2) ∶ △w 0:w (k + 1):w (k + 2) ∷
      □b:d:x:y ∶ □f:h:z:u := by
    intro k hk
    obtain ⟨A, B, A', B', T, T', h⟩ := F k hk
    have q := proposition_19 (v 0) (v (k + 1)) (v (k + 2)) (w 0) (w (k + 1)) (w (k + 2))
      A (L (k + 1)) B A' (M (k + 1)) B' ⟨T, T', h⟩
    exact q.same sq ((sides_ratio hs (k + 1)).trans R)
  -- as one of the leading is to one of the following, so all to all [Prop. 5.12]
  have sum : ∀ k, k ≤ n → polygon k v ∶ polygon k w ∷ □b:d:x:y ∶ □f:h:z:u := by
    intro k
    induction k with
    | zero =>
      intro hk
      have e : ∀ u : ℕ → Point, size (△u 0:u (0 + 1):u (0 + 2)) = size (polygon 0 u) :=
        fun u => (zero_add _).symm
      exact Proportional.of_size (tri 0 hk) (e v) (e w) rfl rfl
    | succ k ih =>
      intro hk
      exact Proportional.add (ih (by omega)) (tri (k + 1) hk) rfl rfl
  exact sum n le_rfl

end Elements.Book12
