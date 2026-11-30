import Elements.Book12.Prop11

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-- The points of a circle placed on a plane are those no further from the centre than
the radius. -/
theorem mem_placed_disc {π : Space.Plane} {o' e' : Point} {α : Circle} {o : Space.Point}
    (ho : o'.isCentre α) (oo : π.over o' o) (he : e'.onCircle α) {q : Space.Point} :
    q ∈ placed π (disc α) ↔ q.onPlane π ∧ Space.dist o q ≤ |(o'─e')| := by
  constructor
  · rintro ⟨q', hq', oq⟩
    rw [oo.dist oq]
    exact ⟨Space.over_on_plane π q' q oq, disc_dist o' e' q' α ⟨ho, he, hq'⟩⟩
  · rintro ⟨hq, hle⟩
    obtain ⟨q', oq⟩ := Space.pull_point q π hq
    rw [oo.dist oq] at hle
    refine ⟨q', ?_, oq⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl (by euclid_finish)
    · exact Or.inr (by euclid_finish)

namespace Slice
variable {t o k : Space.Point} {π ψ : Space.Plane}

/-- The cylinder cut by `ψ`: on the side of the base, the cylinder `ko`; on the side of
`t`, the cylinder `tk` on the circle `β` of `ψ`, equal to the base. -/
theorem cut (S : Slice t o k π ψ) {o' : Point} {α : Circle} (C : Cone t o π o' α) :
    ∃ (k' : Point) (β : Circle), Cone t k ψ k' β ∧
      (∃ e' f' : Point, e'.onCircle α ∧ f'.onCircle β ∧ |(o'─e')| = |(k'─f')|) ∧
      cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α ∧
      cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β := by
  obtain ⟨ho, oo, R⟩ := C
  obtain ⟨e', he⟩ := exists_point_on_circle α
  obtain ⟨e, oe⟩ := Space.push_point e' π
  obtain ⟨e₁, e₁ψ, -, -, he₁⟩ := S.level (Space.over_on_plane π e' e oe)
  obtain ⟨k', ok⟩ := Space.pull_point k ψ S.kψ
  obtain ⟨f', of⟩ := Space.pull_point e₁ ψ e₁ψ
  have hr : |(k'─f')| = |(o'─e')| := by rw [← ok.dist of, ← oo.dist oe, he₁]
  have hoe : o' ≠ e' := by euclid_finish
  have hkf := ne_of_seg_eq hr hoe
  obtain ⟨β, hβ⟩ := circle_from_points k' f' hkf
  have hk' : k'.isCentre β := hβ.1
  have hf' : f'.onCircle β := hβ.2
  have hto : t ≠ o := R.ne
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨S.hk, oT, tT⟩
  have htk : t ≠ k := (Space.between_symm o k t S.hk).2.2.2.1.symm
  have Rt := perp_of_parallel S.P R tT oT kT S.kψ tT htk
  have dH := dist_between o k t S.hk
  have dsym₁ := Space.dist_symm o k
  have dsym₂ := Space.dist_symm k t
  have dsym₃ := Space.dist_symm o t
  have mα := fun {q : Space.Point} => mem_placed_disc (q := q) ho oo he
  have mβ := fun {q : Space.Point} => mem_placed_disc (q := q) hk' ok hf'
  refine ⟨k', β, ⟨hk', ok, Rt⟩, ⟨e', f', he, hf', hr.symm⟩, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨q, hqm, hpq⟩, hH⟩
      have hq := (mα.mp hqm).1
      refine ⟨q, hqm, ?_⟩
      rcases hpq with rfl | ⟨Rp, sp, -⟩
      · exact Or.inl rfl
      refine Or.inr ⟨Rp, Space.same_side_trans p t k π
        ⟨sp, Space.same_side_symm k t π S.k_side⟩, ?_⟩
      by_contra hgt
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level hq
      obtain ⟨sp', -, -⟩ := S.above hq q₁ψ Rq₁ hd Rp sp (lt_of_not_ge hgt)
      rcases hH with h | h
      · exact (Space.same_side_not_on p t ψ sp').1 h
      · exact S.opp (Space.same_side_trans o p t ψ ⟨Space.same_side_symm p o ψ h, sp'⟩)
    · rintro ⟨q, hqm, hpq⟩
      have hq := (mα.mp hqm).1
      rcases hpq with rfl | ⟨Rp, sp, hle⟩
      · exact ⟨⟨p, hqm, Or.inl rfl⟩, Or.inr (S.base_side hq)⟩
      have sp' := Space.same_side_trans p k t π ⟨sp, S.k_side⟩
      refine ⟨⟨q, hqm, Or.inr ⟨Rp, sp', by linarith [Space.dist_nonneg k t]⟩⟩, ?_⟩
      obtain ⟨q₁, q₁ψ, Rq₁, hd, -⟩ := S.level hq
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr (S.below hq q₁ψ Rq₁ hd Rp sp' h)
      · rw [S.at_level q₁ψ Rq₁ hd Rp sp' h]
        exact Or.inl q₁ψ
  · ext p
    constructor
    · rintro ⟨⟨q, hqm, hpq⟩, hT⟩
      obtain ⟨hq, hoq⟩ := mα.mp hqm
      rcases hpq with rfl | ⟨Rp, sp, hle⟩
      · exfalso
        rcases hT with h | h
        · exact S.P p hq h
        · exact S.opp (Space.same_side_trans o p t ψ
            ⟨Space.same_side_symm p o ψ (S.base_side hq), h⟩)
      obtain ⟨q₁, q₁ψ, Rq₁, hd, hkq⟩ := S.level hq
      have hq₁m : q₁ ∈ placed ψ (disc β) := mβ.mpr ⟨q₁ψ, by linarith⟩
      rcases lt_trichotomy (Space.dist p q) (Space.dist k o) with h | h | h
      · exfalso
        have := S.below hq q₁ψ Rq₁ hd Rp sp h
        rcases hT with h' | h'
        · exact (Space.same_side_not_on p o ψ this).1 h'
        · exact S.opp (Space.same_side_trans o p t ψ
            ⟨Space.same_side_symm p o ψ this, h'⟩)
      · exact ⟨q₁, hq₁m, Or.inl (S.at_level q₁ψ Rq₁ hd Rp sp h)⟩
      · obtain ⟨sp', Rp', hd'⟩ := S.above hq q₁ψ Rq₁ hd Rp sp h
        exact ⟨q₁, hq₁m, Or.inr ⟨Rp', sp', by linarith⟩⟩
    · rintro ⟨q₁, hq₁m, hp⟩
      obtain ⟨q₁ψ, hkq₁⟩ := mβ.mp hq₁m
      obtain ⟨q, hq, Rq₁, hd, hkq⟩ := S.foot q₁ψ
      have hqm : q ∈ placed π (disc α) := mα.mpr ⟨hq, by linarith⟩
      rcases hp with rfl | ⟨Rp, sp, hle⟩
      · exact ⟨⟨q, hqm, Or.inr ⟨Rq₁, S.plane_side q₁ψ,
          by linarith [Space.dist_nonneg k t]⟩⟩, Or.inl q₁ψ⟩
      obtain ⟨Rpq, sp', hdp⟩ := S.from_above hq q₁ψ Rq₁ Rp sp
      exact ⟨⟨q, hqm, Or.inr ⟨Rpq, sp', by linarith⟩⟩, Or.inr sp⟩

/-- The cylinder is its parts cut by `ψ` together (`volume_cut`). -/
theorem cut_volume (S : Slice t o k π ψ) {o' : Point} {α : Circle} (C : Cone t o π o' α)
    {β : Circle}
    (h₁ : cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α)
    (h₂ : cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β) :
    volumeOf (cylinder t o π α) =
      volumeOf (cylinder k o π α) + volumeOf (cylinder t k ψ β) := by
  rw [← h₁, ← h₂]
  exact volume_cut _ ψ o t (sbounded_columnOver (bounded_disc C.1) π t _) S.o_off S.t_off
    S.opp

end Slice

/-- Squares on equal straight lines are equal [Prop. 6.20]. -/
theorem squares_equal : ∀ (b d x y f h z u : Point) (BD DX XY YB FH HZ ZU UF : Line),
    square b d x y BD DX XY YB ∧ square f h z u FH HZ ZU UF ∧ |(b─d)| = |(f─h)| →
    size (□b:d:x:y) = size (□f:h:z:u) := by
  rintro b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂, e⟩
  have r₁ := squares_ratio b d x y f h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂⟩
  have r₂ := squares_ratio f h z u b d x y FH HZ ZU UF BD DX XY YB ⟨S₂, S₁⟩
  have e' : size (d─x) = size (h─z) := by
    show |(d─x)| = |(h─z)|
    rw [← S₁.2.1, ← S₂.2.1, e]
  rcases lt_trichotomy (size (□b:d:x:y)) (size (□f:h:z:u)) with l | l | l
  · exact absurd e' (ne_of_lt (r₂.lt l))
  · exact l
  · exact absurd e' (ne_of_gt (r₁.lt l))

/-- Circles with equal radii are equal (Def. 3.1): as the squares on the diameters
[Prop. 12.2]. -/
theorem discs_equal : ∀ (o e p f : Point) (α β : Circle),
    o.isCentre α ∧ e.onCircle α ∧ p.isCentre β ∧ f.onCircle β ∧ |(o─e)| = |(p─f)| →
    areaOf (disc α) = areaOf (disc β) := by
  rintro o e p f α β ⟨ho, he, hp, hf, hr⟩
  obtain ⟨b, d, x, y, BD, DX, XY, YB, hb, hd, hbd, S₁⟩ := exists_square_on_diameter o α ho
  obtain ⟨f', h, z, u, FH, HZ, ZU, UF, hf', hh, hfh, S₂⟩ :=
    exists_square_on_diameter p β hp
  have e₁ : |(b─d)| = |(f'─h)| := by
    have : |(b─d)| = |(o─e)| + |(o─e)| := by euclid_finish
    have : |(f'─h)| = |(p─f)| + |(p─f)| := by euclid_finish
    linarith
  have r := proposition_2 α β o b d x y p f' h z u BD DX XY YB FH HZ ZU UF
    ⟨ho, hb, hd, hbd, hp, hf', hh, hfh, S₁, S₂⟩
  have := squares_equal b d x y f' h z u BD DX XY YB FH HZ ZU UF ⟨S₁, S₂, e₁⟩
  exact Proportional.eq_of_eq r.symm this

/-- Cylinders on equal bases with equal heights are equal [Prop. 12.11]. -/
theorem cylinders_equal {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point}
    {α β : Circle} (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β)
    (hh : Space.dist t o = Space.dist t₁ o₁) (hb : areaOf (disc α) = areaOf (disc β)) :
    volumeOf (cylinder t o π α) = volumeOf (cylinder t₁ o₁ ρ β) :=
  Proportional.eq_of_eq (proposition_11 t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂, hh⟩).2 hb

section
variable {t o : Space.Point} {π : Space.Plane} {o' : Point} {α : Circle}

/-- The volume of the upright solid on the base `α` of the height `x`, on the side of
`t`. -/
noncomputable def cylV (π : Space.Plane) (t : Space.Point) (α : Circle) (x : ℝ) : ℝ :=
  volumeOf (columnOver π t x (disc α))

/-- A cylinder on `α` with the axis `po` is the upright solid of that height. -/
theorem cylinder_eq {p : Space.Point} (hp : p.sameSide t π) :
    volumeOf (cylinder p o π α) = cylV π t α (Space.dist p o) := by
  unfold cylinder cylV
  rw [columnOver_side hp]

/-- A cylinder is a magnitude. -/
theorem cylinder_pos (C : Cone t o π o' α) : 0 < volumeOf (cylinder t o π α) := by
  obtain ⟨u, ou⟩ := exists_lift π (stages C.1 0).v
  obtain ⟨hp, -⟩ := pyramids_as_circles C C rfl 0 ou ou
  have := cylinder_stage C 0 u ou
  linarith

/-- Cylinders on the base `α` laid one on another, with the axes `oK`, `KT`: the cylinder
`oT` is the two together, and the cylinder `KT` is the cylinder `oS` of the same height
[Prop. 12.11]. -/
theorem stack (C : Cone t o π o' α) {K T S : Space.Point} (hKT : Space.between o K T)
    (RT : RightToPlane T o π) (sT : T.sameSide t π) (RS : RightToPlane S o π)
    (sS : S.sameSide t π) (hS : Space.dist S o = Space.dist T K) :
    cylV π t α (Space.dist T o) =
      cylV π t α (Space.dist K o) + cylV π t α (Space.dist S o) := by
  obtain ⟨ψ, Sl⟩ := exists_slice RT hKT
  have CT : Cone T o π o' α := ⟨C.1, C.2.1, RT⟩
  obtain ⟨k', β, CB, ⟨e', f', he, hf, hr⟩, h₁, h₂⟩ := Sl.cut CT
  have V := Sl.cut_volume CT h₁ h₂
  have E := cylinders_equal CB ⟨C.1, C.2.1, RS⟩ (by rw [hS, Space.dist_symm T K])
    (discs_equal k' f' o' e' β α ⟨CB.1, hf, C.1, he, hr.symm⟩)
  have sK : K.sameSide t π := Space.same_side_trans K T t π ⟨Sl.k_side, sT⟩
  rw [cylinder_eq sT, cylinder_eq sK, E, cylinder_eq sS] at V
  exact V

/-- The cylinders on `α` of the axes `oa` taken `m` times: the cylinder `m` times
[Prop. 12.11]. -/
theorem multiples (C : Cone t o π o' α) {a : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) : ∀ m : ℕ+, ∃ p : Space.Point, RightToPlane p o π ∧
      p.sameSide t π ∧ Space.dist p o = m * Space.dist a o ∧
      cylV π t α (Space.dist p o) = m * cylV π t α (Space.dist a o) := by
  intro m
  induction m using PNat.recOn with
  | one => exact ⟨a, Ra, sa, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨p, Rp, sp, hd, hV⟩ := ih
    have hpo : p ≠ o := Rp.ne
    have hao : a ≠ o := Ra.ne
    obtain ⟨Y, oY, pY⟩ := Space.line_from_points o p hpo.symm
    obtain ⟨z, zY, hz, hzd⟩ := beyond_space o p a o Y ⟨oY, pY, hpo.symm, hao⟩
    have hzo : z ≠ o := (Space.between_symm o p z hz).2.2.1.symm
    have Rz := RightToPlane.of_on_line p o z Y π ⟨Rp, pY, oY, zY, hzo⟩
    have sz : z.sameSide t π := Space.same_side_trans z p t π
      ⟨Space.same_side_symm p z π (Space.ray_same_side o p z π ⟨hz, Rp.1, Rz.2.1⟩), sp⟩
    have st := stack C hz Rz sz Ra sa (by rw [Space.dist_symm z p, hzd])
    have d₁ := dist_between o p z hz
    refine ⟨z, Rz, sz, ?_, ?_⟩
    · rw [Space.dist_symm z o, ← d₁, Space.dist_symm o p, hd, hzd]
      push_cast; ring
    · rw [st, hV]; push_cast; ring

/-- The higher cylinder on `α` is the greater. -/
theorem cylV_lt (C : Cone t o π o' α) {a b : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) (Rb : RightToPlane b o π) (sb : b.sameSide t π)
    (h : Space.dist a o < Space.dist b o) :
    cylV π t α (Space.dist a o) < cylV π t α (Space.dist b o) := by
  rcases above_le Rb Ra
    (Space.same_side_trans a t b π ⟨sa, Space.same_side_symm b t π sb⟩) h.le with e | hab
  · subst e; exact absurd h (lt_irrefl _)
  have hba : b ≠ a := (Space.between_symm b a o hab).2.1
  obtain ⟨S, RS, sS, hS⟩ := raise Ra.1 C.2.2.2.1 hba
  have st := stack C (Space.between_symm b a o hab).1 Rb sb RS sS
    (by rw [hS, Space.dist_symm b a])
  have := cylinder_pos (⟨C.1, C.2.1, RS⟩ : Cone S o π o' α)
  rw [cylinder_eq sS] at this
  linarith

/-- Cylinders on the same base are as their axes [Def. 5.5]: the axes and the cylinders
taken any number of times are the cylinders on the axes taken so many times
(`multiples`), and the greater axis has the greater cylinder (`cylV_lt`). -/
theorem axes_ratio (C : Cone t o π o' α) {a b : Space.Point} (Ra : RightToPlane a o π)
    (sa : a.sameSide t π) (Rb : RightToPlane b o π) (sb : b.sameSide t π) :
    cylinder a o π α ∶ cylinder b o π α ∷ seg a o ∶ seg b o := by
  have pa := cylinder_pos (⟨C.1, C.2.1, Ra⟩ : Cone a o π o' α)
  have pb := cylinder_pos (⟨C.1, C.2.1, Rb⟩ : Cone b o π o' α)
  have qa := dist_pos (fun e : a = o => Ra.2.1 (e ▸ Ra.1))
  have qb := dist_pos (fun e : b = o => Rb.2.1 (e ▸ Rb.1))
  have ea := cylinder_eq (o := o) (α := α) sa
  have eb := cylinder_eq (o := o) (α := α) sb
  refine Proportional.symm ⟨qa, qb, pa, pb, Elements.Book6.proportion_of_val ?_ ?_ ?_⟩
  · intro m n h
    show (n : ℝ) * volumeOf (cylinder b o π α) < m * volumeOf (cylinder a o π α)
    have h : (n : ℝ) * Space.dist b o < m * Space.dist a o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq]
    exact cylV_lt C Rq sq Rp sp (by rw [hp, hq]; exact h)
  · intro m n h
    show (m : ℝ) * volumeOf (cylinder a o π α) = n * volumeOf (cylinder b o π α)
    have h : (m : ℝ) * Space.dist a o = n * Space.dist b o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq, hp, hq, h]
  · intro m n h
    show (m : ℝ) * volumeOf (cylinder a o π α) < n * volumeOf (cylinder b o π α)
    have h : (m : ℝ) * Space.dist a o < n * Space.dist b o := h
    obtain ⟨p, Rp, sp, hp, Vp⟩ := multiples C Ra sa m
    obtain ⟨q, Rq, sq, hq, Vq⟩ := multiples C Rb sb n
    rw [ea, eb, ← Vp, ← Vq]
    exact cylV_lt C Rp sp Rq sq (by rw [hp, hq]; exact h)

end

/--
If a cylinder is cut by a plane which is parallel to the opposite planes, then as the
cylinder is to the cylinder, so the axis to the axis. The cylinder has the axis `to` on
the circle `α` of `π`, and `ψ`, parallel to `π`, meets the axis at `k`: on the side of
the base it leaves the cylinder `ko` on `α`, on the side of `t` the cylinder `tk` on a
circle `β` of `ψ` equal to `α` (`Slice.cut`). Let axes equal to `ok` be laid along the
axis any number of times, and cylinders conceived on them (`multiples`): they are equal
to one another, having the same height and equal bases [Prop. 12.11], so the cylinder on
the axis taken so many times is so many times the cylinder `ko`; and likewise for `kt`,
the cylinder `tk` being the cylinder on `α` of the same height [Prop. 12.11]. And as
axis exceeds axis, so cylinder exceeds cylinder (`cylV_lt`); so as the axis `ok` is to
`kt`, so the cylinder to the cylinder [Def. 5.5, `axes_ratio`].
-/
theorem proposition_13 : ∀ (t o k : Space.Point) (π ψ : Space.Plane) (o' : Point)
    (α : Circle), Cone t o π o' α ∧ ParallelPlanes π ψ ∧ k.onPlane ψ ∧
    Space.between o k t →
    ∃ (k' : Point) (β : Circle), Cone t k ψ k' β ∧
      cylinder t o π α ∩ halfSpace ψ o = cylinder k o π α ∧
      cylinder t o π α ∩ halfSpace ψ t = cylinder t k ψ β ∧
      cylinder k o π α ∶ cylinder t k ψ β ∷ seg o k ∶ seg k t := by
  rintro t o k π ψ o' α ⟨C, P, kψ, hk⟩
  have Sl : Slice t o k π ψ := ⟨C.2.2, P, kψ, hk⟩
  obtain ⟨k', β, CB, ⟨e', f', he, hf, hr⟩, h₁, h₂⟩ := Sl.cut C
  refine ⟨k', β, CB, h₁, h₂, ?_⟩
  have hko : k ≠ o := (Space.between_symm o k t hk).2.1.symm
  have hto : t ≠ o := C.2.2.ne
  have htk : t ≠ k := (Space.between_symm o k t hk).2.2.2.1.symm
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t o hto
  have kT := Space.between_on_line_1 o k t T ⟨hk, oT, tT⟩
  have Rk := RightToPlane.of_on_line t o k T π ⟨C.2.2, tT, oT, kT, hko⟩
  -- the cylinder `tk` is the cylinder `so` on `α` of the same height [Prop. 12.11]
  obtain ⟨s, Rs, ss, hs⟩ := raise C.2.2.1 C.2.2.2.1 htk
  have E := cylinders_equal CB ⟨C.1, C.2.1, Rs⟩ hs.symm
    (discs_equal k' f' o' e' β α ⟨CB.1, hf, C.1, he, hr.symm⟩)
  exact Proportional.of_size (axes_ratio C Rk Sl.k_side Rs ss) rfl E.symm
    (Space.dist_symm k o)
    (by show Space.dist s o = Space.dist k t; rw [hs, Space.dist_symm])

end Elements.Book12
