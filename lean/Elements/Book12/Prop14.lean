import Elements.Book12.Prop13

set_option systemE.smt false

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

section
variable {t o t₁ o₁ : Space.Point} {π ρ : Space.Plane} {o' p' : Point} {α β : Circle}

/-- A cone is a magnitude. -/
theorem cone_pos (C : Cone t o π o' α) : 0 < size (cone t π α) := by
  obtain ⟨u, ou⟩ := exists_lift π (stages C.1 0).v
  obtain ⟨hp, -⟩ := pyramids_as_circles C C rfl 0 ou ou
  exact lt_trans hp (cone_stage C 0 u ou)

/-- Cones are as the cylinders of the same bases and heights, their triples
[Props. 12.10, 5.15]. -/
theorem cones_as_cylinders (C₁ : Cone t o π o' α) (C₂ : Cone t₁ o₁ ρ p' β) :
    cone t π α ∶ cone t₁ ρ β ∷ cylinder t o π α ∶ cylinder t₁ o₁ ρ β :=
  Proportional.of_triple (cone_pos C₁) (cone_pos C₂) (proposition_10 t o π o' α C₁)
    (proposition_10 t₁ o₁ ρ p' β C₂)

/-- Cylinders with the same axis on circles about the same centre with equal radii are
the same. -/
theorem cylinder_congr (C₁ : Cone t o π o' α) (C₂ : Cone t o π p' β) {e f : Point}
    (he : e.onCircle α) (hf : f.onCircle β) (hr : |(o'─e)| = |(p'─f)|) :
    cylinder t o π α = cylinder t o π β := by
  have : placed π (disc α) = placed π (disc β) := by
    ext q
    rw [mem_placed_disc C₁.1 C₁.2.1 he, mem_placed_disc C₂.1 C₂.2.1 hf, hr]
  unfold cylinder columnOver
  rw [this]

end

/--
Cones and cylinders which are on equal bases are to one another as their heights. The
cylinders have the axes `to`, `t₁o₁` on the equal circles `α` of `π`, `β` of `ρ`. Let the
axis `t₁o₁` be produced to `n`, `o₁n` equal to `to`, and the cylinder on the axis `t₁n`
conceived, on the circle `γ` of the plane `ρ'` through `n` parallel to `ρ`. The cylinders
`to` on `α` and `o₁n` on `γ` have the same height, and so are as their bases
[Prop. 12.11]: and the bases are equal, so the cylinders are equal. And the cylinder `t₁n`
is cut by `ρ`, parallel to its opposite planes, into the cylinder `o₁n` and the cylinder
`t₁o₁`: so as the one is to the other, so the axis `no₁` to `o₁t₁` [Prop. 12.13]. So as
the cylinder `to` is to the cylinder `t₁o₁`, so the axis `to` to `t₁o₁`; and the cones
are as the cylinders [Prop. 12.10].
-/
theorem proposition_14 : ∀ (t o t₁ o₁ : Space.Point) (π ρ : Space.Plane) (o' p' : Point)
    (α β : Circle), Cone t o π o' α ∧ Cone t₁ o₁ ρ p' β ∧ size (disc α) = size (disc β) →
    cone t π α ∶ cone t₁ ρ β ∷ seg t o ∶ seg t₁ o₁ ∧
    cylinder t o π α ∶ cylinder t₁ o₁ ρ β ∷ seg t o ∶ seg t₁ o₁ := by
  rintro t o t₁ o₁ π ρ o' p' α β ⟨C₁, C₂, hb⟩
  have hto : t ≠ o := fun e => C₁.2.2.2.1 (e ▸ C₁.2.2.1)
  have ht₁ : t₁ ≠ o₁ := fun e => C₂.2.2.2.1 (e ▸ C₂.2.2.1)
  -- the axis produced to `n`, and the plane `ρ'` through `n` parallel to `ρ`
  obtain ⟨T, tT, oT⟩ := Space.line_from_points t₁ o₁ ht₁
  obtain ⟨n, nT, hn, dn⟩ := beyond_space t₁ o₁ t o T ⟨tT, oT, ht₁, hto⟩
  have hno : n ≠ o₁ := (Space.between_symm t₁ o₁ n hn).2.2.2.1.symm
  have Rn := RightToPlane.of_on_line t₁ o₁ n T ρ ⟨C₂.2.2, tT, oT, nT, hno⟩
  obtain ⟨d, e, AD, AE, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_two_lines C₂.2.2.1
  obtain ⟨ρ', nρ', P⟩ := Elements.Book11.parallel_plane n o₁ d e AD AE ρ
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Rn.2.1⟩
  have htn : t₁ ≠ n := (Space.between_symm t₁ o₁ n hn).2.2.1
  have Rt := perp_of_parallel (fun p h h' => P p h' h) C₂.2.2 tT oT nT nρ' tT htn
  have Sl : Slice t₁ n o₁ ρ' ρ := ⟨Rt, P, C₂.2.2.1, (Space.between_symm t₁ o₁ n hn).1⟩
  -- the circle `γ` of `ρ'` about `n`, equal to `β`
  obtain ⟨f', hf'⟩ := exists_point_on_circle β
  obtain ⟨f, of⟩ := Space.push_point f' ρ
  obtain ⟨q, qρ', -, -, hq⟩ := Sl.foot (Space.over_on_plane ρ f' f of)
  obtain ⟨n', on⟩ := Space.pull_point n ρ' nρ'
  obtain ⟨q', oq⟩ := Space.pull_point q ρ' qρ'
  have hr : |(n'─q')| = |(p'─f')| := by
    rw [← Space.over_dist ρ' n' q' n q ⟨on, oq⟩,
      ← Space.over_dist ρ p' f' o₁ f ⟨C₂.2.1, of⟩, hq]
  have hpf : p' ≠ f' := by have := C₂.1; euclid_finish
  have hnq : n' ≠ q' := fun h => by
    have h₁ : |(n'─q')| = 0 := zero_segment_onlyif n' q' h
    have h₂ : 0 < size (p'─f') := size_segment_pos.mpr hpf
    rw [size_segment] at h₂
    linarith
  obtain ⟨γ, hn', hq'⟩ := circle_from_points n' q' hnq
  have Cγ : Cone t₁ n ρ' n' γ := ⟨hn', on, Rt⟩
  -- the cylinder `t₁n` cut by `ρ`
  obtain ⟨-, β', -, -, hβ', r₁⟩ := proposition_13 t₁ n o₁ ρ' ρ n' γ
    ⟨Cγ, P, C₂.2.2.1, Sl.hk⟩
  obtain ⟨k'', β'', CB'', ⟨e'', f'', he'', hf'', hr''⟩, -, hβ''⟩ := Sl.cut Cγ
  have E₁ : cylinder t₁ o₁ ρ β' = cylinder t₁ o₁ ρ β := by
    rw [← hβ', hβ'']
    exact cylinder_congr CB'' C₂ hf'' hf' (by
      rw [← hr'', ← hr]
      euclid_finish)
  -- the cylinders `to` and `o₁n` are equal [Prop. 12.11]
  have Cn : Cone o₁ n ρ' n' γ :=
    ⟨hn', on, RightToPlane.of_on_line t₁ n o₁ T ρ' ⟨Rt, tT, nT, oT, hno.symm⟩⟩
  have E₂ := cylinders_equal C₁ Cn dn.symm
    ((show areaOf (disc α) = areaOf (disc β) from hb).trans
      (discs_equal p' f' n' q' β γ ⟨C₂.1, hf', hn', hq', hr.symm⟩))
  have cyl : cylinder t o π α ∶ cylinder t₁ o₁ ρ β ∷ seg t o ∶ seg t₁ o₁ :=
    Proportional.of_size r₁ E₂.symm (by rw [E₁]) (by
      show Space.dist n o₁ = Space.dist t o; rw [Space.dist_symm, dn])
      (Space.dist_symm o₁ t₁)
  exact ⟨(cones_as_cylinders C₁ C₂).trans cyl, cyl⟩

end Elements.Book12
