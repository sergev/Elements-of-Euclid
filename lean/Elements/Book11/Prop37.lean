import Elements.Book11.Prop36

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6 Magnitude

namespace CubedRatio'

variable {X Y Z W : Type} {K L : Type} [Magnitude K] [Kind K] [Magnitude L] [Kind L]
  [Figure X K] [Figure Y K] [Figure Z L] [Figure W L]

/-- Ratios cubed of the same ratio are the same: of the continued proportionals `x`, `y`
and `x'`, `y'`, each to the next as the other [Prop. 5.11], so the extremes [Prop. 5.22].
Missed by Euclid (Fitzpatrick's note on 11.37). -/
theorem same {X' Y' Z' W' : Type} {K' L' : Type} [Magnitude K'] [Kind K'] [Magnitude L']
    [Kind L'] [Figure X' K'] [Figure Y' K'] [Figure Z' L'] [Figure W' L']
    {p : X} {q : Y} {r : Z} {s : W} {p' : X'} {q' : Y'} {r' : Z'} {s' : W'}
    (h : CubedRatio' p q r s) (h' : CubedRatio' p' q' r' s') (hr : r ∶ s ∷ r' ∶ s') :
    p ∶ q ∷ p' ∶ q' := by
  obtain ⟨hp, hq, hr₀, hs, x, y, h₁, h₂, h₃⟩ := h
  obtain ⟨hp', hq', hr₀', hs', x', y', h₁', h₂', h₃'⟩ := h'
  have hr := hr.elim hr₀ hs hr₀' hs'
  have e₁ := Elements.Book5.proposition_11 (Elements.Book5.proposition_11 h₁ hr)
    h₁'.symm
  have e₂ := Elements.Book5.proposition_11 (Elements.Book5.proposition_11 h₂ hr)
    h₂'.symm
  have e₃ := Elements.Book5.proposition_11 (Elements.Book5.proposition_11 h₃ hr)
    h₃'.symm
  exact ⟨hp, hq, hp', hq', Elements.Book5.proposition_22'
    (Elements.Book5.proposition_22' e₁ e₂) e₃⟩

/-- Equal figures in the cubed ratio of `r : s` have `r` equal to `s`: if `r` exceeded
`s`, each continued proportional would exceed the next [Def. 5.5], and the first the last.
Missed by Euclid (Fitzpatrick's note on 11.37). -/
theorem eq {p : X} {q : Y} {r : Z} {s : W} (h : CubedRatio' p q r s)
    (hpq : size p = size q) : size r = size s := by
  obtain ⟨hp, hq, hr, hs, x, y, h₁, h₂, h₃⟩ := h
  have hP : mag p hp = mag q hq := mag_congr hpq
  rcases lt_trichotomy (mag r hr) (mag s hs) with e | e | e
  · have l₁ := (h₁.lt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    have l₂ := (h₂.lt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    have l₃ := (h₃.lt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    rw [one_mult, one_mult] at l₁ l₂ l₃
    exact absurd (hP ▸ lt_trans (lt_trans l₁ l₂) l₃) (lt_irrefl _)
  · exact mag_inj.mp e
  · have l₁ := (h₁.gt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    have l₂ := (h₂.gt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    have l₃ := (h₃.gt 1 1).mpr (by rw [one_mult, one_mult]; exact e)
    rw [one_mult, one_mult] at l₁ l₂ l₃
    exact absurd (hP ▸ lt_trans (lt_trans l₃ l₂) l₁) (lt_irrefl _)

end CubedRatio'

/-- Similar parallelograms, the other way round. -/
theorem SimilarPgrams.symm {a b c d e f g h : Space.Point}
    (S : SimilarPgrams a b c d e f g h) : SimilarPgrams e f g h a b c d :=
  let ⟨k₁, k₂, k₃, k₄, r₁, r₂, r₃, r₄⟩ := S
  ⟨k₁.symm, k₂.symm, k₃.symm, k₄.symm, r₁.symm, r₂.symm, r₃.symm, r₄.symm⟩

/-- Parallelograms similar to the same are similar [Prop. 6.21]. -/
theorem SimilarPgrams.trans {a b c d e f g h a' b' c' d' : Space.Point}
    (S : SimilarPgrams a b c d e f g h) (S' : SimilarPgrams e f g h a' b' c' d') :
    SimilarPgrams a b c d a' b' c' d' :=
  let ⟨k₁, k₂, k₃, k₄, r₁, r₂, r₃, r₄⟩ := S
  let ⟨k₁', k₂', k₃', k₄', r₁', r₂', r₃', r₄'⟩ := S'
  ⟨k₁.trans k₁', k₂.trans k₂', k₃.trans k₃', k₄.trans k₄', r₁.trans r₁', r₂.trans r₂',
    r₃.trans r₃', r₄.trans r₄'⟩

theorem SimilarSolids.symm {a b c d e f g h a' b' c' d' e' f' g' h' : Space.Point}
    (S : SimilarSolids a b c d e f g h a' b' c' d' e' f' g' h') :
    SimilarSolids a' b' c' d' e' f' g' h' a b c d e f g h :=
  let ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := S
  ⟨s₁.symm, s₂.symm, s₃.symm, s₄.symm, s₅.symm, s₆.symm⟩

theorem SimilarSolids.trans
    {a b c d e f g h a' b' c' d' e' f' g' h' a'' b'' c'' d'' e'' f'' g'' h''
      : Space.Point}
    (S : SimilarSolids a b c d e f g h a' b' c' d' e' f' g' h')
    (S' : SimilarSolids a' b' c' d' e' f' g' h' a'' b'' c'' d'' e'' f'' g'' h'') :
    SimilarSolids a b c d e f g h a'' b'' c'' d'' e'' f'' g'' h'' :=
  let ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := S
  let ⟨s₁', s₂', s₃', s₄', s₅', s₆'⟩ := S'
  ⟨s₁.trans s₁', s₂.trans s₂', s₃.trans s₃', s₄.trans s₄', s₅.trans s₅', s₆.trans s₆'⟩

/-- The edge `ab` of a parallelepiped: `a`, `b` are on the parallel planes `τ₁`, `τ₂`. -/
theorem Parallelepiped.ne_ab {a b c d e f g h : Space.Point}
    {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane}
    (P : Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂) : a ≠ b := by
  obtain ⟨-, -, hτ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aτ, -, -, -, bτ, -, -,
    -⟩ := P
  exact fun h' => hτ a aτ (h' ▸ bτ)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- If four straight lines `ab`, `a'b'`, `kl`, `k'l'` are proportional, the similar and
similarly described parallelepipeds on them are proportional; and if the solids are
proportional, so are the lines. Euclid: the solids are in the cubed ratios of the lines
[Prop. 11.33], and the cubed ratios of the same ratio are the same (missed). Conversely,
`kz` with `ab : a'b' :: kl : kz` [Prop. 6.12], and on it a solid similar to the third
[Prop. 11.27]; it is equal to the fourth [Prop. 5.9], so `kz` is `k'l'` (missed). -/
theorem proposition_37 : ∀ (a b c d e f g h a' b' c' d' e' f' g' h'
    k l m n o t u v k' l' m' n' o' t' u' v' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
      ρ₁' ρ₂' μ₁' μ₂' ν₁' ν₂' : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a' b' c' d' e' f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧
    SimilarSolids a b c d e f g h a' b' c' d' e' f' g' h' ∧
    Parallelepiped k l m n o t u v ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    Parallelepiped k' l' m' n' o' t' u' v' ρ₁' ρ₂' μ₁' μ₂' ν₁' ν₂' ∧
    SimilarSolids k l m n o t u v k' l' m' n' o' t' u' v' →
    (seg a b ∶ seg a' b' ∷ seg k l ∶ seg k' l' ↔
      solid a b c d e f g h ∶ solid a' b' c' d' e' f' g' h' ∷
        solid k l m n o t u v ∶ solid k' l' m' n' o' t' u' v') := by
  intro a b c d e f g h a' b' c' d' e' f' g' h' k l m n o t u v k' l' m' n' o' t' u' v'
    π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ρ₁' ρ₂' μ₁' μ₂' ν₁' ν₂'
    ⟨P₁, P₂, S₁, P₃, P₄, S₂⟩
  -- the solids are in the cubed ratios of the sides [Prop. 11.33]
  have C₁ := proposition_33 a b c d e f g h a' b' c' d' e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁'
    π₂' σ₁' σ₂' τ₁' τ₂' ⟨P₁, P₂, S₁⟩
  have C₂ := proposition_33 k l m n o t u v k' l' m' n' o' t' u' v' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ρ₁'
    ρ₂' μ₁' μ₂' ν₁' ν₂' ⟨P₃, P₄, S₂⟩
  refine ⟨fun hr => CubedRatio'.same C₁ C₂ hr, fun hS => ?_⟩
  -- `kz` on `kl` with `ab : a'b' :: kl : kz` [Prop. 6.12]
  have hkl := P₃.ne_ab
  obtain ⟨KL, kKL, lKL⟩ := Space.line_from_points k l hkl
  obtain ⟨z, -, hzk, -, hR⟩ := fourth_on_ray k l l a b a' b' KL ⟨kKL, lKL, hkl, hkl,
    P₁.ne_ab, P₂.ne_ab⟩
  -- on `kz` a solid similar to the third [Prop. 11.27]
  obtain ⟨m₅, n₅, o₅, t₅, u₅, v₅, ρ₅, ρ₅', μ₅, μ₅', ν₅, ν₅', P₅, S₅⟩ :=
    proposition_27 k z k l m n o t u v ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ⟨hzk.symm, P₃⟩
  have C₃ := proposition_33 k l m n o t u v k z m₅ n₅ o₅ t₅ u₅ v₅ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ρ₅
    ρ₅' μ₅ μ₅' ν₅ ν₅' ⟨P₃, P₅, S₅.symm⟩
  -- the first to the second as the third to it, so it is equal to the fourth [Prop. 5.9]
  have h₁ := CubedRatio'.same C₁ C₃ hR
  have h₂ : solid k l m n o t u v ∶ solid k z m₅ n₅ o₅ t₅ u₅ v₅ ∷
      solid k l m n o t u v ∶ solid k' l' m' n' o' t' u' v' := h₁.symm.trans hS
  have h₃ := Proportional.eq_right h₂ rfl
  -- similar and equal, on `kz` and `k'l'`: `kz` is `k'l'` [Prop. 11.33]. Missed by
  -- Euclid.
  have C₄ := proposition_33 k z m₅ n₅ o₅ t₅ u₅ v₅ k' l' m' n' o' t' u' v' ρ₅ ρ₅' μ₅ μ₅' ν₅
    ν₅' ρ₁' ρ₂' μ₁' μ₂' ν₁' ν₂' ⟨P₅, P₄, S₅.trans S₂⟩
  exact Proportional.of_size hR rfl rfl rfl (CubedRatio'.eq C₄ h₃)

end Elements.Book11
