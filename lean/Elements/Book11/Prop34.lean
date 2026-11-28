import Elements.Book11.Prop33

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 64000000 in
/-- The bases of equal parallelepipeds `abcd`-`efgh`, `pqrs`-`p'q'r's'` are reciprocally
proportional to their heights `xy`, `uv`; and parallelepipeds whose bases are reciprocally
proportional to their heights are equal. Euclid: the solid on `pqrs` with the height `xy`
is to `abcd`-`efgh` as the bases [Prop. 11.32], and to `pqrs`-`p'q'r's'` as the heights
[Props. 11.25, 6.1]; the solid standing at right angles to its base for any [Props. 11.29,
11.30]; so [Props. 5.7, 5.9, 5.11]. -/
theorem proposition_34 : ∀ (a b c d e f g h p q r s p' q' r' s' x y u v : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧ x.onPlane π₂ ∧
    RightToPlane x y π₁ ∧ u.onPlane ρ₂ ∧ RightToPlane u v ρ₁ →
    (size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') ↔
      pgram a b c d ∶ pgram p q r s ∷ seg u v ∶ seg x y) := by
  rintro a b c d e f g h p q r s p' q' r' s' x y u v π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, hx, Rx, hu, Ru⟩
  -- the solid standing at right angles on `pqrs` with the same upper plane [Prop. 11.30]
  obtain ⟨p₁, q₁, r₁, s₁, μ₁', μ₂', ν₁', ν₂', Qr, Rp, Rq, Rr, Rs, hQr⟩ :=
    to_right p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ Q
  have Qr₀ := Qr
  obtain ⟨hρ, hμ, hν, p₁', q₁', r₁', s₁', p₂, q₂, r₂, s₂, pμ, qμ, -, -, sμ,
    rμ, -, -, pν, sν,
    -, -, qν, rν, -, -⟩ := Qr₀
  have := hμ p pμ
  have := hμ q qμ
  have := hν p pν
  have := hν s sν
  have hxy : x ≠ y := fun h => Rx.2.1 (h ▸ Rx.1)
  -- below `pqrs`, on `p₁p` produced, `pt` equal to `xy`
  have hp₁ : p₁ ≠ p := fun h => Rp.2.1 (h ▸ Rp.1)
  obtain ⟨PP, p₁PP, pPP⟩ := Space.line_from_points p₁ p hp₁
  obtain ⟨t, tPP, hbt, hpt⟩ := beyond_space p₁ p x y PP ⟨p₁PP, pPP, hp₁, hxy⟩
  have htp : t ≠ p := (Space.between_symm _ _ _ hbt).2.2.2.1.symm
  have Rt := RightToPlane.of_on_line p₁ p t PP ρ₁ ⟨Rp, p₁PP, pPP, tPP, htp⟩
  -- the solid on `pqrs` with the height `xy`, below it [Props. 11.15, 11.12]
  obtain ⟨PQ, pPQ, qPQ⟩ := Space.line_from_points p q (by euclid_finish)
  obtain ⟨SR, sSR, rSR⟩ := Space.line_from_points s r (by euclid_finish)
  obtain ⟨PS, pPS, sPS⟩ := Space.line_from_points p s (by euclid_finish)
  obtain ⟨QR, qQR, rQR⟩ := Space.line_from_points q r (by euclid_finish)
  obtain ⟨κ, tκ, hκ⟩ := parallel_plane t p q s PQ PS ρ₁ ⟨pPQ, qPQ, pPS, sPS,
    by euclid_finish, by euclid_finish, fun h => hμ s (by euclid_finish) sμ,
    by euclid_finish, by euclid_finish, Rt.2.1⟩
  have hρκ : ParallelPlanes ρ₁ κ := fun z h₁ h₂ => hκ z h₂ h₁
  obtain ⟨q₃, q₃κ, Rq₃⟩ := top_exists q t ρ₁ κ ⟨q₁', tκ, hρκ⟩
  obtain ⟨r₃, r₃κ, Rr₃⟩ := top_exists r t ρ₁ κ ⟨r₁', tκ, hρκ⟩
  obtain ⟨s₃, s₃κ, Rs₃⟩ := top_exists s t ρ₁ κ ⟨s₁', tκ, hρκ⟩
  obtain ⟨σ₃, pσ₃, qσ₃, tσ₃⟩ := Space.plane_from_points p q t
  obtain ⟨σ₄, sσ₄, rσ₄, s₃σ₄⟩ := Space.plane_from_points s r s₃
  obtain ⟨τ₃, pτ₃, sτ₃, tτ₃⟩ := Space.plane_from_points p s t
  obtain ⟨τ₄, qτ₄, rτ₄, q₃τ₄⟩ := Space.plane_from_points q r q₃
  have Qs := right_solid p q r s t q₃ r₃ s₃ PQ SR PS QR ρ₁ κ σ₃ σ₄ τ₃ τ₄ ⟨hρκ, pPQ, qPQ,
    sSR, rSR, pPS, sPS, qQR, rQR, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish,
    fun z h₁ h₂ => hμ z (by euclid_finish) (by euclid_finish),
    fun z h₁ h₂ => hν z (by euclid_finish) (by euclid_finish), tκ, q₃κ, r₃κ, s₃κ, Rt, Rq₃,
    Rr₃, Rs₃, pσ₃, qσ₃, tσ₃, sσ₄, rσ₄, s₃σ₄, pτ₃, sτ₃, tτ₃, qτ₄, rτ₄, q₃τ₄⟩
  -- as the bases, of the same height [Prop. 11.32]
  have h₁ := proposition_32 a b c d e f g h p q r s t q₃ r₃ s₃ π₁ π₂ σ₁ σ₂
    τ₁ τ₂ ρ₁ κ σ₃ σ₄
    τ₃ τ₄ (Space.dist x y) ⟨P, Qs, ⟨x, y, hx, Rx, rfl⟩, ⟨t, p, tκ, Rt, by
      rw [Space.dist_symm t p]; exact hpt⟩⟩
  -- as the heights, on the same base [Props. 11.32, 6.1]
  have h₂ := corner_ratio p p₁ q₁ q s s₁ r₁ r t q₃ s₃ r₃ r μ₁' μ₂' ν₁' ν₂' ρ₁ ρ₂ σ₃ σ₄ τ₃
    τ₄ ρ₁ κ ⟨Qr.turn₁.turn₂, Qs.turn₁.turn₂, hbt⟩
  have hh := height_unique p₁ p ρ₁ ρ₂ (Space.dist u v) ⟨hρ, ⟨u, v, hu, Ru, rfl⟩, p₂, Rp⟩
  have h₃ : seg u v ∶ seg x y ∷ solid p q r s p' q' r' s' ∶ solid p q r s t q₃ r₃ s₃ :=
    Proportional.of_size h₂ (by rw [size_seg, size_seg, Space.dist_symm p p₁, hh]) hpt
      (by rw [hQr, ← size_solid_turn₁ p q r s p₁ q₁ r₁ s₁, ← size_solid_turn₂])
      (by rw [← size_solid_turn₁ p q r s t q₃ r₃ s₃, ← size_solid_turn₂])
  constructor
  · intro hPQ
    exact Proportional.trans (Proportional.of_size h₁ rfl rfl hPQ rfl) h₃.symm
  · intro h
    exact Proportional.eq_left (Proportional.trans (Proportional.trans h₁.symm h) h₃) rfl

/-- What 11.34 assumes (Fitzpatrick's note): (a) equal parallelepipeds on equal bases have
equal heights; (b) of equal parallelepipeds on unequal bases, the one on the lesser base
has the greater height. Here from 11.34 itself and Def. 5.5. Missed by Euclid. -/
theorem proposition_34_heights :
    ∀ (a b c d e f g h p q r s p' q' r' s' x y u v : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧ x.onPlane π₂ ∧
    RightToPlane x y π₁ ∧ u.onPlane ρ₂ ∧ RightToPlane u v ρ₁ ∧
    size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') →
    (size (pgram a b c d) = size (pgram p q r s) → Space.dist x y = Space.dist u v) ∧
    (size (pgram a b c d) < size (pgram p q r s) → Space.dist u v < Space.dist x y) := by
  rintro a b c d e f g h p q r s p' q' r' s' x y u v π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, hx, Rx, hu, Ru, hPQ⟩
  obtain ⟨h₁, h₂, h₃, h₄, h⟩ := (proposition_34 a b c d e f g h p q r s p'
    q' r' s' x y u v
    π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ⟨P, Q, hx, Rx, hu, Ru⟩).mp hPQ
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have := (h.eq 1 1).mp (mag_inj.mpr hb)
    exact (mag_inj.mp this).symm
  · have := (h.lt 1 1).mp (mag_lt.mpr hb)
    exact mag_lt.mp this

end Elements.Book11
