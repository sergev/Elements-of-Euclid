import Elements.Book12.Prop01
import Elements.Book12.Prop05

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

theorem off_of_sameSide : ∀ (a b : Point) (L : Line), a.sameSide b L → ¬ a.onLine L := by
  intro a b L h
  euclid_finish

/-- A triangle `a'b'c'` placed on the plane `π`, and a point `g` off the plane: the
pyramid on it with the apex `g`. -/
theorem base_triangle {π : Space.Plane} {a' b' c' : Point} {L : Line}
    {a b c g : Space.Point} (hL : distinctPointsOnLine b' c' L) (ha' : ¬ a'.onLine L)
    (oa : π.over a' a) (ob : π.over b' b) (oc : π.over c' c) (hg : ¬ g.onPlane π) :
    SolidAngle g a b c ∧ a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧
      Space.area a b c = Triangle.area △ a':b':c' := by
  have ha := Space.over_on_plane π a' a oa
  have hb := Space.over_on_plane π b' b ob
  have hc := Space.over_on_plane π c' c oc
  obtain ⟨M, hM⟩ := Space.push_line L π
  have hbM : b.onLine M := Space.over_on_line π b' L b M ⟨ob, hM, hL.1⟩
  have hcM : c.onLine M := Space.over_on_line π c' L c M ⟨oc, hM, hL.2.1⟩
  have haM : ¬ a.onLine M := fun h => ha' (Space.over_on_line' π a' L a M ⟨oa, hM, h⟩)
  have hbc : b ≠ c := fun h => hL.2.2 (Space.over_inj π b' c' b ⟨ob, h ▸ oc⟩)
  refine ⟨fun σ hgσ haσ hbσ hcσ => hg ?_, ha, hb, hc,
    Space.over_area π a' b' c' a b c ⟨oa, ob, oc⟩⟩
  rw [Space.plane_unique b c a M π σ ⟨hbc, hbM, hcM, haM, hb, hc, ha, hbσ, hcσ, haσ⟩]
  exact hgσ

section
variable {X Y X' Z W Z' U V : Type} [Figure X Area] [Figure Y Area] [Figure X' Area]
  [Figure Z Volume] [Figure W Volume] [Figure Z' Volume] [Figure U Area]
  [Figure V Volume]

/-- Prop. 5.24 for areas and solids: if `p` is to `q` as `r` to `s`, and `p'` to `q` as
`r'` to `s`, then `p`, `p'` together are to `q` as `r`, `r'` together to `s`; `u`, `v`
are the sums. The fourth proportional of 5.18 is a fact of the model (`solid_fourth`). -/
theorem Proportional.join {p : X} {q : Y} {p' : X'} {r : Z} {s : W} {r' : Z'} {u : U}
    {v : V} (h : p ∶ q ∷ r ∶ s) (h' : p' ∶ q ∷ r' ∶ s) (hu : size u = size p + size p')
    (hv : size v = size r + size r') : u ∶ q ∷ v ∶ s := by
  obtain ⟨hp, hq, hr, hs, H⟩ := h
  have H' := h'.elim h'.1 hq h'.2.2.1 hs
  have t := Elements.Book5.proposition_24 H H' (solid_fourth _ _ _)
  have hu' : 0 < size u := by rw [hu]; exact add_pos hp h'.1
  have hv' : 0 < size v := by rw [hv]; exact add_pos hr h'.2.2.1
  rw [mag_add (r := u) (hr := hu') hu.symm, mag_add (r := v) (hr := hv') hv.symm] at t
  exact ⟨hu', hq, hv', hs, t⟩

end

/-- The pyramid `g` on the polygon `v`, and the pyramid `defh` of the same height: the
triangles about `v 0` are to `def` as the pyramids on them to `defh` [Prop. 12.5], so
any number of them together [Prop. 5.24]. -/
theorem fan_ratio {π ρ : Space.Plane} {n : ℕ} {v : ℕ → Space.Point} {v' : ℕ → Point}
    {L : ℕ → Line} {g d e f h : Space.Point} {t : ℝ} (P : PolygonOn π n v v' L)
    (H : ApexHeight g π t) (S : SolidAngle h d e f) (hd : d.onPlane ρ) (he : e.onPlane ρ)
    (hf : f.onPlane ρ) (H' : ApexHeight h ρ t) : ∀ k, k ≤ n →
    (⟨fan v' (k + 1)⟩ : Sized Area) ∶ tri d e f ∷
      (⟨sfan g v (k + 1)⟩ : Sized Volume) ∶ pyramid d e f h := by
  obtain ⟨q, R, -⟩ := id H
  have hg : ¬ g.onPlane π := R.2.1
  -- each triangle, with the pyramid on it
  have T : ∀ k, k ≤ n → tri (v 0) (v (k + 1)) (v (k + 2)) ∶ tri d e f ∷
      pyramid (v 0) (v (k + 1)) (v (k + 2)) g ∶ pyramid d e f h := by
    intro k hk
    have hs := P.1.side₁ hk
    obtain ⟨S₁, a₁, b₁, c₁, -⟩ := base_triangle (P.1.2.2.1 (k + 1))
      (off_of_sameSide _ _ _ hs) (P.2 0) (P.2 (k + 1)) (P.2 (k + 2)) hg
    exact proposition_5 _ _ _ g d e f h π ρ t ⟨S₁, S, a₁, b₁, c₁, hd, he, hf, H, H'⟩
  have A : ∀ k, k ≤ n → Triangle.area △ v' 0 : v' (k + 1) : v' (k + 2) =
      Space.area (v 0) (v (k + 1)) (v (k + 2)) := fun k _ =>
    (Space.over_area π _ _ _ _ _ _ ⟨P.2 0, P.2 (k + 1), P.2 (k + 2)⟩).symm
  intro k
  induction k with
  | zero =>
    intro hk
    refine Proportional.of_size (T 0 hk) ?_ rfl ?_ rfl
    · show Space.area _ _ _ = fan v' 1
      simp only [fan, A 0 hk, zero_add]
    · show Space.volume _ _ _ _ = sfan g v 1
      simp only [sfan, zero_add]
  | succ k ih =>
    intro hk
    refine Proportional.join (ih (by omega)) (T (k + 1) hk) ?_ rfl
    show fan v' (k + 1 + 1) = fan v' (k + 1) + Space.area _ _ _
    simp only [fan, A (k + 1) hk]

/--
Pyramids of the same height, with polygons as bases, are to one another as their bases.
The pyramids `g`, `h` are on the polygons `v`, `w` of the planes `π`, `ρ`, of any number
of sides. The triangles of `v` about `v 0` are each to the triangle `w 0`, `w 1`, `w 2`
as the pyramids on them [Prop. 12.5], so the polygon `v` is to that triangle as the
pyramid `g` to the pyramid on it [Prop. 5.24]; and likewise the polygon `w`. So, via
equality, as the polygon `v` is to `w`, so the pyramid `g` to `h` [Prop. 5.22].
-/
theorem proposition_6 : ∀ (n m : ℕ) (v w : ℕ → Space.Point) (v' w' : ℕ → Point)
    (L M : ℕ → Line) (g h : Space.Point) (π ρ : Space.Plane) (t : ℝ),
    PolygonOn π n v v' L ∧ PolygonOn ρ m w w' M ∧ ApexHeight g π t ∧ ApexHeight h ρ t →
    polygon n v' ∶ polygon m w' ∷ pyramidOn g n v ∶ pyramidOn h m w := by
  rintro n m v w v' w' L M g h π ρ t ⟨P, Q, H, H'⟩
  -- the first triangle of `w`, and the pyramid on it
  obtain ⟨q, R, -⟩ := id H'
  obtain ⟨S, a₁, b₁, c₁, -⟩ := base_triangle (Q.1.2.2.1 1)
    (off_of_sameSide _ _ _ (Q.1.side₁ (Nat.zero_le m))) (Q.2 0) (Q.2 1) (Q.2 2) R.2.1
  have r₁ := fan_ratio P H S a₁ b₁ c₁ H' n le_rfl
  have r₂ := fan_ratio Q H' S a₁ b₁ c₁ H' m le_rfl
  exact Proportional.of_size (r₁.exAequali r₂.inv) rfl rfl rfl rfl

end Elements.Book12
