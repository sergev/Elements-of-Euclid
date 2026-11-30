import Elements.Book11.Prop03
import Elements.Book12.Lemmas

/-
Pyramids as parts of space: planes through a straight line of a plane, the crossbar in
space (a point within the planes of a pyramid is on a straight line from the apex to the
base), and convex solids. A convex solid within the four planes of a pyramid, having its
angles, is the pyramid (`tetra`).
-/

namespace Elements.Book12

open Elements.Book5 Elements.Book6 Elements.Book11

/-! Planes through a straight line of the base -/

/-- The straight line joining points on one side of `L` does not meet `L`. -/
theorem no_cross : ∀ (p q x : Point) (L : Line),
    p.sameSide q L ∧ between p x q → ¬ x.onLine L := by
  rintro p q x L ⟨h, hb⟩
  euclid_finish

section
variable {π σ : Space.Plane} {L' : Line} {L : Space.Line}

/-- A point common to the plane `π` and another plane `σ` through its straight line `L`
is on `L` [Prop. 11.3]. -/
theorem on_section (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {z : Space.Point} (zπ : z.onPlane π) (zσ : z.onPlane σ) : z.onLine L := by
  by_contra hz
  obtain ⟨a', ha'⟩ := line_nonempty L'
  obtain ⟨b', hb'⟩ := exists_distincts_points_on_line L' a'
  obtain ⟨a, oa⟩ := Space.push_point a' π
  obtain ⟨b, ob⟩ := Space.push_point b' π
  have aL := oa.push_on oL ha'
  have bL := ob.push_on oL hb'.2
  have hab : a ≠ b := fun h => hb'.1 (Space.over_inj π a' b' b ⟨h ▸ oa, ob⟩)
  have hπ := Space.over_line_in_plane π L' L oL
  exact hne (Space.plane_unique a b z L π σ ⟨hab, aL, bL, hz,
    Space.on_plane_of_in_plane a L π ⟨aL, hπ⟩, Space.on_plane_of_in_plane b L π ⟨bL, hπ⟩,
    zπ, Space.on_plane_of_in_plane a L σ ⟨aL, hσ⟩,
    Space.on_plane_of_in_plane b L σ ⟨bL, hσ⟩, zσ⟩)

/-- Points of `π` on one side of its straight line `L` are on one side of another plane
`σ` through `L`: the converse of `pull_same_side`. -/
theorem push_same_side (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {p' q' : Point} {p q : Space.Point} (op : π.over p' p) (oq : π.over q' q)
    (h : p'.sameSide q' L') : p.sameSide q σ := by
  have pπ := Space.over_on_plane π p' p op
  have qπ := Space.over_on_plane π q' q oq
  have hp : ¬ p.onPlane σ := fun hp => same_side_not_on_line p' q' L' h
    (op.pull_on oL (on_section oL hσ hne pπ hp))
  have hq : ¬ q.onPlane σ := fun hq => same_side_not_on_line q' p' L' (by euclid_finish)
    (oq.pull_on oL (on_section oL hσ hne qπ hq))
  by_contra hs
  obtain ⟨x, xσ, hx⟩ := Space.cross_plane p q σ ⟨hp, hq, hs⟩
  have xπ := Space.between_on_plane p x q π ⟨hx, pπ, qπ⟩
  obtain ⟨x', ox⟩ := Space.pull_point x π xπ
  exact no_cross p' q' x' L' ⟨h, op.pull_between ox oq hx⟩
    (ox.pull_on oL (on_section oL hσ hne xπ xσ))

/-- A point of `π` is on the side of `x` of the plane `σ` through `L`, or in it, just
when it is so of `L` in `π`. -/
theorem halfSpace_iff (oL : π.overLine L' L) (hσ : L.inPlane σ) (hne : π ≠ σ)
    {q' x' : Point} {q x : Space.Point} (oq : π.over q' q) (ox : π.over x' x) :
    q ∈ halfSpace σ x ↔ q' ∈ halfPlane L' x' := by
  have qπ := Space.over_on_plane π q' q oq
  constructor
  · rintro (h | h)
    · exact Or.inl (oq.pull_on oL (on_section oL hσ hne qπ h))
    · exact Or.inr (pull_same_side q x L q' x' L' π σ ⟨oq, ox, oL, hσ, h⟩)
  · rintro (h | h)
    · exact Or.inl (Space.on_plane_of_in_plane q L σ ⟨oq.push_on oL h, hσ⟩)
    · exact Or.inr (push_same_side oL hσ hne oq ox h)

end

/-- A straight line from a point `t` of a plane `σ` has its points on the side of `σ` of
its end, or in `σ` with it. -/
theorem ray_halfSpace {t p q x : Space.Point} {σ : Space.Plane} (tσ : t.onPlane σ)
    (h : Space.between t p q) : p ∈ halfSpace σ x ↔ q ∈ halfSpace σ x := by
  by_cases hq : q.onPlane σ
  · have hp := Space.between_on_plane t p q σ ⟨h, tσ, hq⟩
    exact ⟨fun _ => Or.inl hq, fun _ => Or.inl hp⟩
  · exact halfSpace_mem (Space.ray_same_side t p q σ ⟨h, tσ, hq⟩)

/-! The crossbar -/

/-- Three points of a plane, the third off every straight line through the other two: a
triangle of System E's plane. -/
theorem pull_tri {σ : Space.Plane} {a b c : Space.Point} (aσ : a.onPlane σ)
    (bσ : b.onPlane σ) (cσ : c.onPlane σ) (hab : a ≠ b)
    (hc : ∀ X : Space.Line, a.onLine X → b.onLine X → ¬ c.onLine X) :
    ∃ (a' b' c' : Point) (AB BC CA : Line), σ.over a' a ∧ σ.over b' b ∧ σ.over c' c ∧
      formTriangle a' b' c' AB BC CA := by
  obtain ⟨a', oa⟩ := Space.pull_point a σ aσ
  obtain ⟨b', ob⟩ := Space.pull_point b σ bσ
  obtain ⟨c', oc⟩ := Space.pull_point c σ cσ
  obtain ⟨X, aX, bX⟩ := Space.line_from_points a b hab
  have hca : c ≠ a := fun e => hc X aX bX (e ▸ aX)
  have hcb : c ≠ b := fun e => hc X aX bX (e ▸ bX)
  have h₁ : a' ≠ b' := oa.pull_ne ob hab
  have h₂ : b' ≠ c' := ob.pull_ne oc hcb.symm
  have h₃ : c' ≠ a' := oc.pull_ne oa hca
  obtain ⟨AB, hAB⟩ := line_from_points a' b' h₁
  obtain ⟨BC, hBC⟩ := line_from_points b' c' h₂
  obtain ⟨CA, hCA⟩ := line_from_points c' a' h₃
  obtain ⟨Y, oY⟩ := Space.push_line AB σ
  have hcAB : ¬ c'.onLine AB := fun h => hc Y (oa.push_on oY hAB.1)
    (ob.push_on oY hAB.2) (oc.push_on oY h)
  exact ⟨a', b', c', AB, BC, CA, oa, ob, oc, by euclid_finish⟩

/-- Two points of a line on one ray from `o`. -/
theorem same_ray : ∀ (o x y : Point) (M : Line),
    o.onLine M ∧ x.onLine M ∧ y.onLine M ∧ x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ ¬ between x o y →
    between o x y ∨ between o y x := by
  rintro o x y M ⟨ho, hx, hy, hxo, hyo, hxy, hb⟩
  rcases between_points o x y M ⟨hxo.symm, hxy, hyo, ho, hx, hy⟩ with h | h | h
  · exact Or.inl h
  · exact absurd h hb
  · exact Or.inr h

/-- A point `p` within the angle `aob` (or on its sides) is on a ray from `o` meeting the
base `ab` at `q` [the crossbar]. -/
theorem angle_ray : ∀ (o a b p : Point) (OA OB AB : Line),
    formTriangle o a b OA AB OB ∧ p ≠ o ∧ (p.onLine OA ∨ p.sameSide b OA) ∧
    (p.onLine OB ∨ p.sameSide a OB) →
    ∃ q : Point, (q = a ∨ q = b ∨ between a q b) ∧
      (q = p ∨ between o p q ∨ between o q p) := by
  rintro o a b p OA OB AB ⟨T, hpo, h₁ | h₁, h₂ | h₂⟩
  · exfalso; exact hpo (by euclid_finish)
  · exact ⟨a, Or.inl rfl, by
      by_cases e : a = p
      · exact Or.inl e
      · right
        exact same_ray o p a OA ⟨by euclid_finish, h₁, by euclid_finish, hpo,
          by euclid_finish,
          fun h => e h.symm, by euclid_finish⟩⟩
  · exact ⟨b, Or.inr (Or.inl rfl), by
      by_cases e : b = p
      · exact Or.inl e
      · right
        exact same_ray o p b OB ⟨by euclid_finish, h₂, by euclid_finish, hpo,
          by euclid_finish,
          fun h => e h.symm, by euclid_finish⟩⟩
  · obtain ⟨OP, hOP⟩ := line_from_points o p hpo.symm
    have hs := sum_angles_onlyif o a b p OA OB (by euclid_finish)
    have hpos : 0 < ∠ p:o:b := by euclid_finish
    obtain ⟨g, hg, hb⟩ := crossbar a o b p OA OB AB OP ⟨by euclid_finish, ⟨hOP.1, hOP.2,
      hpo.symm⟩, h₁, by linarith⟩
    refine ⟨g, Or.inr (Or.inr hb), ?_⟩
    by_cases e : g = p
    · exact Or.inl e
    · right
      exact same_ray o p g OP ⟨hOP.1, hOP.2, hg, hpo, by euclid_finish, fun h => e h.symm,
        by euclid_finish⟩

/-- A point `p` within the three planes through `o` and the sides of the triangle `abc` of
`σ` (on them, or towards the opposite angles), on the side of `o` of `σ` or in it, and
off the straight line `ob`: the straight line from `o` through `p` meets `σ` at `p` or
beyond it. In the plane through `o`, `b`, `p`: its section with `σ` passes within the
angle `abc` and meets `ac` at `d`, and `p` is within the angle `bod` [the crossbar]. -/
theorem ray_off {σ δab δbc δca : Space.Plane} {o a b c p : Space.Point} {OB : Space.Line}
    (ho : ¬ o.onPlane σ) (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab)
    (cab : ¬ c.onPlane δab)
    (obc : o.onPlane δbc) (bbc : b.onPlane δbc) (cbc : c.onPlane δbc)
    (abc : ¬ a.onPlane δbc)
    (oca : o.onPlane δca) (cca : c.onPlane δca) (aca : a.onPlane δca)
    (bca : ¬ b.onPlane δca)
    (oOB : o.onLine OB) (bOB : b.onLine OB) (hpOB : ¬ p.onLine OB)
    (h₁ : p ∈ halfSpace δab c) (h₂ : p ∈ halfSpace δbc a) (h₃ : p ∈ halfSpace δca b)
    (hσ : p ∈ halfSpace σ o) :
    ∃ q : Space.Point, q.onPlane σ ∧ (p = q ∨ Space.between o p q) := by
  have hob : o ≠ b := fun e => ho (e ▸ bσ)
  have hOBab := Space.line_in_plane o b OB δab ⟨hob, oOB, bOB, oab, bab⟩
  have hOBbc := Space.line_in_plane o b OB δbc ⟨hob, oOB, bOB, obc, bbc⟩
  obtain ⟨τ, oτ, bτ, pτ⟩ := Space.plane_from_points o b p
  have hOBτ := Space.line_in_plane o b OB τ ⟨hob, oOB, bOB, oτ, bτ⟩
  obtain ⟨ℓ, hℓσ, hℓτ, hℓ⟩ := Elements.Book11.proposition_3 b σ τ
    ⟨fun e => ho (e ▸ oτ), bσ, bτ⟩
  have bℓ := hℓ b bσ bτ
  have on := fun (x : Space.Point) (X : Space.Line) (ρ : Space.Plane) (hx : x.onLine X)
      (hX : X.inPlane ρ) => Space.on_plane_of_in_plane x X ρ ⟨hx, hX⟩
  have hoℓ : ¬ o.onLine ℓ := fun h => ho (on o ℓ σ h hℓσ)
  -- in the plane `τ`: a point `d₀` of `ℓ` on the side of `p` of `ob`
  obtain ⟨o₁, oo⟩ := Space.pull_point o τ oτ
  obtain ⟨b₁, ob⟩ := Space.pull_point b τ bτ
  obtain ⟨p₁, op⟩ := Space.pull_point p τ pτ
  obtain ⟨OB₁, oOB₁⟩ := Space.pull_line OB τ hOBτ
  obtain ⟨ℓ₁, oℓ⟩ := Space.pull_line ℓ τ hℓτ
  obtain ⟨d₀₁, hd₀ℓ, hd₀s⟩ := point_on_line_same_side OB₁ ℓ₁ p₁ (by euclid_finish)
  obtain ⟨d₀, od₀⟩ := Space.push_point d₀₁ τ
  have d₀ℓ := od₀.push_on oℓ hd₀ℓ
  have d₀σ := on d₀ ℓ σ d₀ℓ hℓσ
  have hd₀b : d₀ ≠ b := by euclid_finish
  -- `d₀` is within the angle `abc`
  have tr : ∀ (δ : Space.Plane) (x : Space.Point), OB.inPlane δ → p ∈ halfSpace δ x →
      d₀ ∈ halfSpace δ x := by
    intro δ x hδ hp
    by_cases e : τ = δ
    · exact Or.inl (e ▸ Space.over_on_plane τ d₀₁ d₀ od₀)
    · exact (halfSpace_mem (push_same_side oOB₁ hδ e od₀ op hd₀s)).mpr hp
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b hab
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c hbc
  obtain ⟨CA, cCA, aCA⟩ := Space.line_from_points c a hca
  have hABσ := Space.line_in_plane a b AB σ ⟨hab, aAB, bAB, aσ, bσ⟩
  have hBCσ := Space.line_in_plane b c BC σ ⟨hbc, bBC, cBC, bσ, cσ⟩
  have hCAσ := Space.line_in_plane c a CA σ ⟨hca, cCA, aCA, cσ, aσ⟩
  have hABab := Space.line_in_plane a b AB δab ⟨hab, aAB, bAB, aab, bab⟩
  have hBCbc := Space.line_in_plane b c BC δbc ⟨hbc, bBC, cBC, bbc, cbc⟩
  have hCAca := Space.line_in_plane c a CA δca ⟨hca, cCA, aCA, cca, aca⟩
  have hcAB : ¬ c.onLine AB := fun h => cab (on c AB δab h hABab)
  obtain ⟨a₂, oa₂⟩ := Space.pull_point a σ aσ
  obtain ⟨b₂, ob₂⟩ := Space.pull_point b σ bσ
  obtain ⟨c₂, oc₂⟩ := Space.pull_point c σ cσ
  obtain ⟨d₀₂, od₀₂⟩ := Space.pull_point d₀ σ d₀σ
  obtain ⟨AB₂, oAB⟩ := Space.pull_line AB σ hABσ
  obtain ⟨BC₂, oBC⟩ := Space.pull_line BC σ hBCσ
  obtain ⟨CA₂, oCA⟩ := Space.pull_line CA σ hCAσ
  obtain ⟨ℓ₂, oℓ₂⟩ := Space.pull_line ℓ σ hℓσ
  have hσab : σ ≠ δab := fun e => ho (e ▸ oab)
  have hσbc : σ ≠ δbc := fun e => ho (e ▸ obc)
  obtain ⟨d₂, hd₁, hd₂⟩ := angle_ray b₂ a₂ c₂ d₀₂ AB₂ BC₂ CA₂
    ⟨by euclid_finish, by euclid_finish,
      (halfSpace_iff oAB hABab hσab od₀₂ oc₂).mp (tr δab c hOBab h₁),
      (halfSpace_iff oBC hBCbc hσbc od₀₂ oa₂).mp (tr δbc a hOBbc h₂)⟩
  obtain ⟨d, od⟩ := Space.push_point d₂ σ
  have d₂CA : d₂.onLine CA₂ := by rcases hd₁ with rfl | rfl | h <;> euclid_finish
  have dCA := od.push_on oCA d₂CA
  have dσ := Space.over_on_plane σ d₂ d od
  have dca := on d CA δca dCA hCAca
  have d₂ℓ : d₂.onLine ℓ₂ := by rcases hd₂ with rfl | h | h <;> euclid_finish
  have dτ := on d ℓ τ (od.push_on oℓ₂ d₂ℓ) hℓτ
  have hdb : d ≠ b := fun e => bca (e ▸ dca)
  have hod : o ≠ d := fun e => ho (e ▸ dσ)
  -- in `τ`: `p` within the angle `bod`
  obtain ⟨d₁, od₁⟩ := Space.pull_point d τ dτ
  have ray₁ := (over_ray ob od₁ od₀).mpr ((over_ray ob₂ od od₀₂).mp hd₂)
  have v₁ : p₁.sameSide d₁ OB₁ := by
    have : d₁.sameSide d₀₁ OB₁ := by rcases ray₁ with e | h | h <;> euclid_finish
    euclid_finish
  obtain ⟨OD, oOD, dOD⟩ := Space.line_from_points o d hod
  have hODca := Space.line_in_plane o d OD δca ⟨hod, oOD, dOD, oca, dca⟩
  have hODτ := Space.line_in_plane o d OD τ ⟨hod, oOD, dOD, oτ, dτ⟩
  obtain ⟨OD₁, oOD₁⟩ := Space.pull_line OD τ hODτ
  obtain ⟨BD, bBD, dBD⟩ := Space.line_from_points b d hdb.symm
  have hBDσ := Space.line_in_plane b d BD σ ⟨hdb.symm, bBD, dBD, bσ, dσ⟩
  have hBDτ := Space.line_in_plane b d BD τ ⟨hdb.symm, bBD, dBD, bτ, dτ⟩
  obtain ⟨BD₁, oBD₁⟩ := Space.pull_line BD τ hBDτ
  have hoBD : ¬ o.onLine BD := fun h => ho (on o BD σ h hBDσ)
  obtain ⟨q₁, hq₁, hq₂⟩ := angle_ray o₁ b₁ d₁ p₁ OB₁ OD₁ BD₁
    ⟨by euclid_finish, by euclid_finish, Or.inr v₁,
      (halfSpace_iff oOD₁ hODca (fun e => bca (e ▸ bτ)) op ob).mp h₃⟩
  obtain ⟨q, oq⟩ := Space.push_point q₁ τ
  have q₁BD : q₁.onLine BD₁ := by rcases hq₁ with rfl | rfl | h <;> euclid_finish
  have qσ := on q BD σ (oq.push_on oBD₁ q₁BD) hBDσ
  refine ⟨q, qσ, ?_⟩
  rcases hq₂ with e | h | h
  · exact Or.inl (Space.over_unique τ p₁ p q ⟨op, e ▸ oq⟩)
  · exact Or.inr (oo.push_between op oq h)
  · exfalso
    have hb := oo.push_between oq op h
    rcases hσ with h' | h'
    · have hqp : q ≠ p := (Space.between_symm o q p hb).2.2.2.1
      obtain ⟨QP, qQP, pQP⟩ := Space.line_from_points q p hqp
      exact ho (on o QP σ (Space.between_on_line_2 p q o QP
        ⟨(Space.between_symm o q p hb).1, pQP, qQP⟩)
        (Space.line_in_plane q p QP σ ⟨hqp, qQP, pQP, qσ, h'⟩))
    · exact Space.between_opposite o q p σ ⟨hb, qσ, ho⟩ (Space.same_side_symm _ _ σ h')

/-- The same for any point `p` but `o`: off `ob`, or off `oa`. -/
theorem ray_inside {σ δab δbc δca : Space.Plane} {o a b c p : Space.Point}
    (ho : ¬ o.onPlane σ) (aσ : a.onPlane σ) (bσ : b.onPlane σ) (cσ : c.onPlane σ)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab)
    (cab : ¬ c.onPlane δab)
    (obc : o.onPlane δbc) (bbc : b.onPlane δbc) (cbc : c.onPlane δbc)
    (abc : ¬ a.onPlane δbc)
    (oca : o.onPlane δca) (cca : c.onPlane δca) (aca : a.onPlane δca)
    (bca : ¬ b.onPlane δca)
    (h₁ : p ∈ halfSpace δab c) (h₂ : p ∈ halfSpace δbc a) (h₃ : p ∈ halfSpace δca b)
    (hσ : p ∈ halfSpace σ o) (hpo : p ≠ o) :
    ∃ q : Space.Point, q.onPlane σ ∧ (p = q ∨ Space.between o p q) := by
  have hoa : o ≠ a := fun e => ho (e ▸ aσ)
  have hob : o ≠ b := fun e => ho (e ▸ bσ)
  obtain ⟨OA, oOA, aOA⟩ := Space.line_from_points o a hoa
  obtain ⟨OB, oOB, bOB⟩ := Space.line_from_points o b hob
  by_cases hp : p.onLine OB
  · -- `p` on `ob`: then off `oa`, and the same from `a`
    have hpA : ¬ p.onLine OA := fun h => abc (Space.on_plane_of_in_plane a OB δbc
      ⟨Space.line_unique p o OA OB ⟨hpo, h, oOA, hp, oOB⟩ ▸ aOA,
        Space.line_in_plane o b OB δbc ⟨hob, oOB, bOB, obc, bbc⟩⟩)
    exact ray_off ho cσ aσ bσ hca hab hbc oca cca aca bca oab aab bab cab obc bbc cbc abc
      oOA aOA hpA h₃ h₁ h₂ hσ
  · exact ray_off ho aσ bσ cσ hab hbc hca oab aab bab cab obc bbc cbc abc oca cca aca bca
      oOB bOB hp h₁ h₂ h₃ hσ

/-- A point within the three planes through `o` and the sides of the triangle `abc` of
`σ` (on them or towards the opposite angles), and on the side of `o` of `σ`, is in the
pyramid on `abc` with the apex `o` (`ray_inside`). -/
theorem in_pyramid {σ δab δbc δca : Space.Plane} {o a b c p : Space.Point}
    {a' b' c' : Point} {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b)
    (oc : σ.over c' c) (T : formTriangle a' b' c' AB BC CA) (ho : ¬ o.onPlane σ)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab) (cab : ¬ c.onPlane
      δab)
    (obc : o.onPlane δbc) (bbc : b.onPlane δbc) (cbc : c.onPlane δbc) (abc : ¬ a.onPlane
      δbc)
    (oca : o.onPlane δca) (cca : c.onPlane δca) (aca : a.onPlane δca) (bca : ¬ b.onPlane
      δca)
    (h₁ : p ∈ halfSpace δab c) (h₂ : p ∈ halfSpace δbc a) (h₃ : p ∈ halfSpace δca b)
    (hσ : p ∈ halfSpace σ o) : p ∈ coneOver o σ (triangle a' b' c' AB BC CA) := by
  by_cases hpo : p = o
  · exact Or.inl hpo
  have aσ := Space.over_on_plane σ a' a oa
  have bσ := Space.over_on_plane σ b' b ob
  have cσ := Space.over_on_plane σ c' c oc
  have hab : a ≠ b := fun e => (by euclid_finish : a' ≠ b') (Space.over_inj σ a' b' a
      ⟨oa, e ▸ ob⟩)
  have hbc : b ≠ c := fun e => (by euclid_finish : b' ≠ c') (Space.over_inj σ b' c' b
      ⟨ob, e ▸ oc⟩)
  have hca : c ≠ a := fun e => (by euclid_finish : c' ≠ a') (Space.over_inj σ c' a' c
      ⟨oc, e ▸ oa⟩)
  -- the straight line from `o` through `p` meets `σ` at `q`, not before `p`
  obtain ⟨q, qσ, hq⟩ := ray_inside ho aσ bσ cσ hab hbc hca oab aab bab cab obc bbc cbc abc
    oca cca aca bca h₁ h₂ h₃ hσ hpo
  have tr : ∀ (δ : Space.Plane) (x : Space.Point), o.onPlane δ →
      p ∈ halfSpace δ x → q ∈ halfSpace δ x := by
    intro δ x hoδ hp
    rcases hq with rfl | h
    · exact hp
    · exact (ray_halfSpace hoδ h).mp hp
  obtain ⟨q', oq⟩ := Space.pull_point q σ qσ
  have side : ∀ (δ : Space.Plane) (L : Line) (x y z : Space.Point) (x' y' z' : Point),
      σ.over x' x → σ.over y' y → σ.over z' z → x' ≠ y' → x'.onLine L → y'.onLine L →
      x.onPlane δ → y.onPlane δ → ¬ z.onPlane δ → q ∈ halfSpace δ z →
      q' ∈ halfPlane L z' := by
    intro δ L x y z x' y' z' ox oy oz hxy hx hy xδ yδ zδ hq'
    obtain ⟨M, oM⟩ := Space.push_line L σ
    have xM := ox.push_on oM hx
    have yM := oy.push_on oM hy
    have hxy' : x ≠ y := fun e => hxy (Space.over_inj σ x' y' x ⟨ox, e ▸ oy⟩)
    have hMδ := Space.line_in_plane x y M δ ⟨hxy', xM, yM, xδ, yδ⟩
    have hne : σ ≠ δ := fun e => zδ (e ▸ Space.over_on_plane σ z' z oz)
    exact (halfSpace_iff oM hMδ hne oq oz).mp hq'
  have t₁ := side δab AB a b c a' b' c' oa ob oc (by euclid_finish) (by euclid_finish)
    (by euclid_finish) aab bab cab (tr δab c oab h₁)
  have t₂ := side δbc BC b c a b' c' a' ob oc oa (by euclid_finish) (by euclid_finish)
    (by euclid_finish) bbc cbc abc (tr δbc a obc h₂)
  have t₃ := side δca CA c a b c' a' b' oc oa ob (by euclid_finish) (by euclid_finish)
    (by euclid_finish) cca aca bca (tr δca b oca h₃)
  exact Or.inr ⟨q, ⟨q', ⟨⟨t₁, t₂⟩, t₃⟩, oq⟩, hq⟩

/-- A closed half-space has the straight lines joining its points. -/
theorem halfSpace_between {δ : Space.Plane} {x u w y : Space.Point}
    (hu : u ∈ halfSpace δ x) (hw : w ∈ halfSpace δ x) (h : Space.between u y w) :
    y ∈ halfSpace δ x := by
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact Or.inl (Space.between_on_plane u y w δ ⟨h, hu, hw⟩)
  · exact Or.inr (Space.same_side_trans y w x δ
      ⟨Space.ray_same_side u y w δ ⟨h, hu, (Space.same_side_not_on w x δ hw).1⟩, hw⟩)
  · exact Or.inr (Space.same_side_trans y u x δ
      ⟨Space.ray_same_side w y u δ ⟨(Space.between_symm u y w h).1, hw,
        (Space.same_side_not_on u x δ hu).1⟩, hu⟩)
  · have := Space.between_same_side u y w δ ⟨h, Space.same_side_trans u x w δ
      ⟨hu, Space.same_side_symm w x δ hw⟩⟩
    exact Or.inr (Space.same_side_trans y u x δ ⟨Space.same_side_symm u y δ this, hu⟩)

/-- A sphere has the straight lines joining its points [Prop. 3.2]. -/
theorem sphere_between {o u w y : Space.Point} {r : ℝ} (hu : Space.dist o u ≤ r)
    (hw : Space.dist o w ≤ r) (h : Space.between u y w) : Space.dist o y ≤ r := by
  obtain ⟨ρ, oρ, uρ, wρ⟩ := Space.plane_from_points o u w
  have yρ : y.onPlane ρ := Space.between_on_plane u y w ρ ⟨h, uρ, wρ⟩
  obtain ⟨o', oo⟩ := Space.pull_point o ρ oρ
  obtain ⟨u', ou⟩ := Space.pull_point u ρ uρ
  obtain ⟨w', ow⟩ := Space.pull_point w ρ wρ
  obtain ⟨y', oy⟩ := Space.pull_point y ρ yρ
  have hb := ou.pull_between oy ow h
  rw [oo.dist ou] at hu
  rw [oo.dist ow] at hw
  rw [oo.dist oy]
  -- the circle about `o'` through the further of `u'`, `w'`
  have hne : u' ≠ w' := by euclid_finish
  have key : ∀ (u w : Point), (u = u' ∧ w = w' ∨ u = w' ∧ w = u') →
      |(o'─u)| ≤ |(o'─w)| → |(o'─y')| ≤ |(o'─w)| := by
    intro u w e hle
    have hw0 : o' ≠ w := by
      intro hw0
      subst hw0
      have h0 : |(o'─o')| = 0 := zero_segment_onlyif o' o' rfl
      have : |(o'─u)| = 0 := by have := segment_gte_zero (o'─u); linarith
      have hu0 : o' = u := by euclid_finish
      subst hu0
      rcases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> exact hne (by rw [← e₁, ← e₂]) |>.elim
    obtain ⟨γ, hγ⟩ := circle_from_points o' w hw0
    have hu' : ¬ u.outsideCircle γ := by
      rcases lt_or_eq_of_le hle with h | h <;> euclid_finish
    have : y'.insideCircle γ := by
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact circle_points_between u w y' γ ⟨hu', by euclid_finish, hb⟩
      · exact circle_points_between w u y' γ ⟨by euclid_finish, hu', hb⟩
    euclid_finish
  rcases le_total |(o'─u')| |(o'─w')| with h' | h'
  · exact le_trans (key u' w' (Or.inl ⟨rfl, rfl⟩) h') hw
  · exact le_trans (key w' u' (Or.inr ⟨rfl, rfl⟩) h') hu

/-- A pyramid is in any solid which has its angles and the straight lines joining its
points. -/
theorem pyramid_sub {σ : Space.Plane} {o a b c : Space.Point} {a' b' c' : Point}
    {AB BC CA : Line} (oa : σ.over a' a) (ob : σ.over b' b) (oc : σ.over c' c)
    (T : formTriangle a' b' c' AB BC CA) (X : Set Space.Point)
    (hX : ∀ u w y, u ∈ X → w ∈ X → Space.between u y w → y ∈ X) (ho : o ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (hc : c ∈ X) : coneOver o σ (triangle a' b' c' AB BC CA) ⊆ X := by
  rintro p (rfl | ⟨q, ⟨q', ⟨⟨t₁, t₂⟩, t₃⟩, oq⟩, hpq⟩)
  · exact ho
  have hq : q ∈ X := by
    by_cases e : q' = a'
    · rw [Space.over_unique σ q' q a ⟨oq, e ▸ oa⟩]; exact ha
    obtain ⟨y', hy, hqy⟩ := triangle_ray a' b' c' q' AB BC CA ⟨T, t₁, t₂, t₃, e⟩
    obtain ⟨y, oy⟩ := Space.push_point y' σ
    have hyX : y ∈ X := by
      rcases hy with rfl | rfl | h
      · rw [Space.over_unique σ _ y b ⟨oy, ob⟩]; exact hb
      · rw [Space.over_unique σ _ y c ⟨oy, oc⟩]; exact hc
      · exact hX b c y hb hc (ob.push_between oy oc h)
    rcases hqy with rfl | h
    · rw [Space.over_unique σ _ q y ⟨oq, oy⟩]; exact hyX
    · exact hX a y q ha hyX (oa.push_between oq oy h)
  rcases hpq with rfl | h
  · exact hq
  · exact hX o q p ho hq h

/-- Convex solids: those having the straight lines joining their points. -/
def SConvex (X : Set Space.Point) : Prop :=
  ∀ u w y, u ∈ X → w ∈ X → Space.between u y w → y ∈ X

theorem SConvex.inter {X Y : Set Space.Point} (hX : SConvex X) (hY : SConvex Y) :
    SConvex (X ∩ Y) := fun u w y hu hw h => ⟨hX u w y hu.1 hw.1 h, hY u w y hu.2 hw.2 h⟩

theorem sconvex_halfSpace (δ : Space.Plane) (x : Space.Point) : SConvex (halfSpace δ x) :=
  fun _ _ _ hu hw h => halfSpace_between hu hw h

/-- A solid made of straight lines from `o`: with a point, it has the line from `o`
produced beyond it. -/
def SCone (o : Space.Point) (X : Set Space.Point) : Prop :=
  ∀ x w, x ∈ X → Space.between o x w → w ∈ X

theorem SCone.inter {o : Space.Point} {X Y : Set Space.Point} (hX : SCone o X)
    (hY : SCone o Y) : SCone o (X ∩ Y) :=
  fun x w hx h => ⟨hX x w hx.1 h, hY x w hx.2 h⟩

theorem scone_halfSpace {o : Space.Point} {δ : Space.Plane} (hoδ : o.onPlane δ)
    (x : Space.Point) : SCone o (halfSpace δ x) :=
  fun _ _ hy h => (ray_halfSpace hoδ h).mp hy

/-- A convex solid with the angles of the pyramid `oabc`, within its four planes, is the
pyramid (`in_pyramid`, `pyramid_sub`). -/
theorem tetra {σ δab δbc δca : Space.Plane} {o a b c : Space.Point} (aσ : a.onPlane σ)
    (bσ : b.onPlane σ) (cσ : c.onPlane σ) (hab : a ≠ b) (ho : ¬ o.onPlane σ)
    (oab : o.onPlane δab) (aab : a.onPlane δab) (bab : b.onPlane δab)
    (cab : ¬ c.onPlane δab) (obc : o.onPlane δbc) (bbc : b.onPlane δbc)
    (cbc : c.onPlane δbc) (abc : ¬ a.onPlane δbc) (oca : o.onPlane δca)
    (cca : c.onPlane δca) (aca : a.onPlane δca) (bca : ¬ b.onPlane δca)
    (X : Set Space.Point) (hX : SConvex X) (Xo : o ∈ X) (Xa : a ∈ X) (Xb : b ∈ X)
    (Xc : c ∈ X)
    (Xin : X ⊆ halfSpace δab c ∩ halfSpace δbc a ∩ halfSpace δca b ∩ halfSpace σ o) :
    volumeOf X = Space.volume a b c o := by
  obtain ⟨a', b', c', AB, BC, CA, oa, ob, oc, T⟩ := pull_tri aσ bσ cσ hab
    (fun Y aY bY cY => cab (Space.on_plane_of_in_plane c Y δab
      ⟨cY, Space.line_in_plane a b Y δab ⟨hab, aY, bY, aab, bab⟩⟩))
  rw [← volume_pyramid a' b' c' AB BC CA a b c o σ T oa ob oc ho]
  congr 1
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := Xin hp
    exact in_pyramid oa ob oc T ho oab aab bab cab obc bbc cbc abc oca cca aca bca h₁ h₂
      h₃ h₄
  · exact pyramid_sub oa ob oc T X hX Xo Xa Xb Xc

end Elements.Book12
