import Elements.Book11.Prop34

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-- In a plane, `hk` parallel to `gl`, with `h` on the ray `ag` and `k`, `l` on one
straight line through `a`: `k` is on the ray `al`. -/
theorem ray_of_parallels : ∀ (a g h l k : Point) (AG AL GL HK : Line),
    a.onLine AG ∧ g.onLine AG ∧ h.onLine AG ∧ a.onLine AL ∧ l.onLine AL ∧ k.onLine AL ∧
    g.onLine GL ∧ l.onLine GL ∧ h.onLine HK ∧ k.onLine HK ∧ ¬ GL.intersectsLine HK ∧
    g ≠ a ∧ h ≠ a ∧ g ≠ h ∧ l ≠ a ∧ k ≠ a ∧ ¬ l.onLine AG ∧ ¬ k.onLine AG ∧
    ¬ between h a g → ¬ between k a l := by
  euclid_intros
  rcases between_points a h g AG (by euclid_finish) with h₁ | h₁ | h₁
  · euclid_finish
  · exact absurd h₁ ‹_›
  · euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Points `g`, `h` on a ray from `a` in the plane `π` have their feet `l`, `k` on a ray
from `a`: the perpendiculars are parallel [Prop. 11.6], so in one plane with `ag`, which
cuts `π` in a straight line [Prop. 11.3]. -/
theorem feet_on_ray : ∀ (a g h l k : Space.Point) (AG : Space.Line) (π : Space.Plane),
    a.onPlane π ∧ a.onLine AG ∧ g.onLine AG ∧ h.onLine AG ∧ h ≠ a ∧
    ¬ Space.between h a g ∧ RightToPlane g l π ∧ RightToPlane h k π ∧ l ≠ a →
    k ≠ a ∧ Space.angle g a l = Space.angle h a k := by
  rintro a g h l k AG π ⟨ha, aAG, gAG, hAG, hha, hb, Rg, Rh, hla⟩
  have hgπ := Rg.2.1
  have hhπ := Rh.2.1
  have hga : g ≠ a := fun h => hgπ (h ▸ ha)
  have hlg : l ≠ g := fun h => hgπ (h ▸ Rg.1)
  have hkh : k ≠ h := fun h' => hhπ (h' ▸ Rh.1)
  obtain ⟨GL, gGL, lGL⟩ := Space.line_from_points g l hlg.symm
  obtain ⟨HK, hHK, kHK⟩ := Space.line_from_points h k hkh.symm
  by_cases hgh : g = h
  · subst hgh
    have hkl : k = l := by
      by_contra hne
      obtain ⟨_, _, _, h'⟩ := proposition_6 g k g l HK GL π
        ⟨Rh, Rg, hne, hHK, kHK, gGL, lGL⟩
      exact h' g hHK gGL
    exact ⟨hkl ▸ hla, hkl ▸ rfl⟩
  -- `l` is not `k` [Prop. 11.13]
  have hs : h.sameSide g π := same_side_on_ray h a g AG π
    ⟨ha, hgπ, aAG, gAG, hAG, hha, hb⟩
  have hlk : l ≠ k := by
    intro hlk
    subst hlk
    have := proposition_13 l g h GL π ⟨Rg, Rh, Space.same_side_symm h g π hs, lGL, gGL⟩
    have : GL = AG := Space.line_unique g h GL AG ⟨hgh, gGL, this, gAG, hAG⟩
    subst this
    exact hgπ (by euclid_finish)
  -- `gl`, `hk` parallel [Prop. 11.6], in a plane `ψ` with `ag`
  obtain ⟨ψ, hGLψ, hHKψ, hpar⟩ := proposition_6 g l h k GL HK π ⟨Rg, Rh, hlk, gGL, lGL,
    hHK, kHK⟩
  have haψ : a.onPlane ψ := by euclid_finish
  have hψ : π ≠ ψ := fun h' => hgπ (h' ▸ by euclid_finish)
  -- its section with `π` is a straight line `al` [Prop. 11.3]
  obtain ⟨AL, hALπ, hALψ, hAL⟩ := proposition_3 a π ψ ⟨hψ, ha, haψ⟩
  have aAL := hAL a ha haψ
  have lAL := hAL l Rg.1 (by euclid_finish)
  have kAL := hAL k Rh.1 (by euclid_finish)
  have hka : k ≠ a := by
    intro h'
    subst h'
    have : HK = AG := Space.line_unique h k HK AG ⟨hha, hHK, kHK, hAG, aAG⟩
    exact hpar g gGL (this ▸ gAG)
  have hlAG : ¬ l.onLine AG := fun h' => hgπ (by euclid_finish)
  have hkAG : ¬ k.onLine AG := fun h' => hgπ (by euclid_finish)
  have hgAL : ¬ g.onLine AL := fun h' => hgπ (by euclid_finish)
  -- `k` on the ray `al`
  have hkl : ¬ Space.between k a l := by
    obtain ⟨a', oa⟩ := Space.pull_point a ψ haψ
    obtain ⟨g', og⟩ := Space.pull_point g ψ (by euclid_finish)
    obtain ⟨h', oh⟩ := Space.pull_point h ψ (by euclid_finish)
    obtain ⟨l', ol⟩ := Space.pull_point l ψ (by euclid_finish)
    obtain ⟨k', ok⟩ := Space.pull_point k ψ (by euclid_finish)
    obtain ⟨AG', oAG⟩ := Space.pull_line AG ψ (by euclid_finish)
    obtain ⟨AL', oAL⟩ := Space.pull_line AL ψ hALψ
    obtain ⟨GL', oGL⟩ := Space.pull_line GL ψ hGLψ
    obtain ⟨HK', oHK⟩ := Space.pull_line HK ψ hHKψ
    have hp := pull_parallel GL HK GL' HK' ψ ⟨oGL, oHK, hpar⟩
    have on := fun (x : Space.Point) (x' : Point) (L : Space.Line) (L' : Line)
      (hx : ψ.over x' x) (hL : ψ.overLine L' L) (h : x.onLine L) =>
      Space.over_on_line' ψ x' L' x L ⟨hx, hL, h⟩
    have off := fun (x : Space.Point) (x' : Point) (L : Space.Line) (L' : Line)
      (hx : ψ.over x' x) (hL : ψ.overLine L' L) (h : ¬ x.onLine L) (h' : x'.onLine L') =>
      h (Space.over_on_line ψ x' L' x L ⟨hx, hL, h'⟩)
    have ne := fun (x y : Space.Point) (x' y' : Point) (hx : ψ.over x' x)
      (hy : ψ.over y' y)
      (h : x ≠ y) => Space.over_ne ψ x' y' x y ⟨hx, hy, h⟩
    intro hb'
    refine ray_of_parallels a' g' h' l' k' AG' AL' GL' HK' ⟨on _ _ _ _ oa oAG aAG,
      on _ _ _ _ og oAG gAG, on _ _ _ _ oh oAG hAG, on _ _ _ _ oa oAL aAL,
      on _ _ _ _ ol oAL lAL, on _ _ _ _ ok oAL kAL, on _ _ _ _ og oGL gGL,
      on _ _ _ _ ol oGL lGL, on _ _ _ _ oh oHK hHK, on _ _ _ _ ok oHK kHK, hp,
      ne _ _ _ _ og oa hga, ne _ _ _ _ oh oa hha, ne _ _ _ _ og oh hgh,
      ne _ _ _ _ ol oa hla, ne _ _ _ _ ok oa hka, off _ _ _ _ ol oAG hlAG,
      off _ _ _ _ ok oAG hkAG, fun h'' => hb (Space.over_between ψ _ _ _ _ _ _
        ⟨oh, oa, og, h''⟩)⟩ (Space.over_between' ψ _ _ _ _ _ _ ⟨ok, oa, ol, hb'⟩)
  refine ⟨hka, ?_⟩
  -- the angles at `a` along the rays [`angle_same_ray`]
  have a₁ := angle_same_ray g a l k AL ⟨aAL, lAL, kAL, hla, hka, fun h' => hkl
    (Space.between_symm _ _ _ h').1, hgAL⟩
  have a₂ := angle_same_ray k a g h AG ⟨aAG, gAG, hAG, hga, hha, fun h' => hb
    (Space.between_symm _ _ _ h').1, hkAG⟩
  rw [a₁, Space.angle_symm g a k ⟨hga, hka⟩, a₂, Space.angle_symm k a h ⟨hka, hha⟩]

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- If there are two equal plane angles `bac`, `edf`, and raised straight lines `ag`, `dm`
at their vertices contain equal angles with the original lines, and perpendiculars `gl`,
`mn` are drawn from points on them to the planes of the angles, then the lines `al`, `dn`
joining the feet to the vertices contain equal angles with the raised lines. Euclid lays
`ah` equal to `dm` on `ag`; its perpendicular `hk` has `k` on `al` [`feet_on_ray`], and
`hk`, `ak` are equal to `mn`, `dn` [Props. 1.26, 1.4, 1.47, 1.48, 11.8; here by
`raised_height`, proved in another way], so the angles at `a`, `d` are equal [Prop. 1.8].
-/
theorem proposition_35 : ∀ (a b c g l d e f m n : Space.Point)
    (AB AC DE DF : Space.Line) (π ρ : Space.Plane),
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a.onLine AB ∧ b.onLine AB ∧ a.onLine AC ∧
    c.onLine AC ∧ a ≠ b ∧ a ≠ c ∧ ¬ c.onLine AB ∧ d.onPlane ρ ∧ e.onPlane
      ρ ∧ f.onPlane ρ ∧
    d.onLine DE ∧ e.onLine DE ∧ d.onLine DF ∧ f.onLine DF ∧ d ≠ e ∧ d ≠ f ∧
    ¬ f.onLine DE ∧ RightToPlane g l π ∧ RightToPlane m n ρ ∧
    Space.angle b a c = Space.angle e d f ∧ Space.angle g a b = Space.angle m d e ∧
    Space.angle g a c = Space.angle m d f ∧ l ≠ a →
    Space.angle g a l = Space.angle m d n := by
  rintro a b c g l d e f m n AB AC DE DF π ρ
    ⟨ha, hb, hc, aAB, bAB, aAC, cAC, hab, hac, hcAB,
    hd, he, hf, dDE, eDE, dDF, fDF, hde, hdf, hfDE, Rg, Rm, k₁, k₂, k₃, hla⟩
  have hgπ := Rg.2.1
  have hmρ := Rm.2.1
  have hga : g ≠ a := fun h => hgπ (h ▸ ha)
  have hmd : m ≠ d := fun h => hmρ (h ▸ hd)
  -- `ah` on `ag` equal to `dm`, and `hk` perpendicular to the plane [Prop. 11.11]
  obtain ⟨AG, aAG, gAG⟩ := Space.line_from_points a g hga.symm
  obtain ⟨h, hAG, hha, hhb, hah⟩ := lay_space a g d m AG ⟨aAG, gAG, hga.symm, hmd.symm⟩
  have hhπ : ¬ h.onPlane π := fun h' => hgπ (by euclid_finish)
  obtain ⟨k, Rh⟩ := proposition_11 h π hhπ
  have hbAG : ¬ b.onLine AG := fun h' => hgπ (by euclid_finish)
  have hcAG : ¬ c.onLine AG := fun h' => hgπ (by euclid_finish)
  have b₁ := angle_same_ray b a h g AG ⟨aAG, hAG, gAG, hha, hga, hhb, hbAG⟩
  have c₁ := angle_same_ray c a h g AG ⟨aAG, hAG, gAG, hha, hga, hhb, hcAG⟩
  have := Space.angle_symm b a h ⟨hab.symm, hha⟩
  have := Space.angle_symm b a g ⟨hab.symm, hga⟩
  have := Space.angle_symm c a h ⟨hac.symm, hha⟩
  have := Space.angle_symm c a g ⟨hac.symm, hga⟩
  -- `hk`, `ak` equal to `mn`, `dn`
  obtain ⟨hk, hak⟩ := raised_height a b c h k d e f m n AB AC DE DF π ρ ⟨ha, hb, hc, aAB,
    bAB, aAC, cAC, hab, hac, hcAB, hd, he, hf, dDE, eDE, dDF, fDF, hde, hdf, hfDE, Rh, Rm,
    k₁, by linarith, by linarith, hah⟩
  -- `k` on the ray `al`
  obtain ⟨hka, hang⟩ := feet_on_ray a g h l k AG π ⟨ha, aAG, gAG, hAG, hha, hhb, Rg, Rh,
    hla⟩
  have hnd : n ≠ d := fun h' => hka (Space.dist_zero a k (by
    rw [hak, h']; exact Space.dist_self d)).symm
  have hhk : h ≠ k := fun h' => hhπ (h' ▸ Rh.1)
  have hmn : m ≠ n := fun h' => hmρ (h' ▸ Rm.1)
  -- the triangles `ahk`, `dmn` [Prop. 1.8]
  obtain ⟨HK, hHK, kHK⟩ := Space.line_from_points h k hhk
  obtain ⟨KA, kKA, aKA⟩ := Space.line_from_points k a hka
  obtain ⟨DM, dDM, mDM⟩ := Space.line_from_points d m hmd.symm
  obtain ⟨MN, mMN, nMN⟩ := Space.line_from_points m n hmn
  obtain ⟨ND, nND, dND⟩ := Space.line_from_points n d hnd
  have hkAG : ¬ k.onLine AG := fun h' => hgπ (by euclid_finish)
  have hhKA : ¬ h.onLine KA := fun h' => hhπ (by euclid_finish)
  have hnDM : ¬ n.onLine DM := fun h' => hmρ (by euclid_finish)
  have hmND : ¬ m.onLine ND := fun h' => hmρ (by euclid_finish)
  have := proposition_1_8 a h k d m n AG HK KA DM MN ND ⟨⟨aAG, hAG, hha.symm, hHK, kHK,
    kKA, aKA, fun h' => hkAG (h' ▸ kHK), fun h' => hhKA (h' ▸ hHK),
    fun h' => hkAG (h' ▸ kKA)⟩, ⟨dDM, mDM, hmd.symm, mMN, nMN, nND, dND,
    fun h' => hnDM (h' ▸ nMN), fun h' => hmND (h' ▸ mMN), fun h' => hnDM (h' ▸ nND)⟩,
    hah, hak, hk⟩
  rw [hang, this]

/-- Corollary of Prop. 11.35: if equal straight lines `ag`, `dm` are raised, the
perpendiculars `gl`, `mn` from their ends are equal. Euclid's argument is the one of
11.35 (Props. 1.26, 1.4, 1.47, 1.48); here it is `raised_height`, proved in another way.
-/
theorem proposition_35_corollary : ∀ (a b c g l d e f m n : Space.Point)
    (AB AC DE DF : Space.Line) (π ρ : Space.Plane),
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a.onLine AB ∧ b.onLine AB ∧ a.onLine AC ∧
    c.onLine AC ∧ a ≠ b ∧ a ≠ c ∧ ¬ c.onLine AB ∧ d.onPlane ρ ∧ e.onPlane
      ρ ∧ f.onPlane ρ ∧
    d.onLine DE ∧ e.onLine DE ∧ d.onLine DF ∧ f.onLine DF ∧ d ≠ e ∧ d ≠ f ∧
    ¬ f.onLine DE ∧ RightToPlane g l π ∧ RightToPlane m n ρ ∧
    Space.angle b a c = Space.angle e d f ∧ Space.angle g a b = Space.angle m d e ∧
    Space.angle g a c = Space.angle m d f ∧ Space.dist a g = Space.dist d m →
    Space.dist g l = Space.dist m n :=
  fun a b c g l d e f m n AB AC DE DF π ρ h =>
    (raised_height a b c g l d e f m n AB AC DE DF π ρ h).1

end Elements.Book11
