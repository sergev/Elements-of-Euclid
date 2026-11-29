import Elements.Book11.Prop32

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- Points `e`, `e'` on one side of a plane, at equal distances from three points `a`,
`b`, `d` of it not on a straight line, are the same: else the straight lines from the
midpoint `n` of `ee'` to `a`, `b`, `d` would be at right angles to `ee'` [Prop. 1.8], so
in one plane [Prop. 11.5], the plane `abd`, and `n` with them. -/
theorem same_point : ∀ (e e' a b d : Space.Point) (AB : Space.Line) (π : Space.Plane),
    a.onPlane π ∧ b.onPlane π ∧ d.onPlane π ∧ a.onLine AB ∧ b.onLine AB ∧ a ≠ b ∧
    ¬ d.onLine AB ∧ ¬ e.onPlane π ∧ e.sameSide e' π ∧ Space.dist e a = Space.dist e' a ∧
    Space.dist e b = Space.dist e' b ∧ Space.dist e d = Space.dist e' d → e = e' := by
  rintro e e' a b d AB π ⟨ha, hb, hd, haAB, hbAB, hab, hdAB, he, hs, h₁, h₂, h₃⟩
  by_contra hne
  have he' : ¬ e'.onPlane π := fun h => he (by
    have := Space.same_side_not_on e e' π hs
    exact absurd h this.2)
  -- the midpoint `n` of `ee'` [Prop. 1.10]
  obtain ⟨ρ, eρ, e'ρ, -⟩ := Space.plane_from_points e e' e
  obtain ⟨E, eE, e'E⟩ := Space.line_from_points e e' hne
  obtain ⟨e₀, oe⟩ := Space.pull_point e ρ eρ
  obtain ⟨e₁, oe'⟩ := Space.pull_point e' ρ e'ρ
  obtain ⟨E₀, oE⟩ := Space.pull_line E ρ (by euclid_finish)
  obtain ⟨n₀, hn₀, hn₀'⟩ := Elements.Book1.proposition_10 e₀ e₁ E₀ (by euclid_finish)
  obtain ⟨n, on⟩ := Space.push_point n₀ ρ
  have hbn : Space.between e n e' := Space.over_between ρ _ _ _ _ _ _ ⟨oe, on, oe', hn₀⟩
  have hdn : Space.dist e n = Space.dist n e' := by
    rw [Space.over_dist ρ e₀ n₀ e n ⟨oe, on⟩, Space.over_dist ρ n₀ e₁ n e' ⟨on, oe'⟩]
    exact hn₀'
  have hnE : n.onLine E := by euclid_finish
  -- `n` is off the plane: else `e`, `e'` on either side of it
  have hnπ : ¬ n.onPlane π := fun h => Space.between_opposite e n e' π ⟨hbn, h, he⟩ hs
  -- the straight lines from `n` to `a`, `b`, `d` are at right angles to `ee'`
  have right : ∀ y : Space.Point, y.onPlane π → Space.dist e y = Space.dist e' y →
      Space.angle e n y = ∟ := by
    intro y hy hey
    have hyn : y ≠ n := fun h => hnπ (h ▸ hy)
    have hyE : ¬ y.onLine E := by
      intro hyE
      obtain ⟨y₀, oy⟩ := Space.pull_point y ρ (by euclid_finish)
      have hy₀ : y₀.onLine E₀ := Space.over_on_line' ρ y₀ E₀ y E ⟨oy, oE, hyE⟩
      have : |(e₀─y₀)| = |(e₁─y₀)| := by
        rw [← Space.over_dist ρ e₀ y₀ e y ⟨oe, oy⟩, ← Space.over_dist ρ e₁ y₀
          e' y ⟨oe', oy⟩]
        exact hey
      have : y₀ = n₀ := by euclid_finish
      exact hyn (Space.over_unique ρ y₀ y n ⟨oy, this ▸ on⟩)
    obtain ⟨Y, yY, nY⟩ := Space.line_from_points y n hyn
    obtain ⟨EY, eEY, yEY⟩ := Space.line_from_points e y (fun h => hyE (h ▸ eE))
    obtain ⟨EY', eEY', yEY'⟩ := Space.line_from_points e' y (fun h => hyE (h ▸ e'E))
    have k₁ := proposition_1_8 n e y n e' y E EY Y E EY' Y ⟨by euclid_finish,
      by euclid_finish, by rw [Space.dist_symm n e]; exact hdn, rfl, hey⟩
    have k₂ := proposition_1_13 y e n e' E ⟨eE, e'E, hbn, hyE⟩
    have := Space.angle_symm y n e' ⟨hyn, (Space.between_symm _ _ _ hbn).2.2.2.1.symm⟩
    linarith
  -- so `na`, `nb`, `nd` are in one plane [Prop. 11.5], the plane `abd`, and `n` with them
  have hna : a ≠ n := fun h => hnπ (h ▸ ha)
  have hnb : b ≠ n := fun h => hnπ (h ▸ hb)
  have hnd : d ≠ n := fun h => hnπ (h ▸ hd)
  have hen : e ≠ n := (Space.between_symm _ _ _ hbn).2.1
  obtain ⟨NA, nNA, aNA⟩ := Space.line_from_points n a hna.symm
  obtain ⟨NB, nNB, bNB⟩ := Space.line_from_points n b hnb.symm
  have hNAB : NA ≠ NB := fun h => hnπ (by
    have : NA = AB := Space.line_unique a b NA AB ⟨hab, aNA, h ▸ bNB, haAB, hbAB⟩
    have : n.onLine AB := this ▸ nNA
    euclid_finish)
  obtain ⟨σ, nσ, aσ, bσ⟩ := Space.plane_from_points n a b
  have hdσ := proposition_5 e n d a b NA NB σ
    ⟨by euclid_finish, by euclid_finish, nNA, nNB,
    aNA, bNB, hna, hnb, hnd, hNAB, hen, right d hd h₃, right a ha h₁, right b hb h₂⟩
  have : σ = π := Space.plane_unique a b d AB σ π ⟨hab, haAB, hbAB, hdAB, aσ, bσ, hdσ, ha,
    hb, hd⟩
  exact hnπ (this ▸ nσ)

/-- On a straight line of space, beyond `y` from `x`, a point [Post. 2]. -/
theorem extend_space : ∀ (x y : Space.Point) (L : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y → ∃ z : Space.Point, z.onLine L ∧
      Space.between x y z := by
  rintro x y L ⟨hx, hy, hxy⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨y₀, oy⟩ := Space.pull_point y ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨z₀, hz₀, hb⟩ := extend_point L₀ x₀ y₀ (by euclid_finish)
  obtain ⟨z, oz⟩ := Space.push_point z₀ ψ
  exact ⟨z, by euclid_finish, Space.over_between ψ _ _ _ _ _ _ ⟨ox, oy, oz, hb⟩⟩

/-- On the ray from `x` through `l`, `xy` equal to `c₀c₁` [Prop. 1.3]. -/
theorem lay_space : ∀ (x l c₀ c₁ : Space.Point) (L : Space.Line),
    x.onLine L ∧ l.onLine L ∧ x ≠ l ∧ c₀ ≠ c₁ →
    ∃ y : Space.Point, y.onLine L ∧ y ≠ x ∧ ¬ Space.between y x l ∧
      Space.dist x y = Space.dist c₀ c₁ := by
  rintro x l c₀ c₁ L ⟨hx, hl, hxl, hc⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨χ, h₀, h₁, -⟩ := Space.plane_from_points c₀ c₁ c₀
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨l₀, ol⟩ := Space.pull_point l ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨d₀, od⟩ := Space.pull_point c₀ χ h₀
  obtain ⟨d₁, od'⟩ := Space.pull_point c₁ χ h₁
  obtain ⟨y₀, hy₀, hyx, hb, hd⟩ := Elements.Book6.lay_on_ray x₀ l₀ d₀ d₁ L₀
    ⟨by euclid_finish, by euclid_finish⟩
  obtain ⟨y, oy⟩ := Space.push_point y₀ ψ
  refine ⟨y, by euclid_finish, by euclid_finish, fun h => hb
    (Space.over_between' ψ _ _ _ _ _ _
    ⟨oy, ox, ol, h⟩), ?_⟩
  rw [Space.over_dist ψ x₀ y₀ x y ⟨ox, oy⟩, Space.over_dist χ d₀ d₁ c₀ c₁ ⟨od, od'⟩]
  exact hd

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- At a point `k` of a plane, a straight line at right angles to it on the side of `e`
[Prop. 11.12]. -/
theorem perp_on_side : ∀ (k e : Space.Point) (π : Space.Plane),
    k.onPlane π ∧ ¬ e.onPlane π → ∃ d : Space.Point, RightToPlane d k π ∧
      d.sameSide e π := by
  rintro k e π ⟨hk, he⟩
  obtain ⟨d₀, R⟩ := proposition_12 k π hk
  by_cases hs : d₀.sameSide e π
  · exact ⟨d₀, R, hs⟩
  have hdk : d₀ ≠ k := fun h => R.2.1 (h ▸ hk)
  obtain ⟨D, dD, kD⟩ := Space.line_from_points d₀ k hdk
  obtain ⟨d₁, hd₁, hb⟩ := extend_space d₀ k D ⟨dD, kD, hdk⟩
  have hd₁k : d₁ ≠ k := (Space.between_symm _ _ _ hb).2.2.2.1.symm
  have R₁ := RightToPlane.of_on_line d₀ k d₁ D π ⟨R, dD, kD, hd₁, hd₁k⟩
  have h₁ := Space.between_opposite d₀ k d₁ π ⟨hb, hk, R.2.1⟩
  exact ⟨d₁, R₁, Space.same_side_two d₁ d₀ e π ⟨R₁.2.1, R.2.1, he,
    fun h => h₁ (Space.same_side_symm _ _ _ h), hs⟩⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- The corollary of 11.35, proved here in another way: with equal plane angles `bac`,
`edf`, and equal straight lines `ag`, `dm` raised on them containing equal angles with
`ab`, `de` and `ac`, `df`, the perpendiculars `gl`, `dn` to the planes are equal, and so
are `al`, `dn`. On `ab`, `ac`, `ab'`, `ac'` equal to `de`, `df` [Prop. 1.3]: the triangles
at `a`, `d` have equal sides [Prop. 1.4]; the copy `k` of `n` [`copy_point`], and the
point at the height of `m` above it on the side of `g` [Prop. 11.12], at the distances of
`m` from `d`, `e`, `f` (`dist_from_foot`), is `g` (`same_point`), and `k` its foot. -/
theorem raised_height : ∀ (a b c g l d e f m n : Space.Point) (AB AC DE DF : Space.Line)
    (π ρ : Space.Plane),
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a.onLine AB ∧ b.onLine AB ∧ a.onLine AC ∧
    c.onLine AC ∧ a ≠ b ∧ a ≠ c ∧ ¬ c.onLine AB ∧ d.onPlane ρ ∧ e.onPlane
      ρ ∧ f.onPlane ρ ∧
    d.onLine DE ∧ e.onLine DE ∧ d.onLine DF ∧ f.onLine DF ∧ d ≠ e ∧ d ≠ f ∧
    ¬ f.onLine DE ∧ RightToPlane g l π ∧ RightToPlane m n ρ ∧
    Space.angle b a c = Space.angle e d f ∧ Space.angle g a b = Space.angle m d e ∧
    Space.angle g a c = Space.angle m d f ∧ Space.dist a g = Space.dist d m →
    Space.dist g l = Space.dist m n ∧ Space.dist a l = Space.dist d n := by
  rintro a b c g l d e f m n AB AC DE DF π ρ
    ⟨ha, hb, hc, aAB, bAB, aAC, cAC, hab, hac, hcAB,
    hd, he, hf, dDE, eDE, dDF, fDF, hde, hdf, hfDE, Rg, Rm, k₁, k₂, k₃, hag⟩
  have hgπ := Rg.2.1
  have hmρ := Rm.2.1
  have hga : g ≠ a := fun h => hgπ (h ▸ ha)
  have hmd : m ≠ d := fun h => hmρ (h ▸ hd)
  -- `ab'`, `ac'` on `ab`, `ac` equal to `de`, `df`
  obtain ⟨b', b'AB, hb'a, hbb, hab'⟩ := lay_space a b d e AB ⟨aAB, bAB, hab, hde⟩
  obtain ⟨c', c'AC, hc'a, hcc, hac'⟩ := lay_space a c d f AC ⟨aAC, cAC, hac, hdf⟩
  have hb'π : b'.onPlane π := by euclid_finish
  have hc'π : c'.onPlane π := by euclid_finish
  have hgAB : ¬ g.onLine AB := fun h => hgπ (by euclid_finish)
  have hgAC : ¬ g.onLine AC := fun h => hgπ (by euclid_finish)
  have hc'AB : ¬ c'.onLine AB := fun h => hcAB (by
    have : AC = AB := Space.line_unique a c' AC AB ⟨hc'a.symm, aAC, c'AC, aAB, h⟩
    exact this ▸ cAC)
  have hbAC : ¬ b.onLine AC := fun h => hcAB (by
    have : AB = AC := Space.line_unique a b AB AC ⟨hab, aAB, bAB, aAC, h⟩
    exact this ▸ cAC)
  have hb'AC : ¬ b'.onLine AC := fun h => hbAC (by
    have : AB = AC := Space.line_unique a b' AB AC ⟨hb'a.symm, aAB, b'AB, aAC, h⟩
    exact this ▸ bAB)
  -- the same angles at `a` [`angle_same_ray`]
  have a₁ := angle_same_ray g a b' b AB ⟨aAB, b'AB, bAB, hb'a, hab.symm, hbb, hgAB⟩
  have a₂ := angle_same_ray g a c' c AC ⟨aAC, c'AC, cAC, hc'a, hac.symm, hcc, hgAC⟩
  have a₃ := angle_same_ray c' a b' b AB ⟨aAB, b'AB, bAB, hb'a, hab.symm, hbb, hc'AB⟩
  have a₄ := angle_same_ray b a c' c AC ⟨aAC, c'AC, cAC, hc'a, hac.symm, hcc, hbAC⟩
  have := Space.angle_symm c' a b' ⟨hc'a, hb'a⟩
  have := Space.angle_symm c' a b ⟨hc'a, hab.symm⟩
  have hang : Space.angle b' a c' = Space.angle e d f := by linarith
  -- the triangles at `a`, `d` [Prop. 1.4]
  obtain ⟨AG, aAG, gAG⟩ := Space.line_from_points a g hga.symm
  obtain ⟨DM, dDM, mDM⟩ := Space.line_from_points d m hmd.symm
  have hmDE : ¬ m.onLine DE := fun h => hmρ (by euclid_finish)
  have hmDF : ¬ m.onLine DF := fun h => hmρ (by euclid_finish)
  have hb'c' := sas_dist a b' c' d e f AB DE ⟨aAB, b'AB, hb'a.symm, hc'AB, dDE, eDE, hde,
    hfDE, hab', hac', hang⟩
  have hgb' := sas_dist a b' g d e m AB DE
    ⟨aAB, b'AB, hb'a.symm, hgAB, dDE, eDE, hde, hmDE,
    hab', hag, by
      rw [Space.angle_symm b' a g ⟨hb'a, hga⟩, Space.angle_symm e d m ⟨hde.symm, hmd⟩]
      linarith⟩
  have hgc' := sas_dist a c' g d f m AC DF
    ⟨aAC, c'AC, hc'a.symm, hgAC, dDF, fDF, hdf, hmDF,
    hac', hag, by
      rw [Space.angle_symm c' a g ⟨hc'a, hga⟩, Space.angle_symm f d m ⟨hdf.symm, hmd⟩]
      linarith⟩
  -- `n`, copied at `k` [`copy_point`]
  obtain ⟨a₀, oa⟩ := Space.pull_point a π ha
  obtain ⟨b₀, ob⟩ := Space.pull_point b' π hb'π
  obtain ⟨c₀, oc⟩ := Space.pull_point c' π hc'π
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB π (by euclid_finish)
  obtain ⟨d₀, od⟩ := Space.pull_point d ρ hd
  obtain ⟨e₀, oe⟩ := Space.pull_point e ρ he
  obtain ⟨f₀, of⟩ := Space.pull_point f ρ hf
  obtain ⟨n₀, on⟩ := Space.pull_point n ρ Rm.1
  obtain ⟨DE₀, oDE⟩ := Space.pull_line DE ρ (by euclid_finish)
  have dπ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : π.over x₀ x)
    (hy : π.over y₀ y) => Space.over_dist π x₀ y₀ x y ⟨hx, hy⟩
  have dρ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : ρ.over x₀ x)
    (hy : ρ.over y₀ y) => Space.over_dist ρ x₀ y₀ x y ⟨hx, hy⟩
  obtain ⟨K₀, hK₁, hK₂, hK₃⟩ := copy_point a₀ b₀ c₀ d₀ e₀ f₀ n₀ AB₀ DE₀
    ⟨⟨by euclid_finish, by euclid_finish, by euclid_finish⟩,
      ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩,
      fun h => hc'AB (Space.over_on_line π c₀ AB₀ c' AB ⟨oc, oAB, h⟩),
      fun h => hfDE (Space.over_on_line ρ f₀ DE₀ f DE ⟨of, oDE, h⟩),
      by rw [← dπ _ _ _ _ oa ob, ← dρ _ _ _ _ od oe]; exact hab',
      by rw [← dπ _ _ _ _ oa oc, ← dρ _ _ _ _ od of]; exact hac',
      by rw [← dπ _ _ _ _ ob oc, ← dρ _ _ _ _ oe of]; exact hb'c'⟩
  obtain ⟨K, oK⟩ := Space.push_point K₀ π
  have hK : K.onPlane π := Space.over_on_plane π K₀ K oK
  -- at `k`, the perpendicular on the side of `g`, as long as `nm`
  obtain ⟨D, RD, hDg⟩ := perp_on_side K g π ⟨hK, hgπ⟩
  have hDK : D ≠ K := fun h => RD.2.1 (h ▸ hK)
  obtain ⟨KD, KKD, DKD⟩ := Space.line_from_points K D hDK.symm
  have hnm : n ≠ m := fun h => hmρ (h ▸ Rm.1)
  obtain ⟨G, hG, hGK, hGb, hGd⟩ := lay_space K D n m KD ⟨KKD, DKD, hDK.symm, hnm⟩
  have RG := RightToPlane.of_on_line D K G KD π ⟨RD, DKD, KKD, hG, hGK⟩
  have hGs : G.sameSide g π := Space.same_side_trans G D g π
    ⟨same_side_on_ray G K D KD π ⟨hK, RD.2.1, KKD, DKD, hG, hGK, hGb⟩, hDg⟩
  have fd : ∀ (y y' : Space.Point) (y₀ y₀' : Point), π.over y₀ y → ρ.over y₀' y' →
      |(y₀─K₀)| = |(y₀'─n₀)| → Space.dist G y = Space.dist m y' := by
    intro y y' y₀ y₀' hy hy' h
    have h' : Space.dist K y = Space.dist n y' := by
      rw [Space.dist_symm K y, Space.dist_symm n y', dπ _ _ _ _ hy oK, dρ _ _ _ _ hy' on]
      exact h
    exact dist_from_foot G K y m n y' π ρ ⟨RG, Rm, Space.over_on_plane π y₀ y hy,
      Space.over_on_plane ρ y₀' y' hy', hGd, h'⟩
  have hGa := fd a d a₀ d₀ oa od hK₁
  have hGb' := fd b' e b₀ e₀ ob oe hK₂
  have hGc' := fd c' f c₀ f₀ oc of hK₃
  -- so `G` is `g`, and `k` its foot
  have hgG : g = G := same_point g G a b' c' AB π
    ⟨ha, hb'π, hc'π, aAB, b'AB, hb'a.symm, hc'AB,
    hgπ, Space.same_side_symm G g π hGs, by
      rw [hGa, Space.dist_symm g a, Space.dist_symm m d]; exact hag, by
      rw [hGb', Space.dist_symm g b', Space.dist_symm m e]; exact hgb', by
      rw [hGc', Space.dist_symm g c', Space.dist_symm m f]; exact hgc'⟩
  subst hgG
  have hKl : K = l := by
    by_contra hne
    obtain ⟨X, gX, KX⟩ := Space.line_from_points g K (fun h => hgπ (h ▸ hK))
    obtain ⟨Y, gY, lY⟩ := Space.line_from_points g l (fun h => hgπ (h ▸ Rg.1))
    obtain ⟨_, _, _, h⟩ := proposition_6 g K g l X Y π ⟨RG, Rg, hne, gX, KX, gY, lY⟩
    exact h g gX gY
  subst hKl
  refine ⟨by rw [Space.dist_symm g K, Space.dist_symm m n]; exact hGd, ?_⟩
  rw [dπ _ _ _ _ oa oK, dρ _ _ _ _ od on]
  exact hK₁

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- Def. 11.10 for parallelepipeds: with the edges `ab`, `ad`, `ae` and the plane angles
at `a` equal to those at `p`, they are equal and similar. Their bases are equal [Prop.
1.4], and so are their heights (`raised_height`); so they are equal [Prop. 11.31]. -/
theorem solid_congr : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    Space.dist a b = Space.dist p q ∧ Space.dist a d = Space.dist p s ∧
    Space.dist a e = Space.dist p p' ∧ Space.angle d a b = Space.angle s p q ∧
    Space.angle e a b = Space.angle p' p q ∧ Space.angle e a d = Space.angle p' p s →
    size (solid a b c d e f g h) = size (solid p q r s p' q' r' s') := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, hab, had, hae, h₁, h₂, h₃⟩
  have hbase := base_congr a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁
    τ₂ ρ₁ ρ₂ μ₁ μ₂
    ν₁ ν₂ ⟨P, Q, hab, had, h₁⟩
  have P₀ := P
  have Q₀ := Q
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, -, -, -, aσ, bσ, -, eσ, dσ, -, -, -,
    aτ, dτ, -, eτ,
    -, -, -, -⟩ := P₀
  obtain ⟨hρ, hμ, hν, p₁, q₁, r₁, s₁, p₂, -, -, -, pμ, qμ, -, p'μ, sμ, -, -, -, pν, sν, -,
    p'ν, -, -, -, -⟩ := Q₀
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hμ p pμ
  have := hμ q qμ
  have := hν p pν
  have := hν s sν
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨PQ, pPQ, qPQ⟩ := Space.line_from_points p q (by euclid_finish)
  obtain ⟨PS, pPS, sPS⟩ := Space.line_from_points p s (by euclid_finish)
  -- the perpendiculars from `e`, `p'` are equal (`raised_height`)
  obtain ⟨l, Rl⟩ := proposition_11 e π₁ (hπ e · e₂)
  obtain ⟨n, Rn⟩ := proposition_11 p' ρ₁ (hρ p' · p₂)
  have hdAB : ¬ d.onLine AB := fun h => hσ d (by euclid_finish) dσ
  have hsPQ : ¬ s.onLine PQ := fun h => hμ s (by euclid_finish) sμ
  obtain ⟨hh, -⟩ := raised_height a b d e l p q s p' n AB AD PQ PS π₁ ρ₁ ⟨a₁, b₁, d₁, aAB,
    bAB, aAD, dAD, by euclid_finish, by euclid_finish, hdAB, p₁, q₁, s₁, pPQ,
      qPQ, pPS, sPS,
    by euclid_finish, by euclid_finish, hsPQ, Rl, Rn, by
      rw [Space.angle_symm b a d ⟨by euclid_finish, by euclid_finish⟩,
        Space.angle_symm q p s ⟨by euclid_finish, by euclid_finish⟩]
      exact h₁, h₂, h₃, hae⟩
  -- equal bases and equal heights [Prop. 11.31]
  exact proposition_31 a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂
    ρ₁ ρ₂ μ₁ μ₂ ν₁
    ν₂ (Space.dist p' n) ⟨P, Q, hbase, ⟨e, l, e₂, Rl, hh⟩, ⟨p', n, p₂, Rn, rfl⟩⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- Parallelepipeds `abcd`-`efgh`, `akc'd`-`ef'g'h'` at one corner `a`, with the edges
`ad`, `ae` common and `ab`, `ak` on one straight line on either side of `a`, are as `ab`
to `ak`: of the same height, they are as their bases [Prop. 11.32], which are as `ab` to
`ak` [Prop. 6.1]. -/
theorem corner_ratio : ∀ (a b c d e f g h k c' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁' τ₂' : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a k c' d e f' g' h' π₁' π₂' σ₁' σ₂' τ₁' τ₂' ∧ Space.between b a k →
    seg a b ∶ seg a k ∷ solid a b c d e f g h ∶ solid a k c' d e f' g' h' := by
  rintro a b c d e f g h k c' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ π₁' π₂' σ₁' σ₂' τ₁'
    τ₂' ⟨P, S, hb⟩
  have P₀ := P
  have S₀ := S
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, -, -, -, aσ, bσ, -, -, dσ, cσ, -,
    -, aτ, dτ, -, -,
    bτ, cτ, -, -⟩ := P₀
  obtain ⟨hπ', hσ', hτ', a₁', k₁', c₁', d₁', e₂', -, -, -, aσ', kσ', -, -, dσ', cσ', -, -,
    aτ', dτ', -, -, kτ', cτ', -, -⟩ := S₀
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hσ' a aσ'
  have := hτ' a aτ'
  have := hτ' d dτ'
  have hak : a ≠ k := (Space.between_symm _ _ _ hb).2.2.2.1
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  have kAB : k.onLine AB := by euclid_finish
  have hdAB : ¬ d.onLine AB := fun h => hσ d (by euclid_finish) dσ
  have hkAD : ¬ k.onLine AD := fun h => hdAB (by
    have : AD = AB := Space.line_unique a k AD AB ⟨hak, aAD, h, aAB, kAB⟩
    exact this ▸ dAD)
  -- the same base plane, and the same upper plane
  have h₁ : π₁' = π₁ := Space.plane_unique a d k AD π₁' π₁ ⟨by euclid_finish, aAD, dAD,
    hkAD, a₁', d₁', k₁', a₁, d₁, by euclid_finish⟩
  have h₂ : π₂' = π₂ := by
    by_contra hne
    have := parallel_planes_trans a b d AB AD π₁ π₂' π₂ ⟨aAB, bAB, aAD, dAD,
      by euclid_finish, by euclid_finish, fun h => hdAB (h ▸ dAD),
      by euclid_finish, by euclid_finish, fun x h₁' h₂' => hπ' x (h₁ ▸ h₂') h₁',
      fun x h₁' h₂' => hπ x h₂' h₁', hne⟩
    exact this e e₂' e₂
  have S' : Parallelepiped a k c' d e f' g' h' π₁ π₂ σ₁' σ₂' τ₁' τ₂' := h₁ ▸ h₂ ▸ S
  -- the same height [Prop. 11.11]: as the bases [Prop. 11.32]
  obtain ⟨x, R⟩ := proposition_11 e π₁ (hπ e · e₂)
  have h₃ := proposition_32 a b c d e f g h a k c' d e f' g' h' π₁ π₂ σ₁ σ₂
    τ₁ τ₂ π₁ π₂ σ₁'
    σ₂' τ₁' τ₂' (Space.dist e x) ⟨P, S', ⟨e, x, e₂, R, rfl⟩, ⟨e, x, e₂, R, rfl⟩⟩
  -- and the bases are as `ab` to `ak` [Prop. 6.1]
  have := hσ' k kσ'
  have c'π : c'.onPlane π₁ := h₁ ▸ c₁'
  have kπ : k.onPlane π₁ := h₁ ▸ k₁'
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨KC, kKC, cKC⟩ := Space.line_from_points k c' (by euclid_finish)
  obtain ⟨_, _, _, pAB⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, pAD⟩ := proposition_16 AD BC τ₁ τ₂ π₁ ⟨hτ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, pAD'⟩ := proposition_16 AD KC τ₁' τ₂' π₁ ⟨hτ', by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  -- `c'` is on `dc`: both `dc`, `dc'` are parallel to `ab` [Prop. 11.16]
  have hdc' : d ≠ c' := fun h => hτ' d dτ' (h ▸ cτ')
  obtain ⟨DC', dDC', cDC'⟩ := Space.line_from_points d c' hdc'
  obtain ⟨_, _, _, pAB'⟩ := proposition_16 AB DC' σ₁' σ₂' π₁ ⟨hσ', by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨a₀, oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨b₀, ob⟩ := Space.pull_point b π₁ b₁
  obtain ⟨c₀, oc⟩ := Space.pull_point c π₁ c₁
  obtain ⟨d₀, od⟩ := Space.pull_point d π₁ d₁
  obtain ⟨k₀, ok⟩ := Space.pull_point k π₁ kπ
  obtain ⟨e₀, oe⟩ := Space.pull_point c' π₁ c'π
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB π₁ (by euclid_finish)
  obtain ⟨DC₀, oDC⟩ := Space.pull_line DC π₁ (by euclid_finish)
  obtain ⟨DC₁, oDC'⟩ := Space.pull_line DC' π₁ (by euclid_finish)
  obtain ⟨AD₀, oAD⟩ := Space.pull_line AD π₁ (by euclid_finish)
  obtain ⟨BC₀, oBC⟩ := Space.pull_line BC π₁ (by euclid_finish)
  obtain ⟨KC₀, oKC⟩ := Space.pull_line KC π₁ (by euclid_finish)
  have := pull_parallel AB DC AB₀ DC₀ π₁ ⟨oAB, oDC, pAB⟩
  have := pull_parallel AB DC' AB₀ DC₁ π₁ ⟨oAB, oDC', pAB'⟩
  have := pull_parallel AD BC AD₀ BC₀ π₁ ⟨oAD, oBC, pAD⟩
  have := pull_parallel AD KC AD₀ KC₀ π₁ ⟨oAD, oKC, pAD'⟩
  have hDC : DC₁ = DC₀ := parallel_line_unique d₀ AB₀ DC₁ DC₀ (by euclid_finish)
  have he₀ : e₀.onLine DC₀ := hDC ▸ Space.over_on_line' π₁ e₀ DC₁ c' DC' ⟨oe, oDC', cDC'⟩
  have hb₀ := Space.over_between' π₁ b₀ a₀ k₀ b a k ⟨ob, oa, ok, hb⟩
  have h₄ := Elements.Book6.proposition_1' d₀ b₀ a₀ k₀ c₀ e₀ DC₀ AB₀ BC₀ AD₀ KC₀
    ⟨by euclid_finish, by euclid_finish, hb₀⟩
  have dπ := fun (x y : Space.Point) (x₀ y₀ : Point) (hx : π₁.over x₀ x)
    (hy : π₁.over y₀ y) => Space.over_dist π₁ x₀ y₀ x y ⟨hx, hy⟩
  have aπ := fun (x y z : Space.Point) (x₀ y₀ z₀ : Point) (hx : π₁.over x₀ x)
    (hy : π₁.over y₀ y) (hz : π₁.over z₀ z) =>
    Space.over_area π₁ x₀ y₀ z₀ x y z ⟨hx, hy, hz⟩
  have h₅ : seg a b ∶ seg a k ∷ pgram a b c d ∶ pgram a k c' d := by
    refine Proportional.of_size h₄ ?_ ?_ ?_ ?_
    · rw [size_seg, size_segment, ← dπ _ _ _ _ ob oa, Space.dist_symm]
    · rw [size_seg, size_segment, ← dπ _ _ _ _ oa ok]
    · rw [size_pgram, size_quadrilateral, aπ _ _ _ _ _ _ oa ob oc, aπ _ _ _
        _ _ _ oa oc od]
      euclid_finish
    · rw [size_pgram, size_quadrilateral, aπ _ _ _ _ _ _ oa ok oe, aπ _ _ _
        _ _ _ oa oe od]
      euclid_finish
  exact Proportional.trans h₅ h₃

/-- On a straight line of space, beyond `y` from `x`, `yz` equal to `c₀c₁` [Prop. 1.3]. -/
theorem beyond_space : ∀ (x y c₀ c₁ : Space.Point) (L : Space.Line),
    x.onLine L ∧ y.onLine L ∧ x ≠ y ∧ c₀ ≠ c₁ →
    ∃ z : Space.Point, z.onLine L ∧ Space.between x y z ∧
      Space.dist y z = Space.dist c₀ c₁ := by
  rintro x y c₀ c₁ L ⟨hx, hy, hxy, hc⟩
  obtain ⟨ψ, hL, -⟩ := Space.plane_from_line L x
  obtain ⟨χ, h₀, h₁, -⟩ := Space.plane_from_points c₀ c₁ c₀
  obtain ⟨x₀, ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨y₀, oy⟩ := Space.pull_point y ψ (by euclid_finish)
  obtain ⟨L₀, oL⟩ := Space.pull_line L ψ hL
  obtain ⟨d₀, od⟩ := Space.pull_point c₀ χ h₀
  obtain ⟨d₁, od'⟩ := Space.pull_point c₁ χ h₁
  obtain ⟨z₀, hz₀, hb, hd⟩ := Elements.Book6.lay_beyond x₀ y₀ d₀ d₁ L₀
    ⟨by euclid_finish, by euclid_finish⟩
  obtain ⟨z, oz⟩ := Space.push_point z₀ ψ
  refine ⟨z, by euclid_finish, Space.over_between ψ _ _ _ _ _ _ ⟨ox, oy, oz, hb⟩, ?_⟩
  rw [Space.over_dist ψ y₀ z₀ y z ⟨oy, oz⟩, Space.over_dist χ d₀ d₁ c₀ c₁ ⟨od, od'⟩]
  exact hd

/-- Vertical angles are equal [Prop. 1.15], in space. -/
theorem vertical_space : ∀ (a b k d l : Space.Point) (AB AD : Space.Line),
    a.onLine AB ∧ b.onLine AB ∧ k.onLine AB ∧ a.onLine AD ∧ d.onLine AD ∧ l.onLine AD ∧
    Space.between b a k ∧ Space.between d a l ∧ ¬ d.onLine AB →
    Space.angle l a k = Space.angle d a b := by
  rintro a b k d l AB AD ⟨ha, hb, hk, ha', hd, hl, hbk, hdl, hdAB⟩
  have hab := (Space.between_symm _ _ _ hbk).2.1
  have hak := (Space.between_symm _ _ _ hbk).2.2.2.1
  have had := (Space.between_symm _ _ _ hdl).2.1
  have hal := (Space.between_symm _ _ _ hdl).2.2.2.1
  have hbAD : ¬ b.onLine AD := fun h => hdAB (by
    have : AD = AB := Space.line_unique a b AD AB ⟨hab.symm, ha', h, ha, hb⟩
    exact this ▸ hd)
  have hlAB : ¬ l.onLine AB := fun h => hdAB (by
    have : AD = AB := Space.line_unique a l AD AB ⟨hal, ha', hl, ha, h⟩
    exact this ▸ hd)
  have h₁ := proposition_1_13 b d a l AD ⟨hd, hl, hdl, hbAD⟩
  have h₂ := proposition_1_13 l b a k AB ⟨hb, hk, hbk, hlAB⟩
  have := Space.angle_symm b a l ⟨hab, hal.symm⟩
  linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- 11.33 from the solid angles at `a`, `p` alone: the three plane angles at `a` equal to
those at `p`, and the straight lines about them proportional. Euclid: `ak`, `al`, `am` on
`ba`, `da`, `ea` produced equal to `pq`, `ps`, `pp'`, and the solids on `ak`, `ad`, `ae`;
on `ak`, `al`, `ae`; and on `ak`, `al`, `am`, the last equal and similar to
`pqrs`-`p'q'r's'` (Def. 11.10); the four solids are continuously proportional, each to
the next as `ab` to `pq` [Props. 11.32, 6.1] (Def. 5.10). -/
theorem proposition_33_corner : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    Space.angle d a b = Space.angle s p q ∧ Space.angle e a b = Space.angle p' p q ∧
    Space.angle e a d = Space.angle p' p s ∧ seg d a ∶ seg a b ∷ seg s p ∶ seg p q ∧
    seg e a ∶ seg a b ∷ seg p' p ∶ seg p q →
    CubedRatio' (solid a b c d e f g h) (solid p q r s p' q' r' s') (seg a b)
      (seg p q) := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, k₁, k₂, k₃, r₁, r₂⟩
  have P₀ := P
  have Q₀ := Q
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, -, -, -, aσ, bσ, -, eσ, dσ, -, -, -,
    aτ, dτ, -, eτ,
    -, -, -, -⟩ := P₀
  obtain ⟨hρ, hμ, hν, p₁, q₁, -, s₁, p₂, -, -, -, pμ, qμ, -, p'μ, sμ, -, -, -, pν, sν, -,
    p'ν, -, -, -, -⟩ := Q₀
  have := hσ a aσ
  have := hσ b bσ
  have := hτ a aτ
  have := hτ d dτ
  have := hμ p pμ
  have := hμ q qμ
  have := hν p pν
  have := hν s sν
  have he₁ : ¬ e.onPlane π₁ := fun h => hπ e h e₂
  have hp'₁ : ¬ p'.onPlane ρ₁ := fun h => hρ p' h p₂
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  have hdAB : ¬ d.onLine AB := fun h => hσ d (by euclid_finish) dσ
  have heAB : ¬ e.onLine AB := fun h => he₁ (by euclid_finish)
  have heAD : ¬ e.onLine AD := fun h => he₁ (by euclid_finish)
  -- `ak`, `al`, `am` on `ba`, `da`, `ea` produced, equal to `pq`, `ps`, `pp'`
  obtain ⟨k, kAB, hbk, hak⟩ := beyond_space b a p q AB ⟨bAB, aAB, by euclid_finish,
    by euclid_finish⟩
  obtain ⟨l, lAD, hdl, hal⟩ := beyond_space d a p s AD ⟨dAD, aAD, by euclid_finish,
    by euclid_finish⟩
  obtain ⟨m, mAE, hem, ham⟩ := beyond_space e a p p' AE ⟨eAE, aAE, by euclid_finish,
    by euclid_finish⟩
  have hka : k ≠ a := (Space.between_symm _ _ _ hbk).2.2.2.1.symm
  have hla : l ≠ a := (Space.between_symm _ _ _ hdl).2.2.2.1.symm
  have hma : m ≠ a := (Space.between_symm _ _ _ hem).2.2.2.1.symm
  have kπ : k.onPlane π₁ := by euclid_finish
  have lπ : l.onPlane π₁ := by euclid_finish
  have hmπ : ¬ m.onPlane π₁ := fun h => he₁ (by
    have : AE.inPlane π₁ := Space.line_in_plane a m AE π₁ ⟨hma.symm, aAE, mAE, a₁, h⟩
    euclid_finish)
  have hlAB : ¬ l.onLine AB := fun h => hdAB (by
    have : AB = AD := Space.line_unique a l AB AD ⟨hla.symm, aAB, h, aAD, lAD⟩
    exact this ▸ dAD)
  have hkAD : ¬ k.onLine AD := fun h => hdAB (by
    have : AD = AB := Space.line_unique a k AD AB ⟨hka.symm, aAD, h, aAB, kAB⟩
    exact this ▸ dAD)
  -- the solid angles at `a`, on the plane of `abcd` and a point off it
  have solid_angle : ∀ (x y z : Space.Point) (AX : Space.Line), x.onPlane π₁ →
      y.onPlane π₁ → a.onLine AX → x.onLine AX → a ≠ x → ¬ y.onLine AX →
      ¬ z.onPlane π₁ → SolidAngle a x y z := by
    intro x y z AX hx hy haX hxX hax hyX hz ψ haψ hxψ hyψ hzψ
    have : ψ = π₁ := Space.plane_unique a x y AX ψ π₁ ⟨hax, haX, hxX, hyX, haψ, hxψ, hyψ,
      a₁, hx, hy⟩
    exact hz (this ▸ hzψ)
  -- the solids on `ak`, `ad`, `ae`; on `ak`, `al`, `ae`; on `ak`, `al`, `am`
  obtain ⟨c₂, f₂, g₂, h₂, π₂', π₂'', σ₂', σ₂'', τ₂', τ₂'', S₁⟩ := complete_solid a k d e
    (solid_angle k d e AB kπ d₁ aAB kAB hka.symm hdAB he₁)
  obtain ⟨c₃, f₃, g₃, h₃, π₃', π₃'', σ₃', σ₃'', τ₃', τ₃'', S₂⟩ := complete_solid a k l e
    (solid_angle k l e AB kπ lπ aAB kAB hka.symm hlAB he₁)
  obtain ⟨c₄, f₄, g₄, h₄, π₄', π₄'', σ₄', σ₄'', τ₄', τ₄'', S₃⟩ := complete_solid a k l m
    (solid_angle k l m AB kπ lπ aAB kAB hka.symm hlAB hmπ)
  -- each solid to the next as `ab` to `ak`, `ad` to `al`, `ae` to `am` [Props. 11.32,
  -- 6.1]
  have R₁ := corner_ratio a b c d e f g h k c₂ f₂ g₂ h₂ π₁ π₂ σ₁ σ₂ τ₁ τ₂
    π₂' π₂'' σ₂' σ₂''
    τ₂' τ₂'' ⟨P, S₁, hbk⟩
  have R₂ := corner_ratio a d c₂ k e h₂ g₂ f₂ l c₃ h₃ g₃ f₃ π₂' π₂'' τ₂' τ₂'' σ₂' σ₂'' π₃'
    π₃'' τ₃' τ₃'' σ₃' σ₃'' ⟨S₁.turn₂, S₂.turn₂, hdl⟩
  have R₃ := corner_ratio a e f₃ k l h₃ g₃ c₃ m f₄ h₄ g₄ c₄ σ₃' σ₃'' τ₃' τ₃'' π₃' π₃'' σ₄'
    σ₄'' τ₄' τ₄'' π₄' π₄'' ⟨S₂.turn₁.turn₂, S₃.turn₁.turn₂, hem⟩
  -- and `ad` to `al`, `ae` to `am` are as `ab` to `ak`, the solids being similar
  -- (Defs. 6.1, 11.9) [Prop. 5.16]
  have ds := Space.dist_symm
  have L₁ : seg a d ∶ seg a l ∷ seg a b ∶ seg p q := Proportional.of_size r₁.alt
    (ds d a) (by rw [size_seg, size_seg, ds s p, hal]) rfl rfl
  have L₂ : seg a e ∶ seg a m ∷ seg a b ∶ seg p q := Proportional.of_size r₂.alt
    (ds e a) (by rw [size_seg, size_seg, ds p' p, ham]) rfl rfl
  have X₁ : solid a b c d e f g h ∶ solid a k c₂ d e f₂ g₂ h₂ ∷ seg a b ∶ seg p q :=
    (Proportional.of_size R₁ rfl hak rfl rfl).symm
  have X₂ : solid a k c₂ d e f₂ g₂ h₂ ∶ solid a k c₃ l e f₃ g₃ h₃ ∷ seg a b ∶ seg p q :=
    Proportional.of_size (Proportional.trans R₂.symm L₁)
      (size_solid_turn₂ _ _ _ _ _ _ _ _)
      (size_solid_turn₂ _ _ _ _ _ _ _ _) rfl rfl
  -- the last solid is equal and similar to `pqrs`-`p'q'r's'` (Def. 11.10), its plane
  -- angles at `a` the vertical angles of `abcd`-`efgh`'s [Prop. 1.15]
  have v₁ := vertical_space a b k d l AB AD ⟨aAB, bAB, kAB, aAD, dAD, lAD, hbk, hdl, hdAB⟩
  have v₂ := vertical_space a b k e m AB AE ⟨aAB, bAB, kAB, aAE, eAE, mAE, hbk, hem, heAB⟩
  have v₃ := vertical_space a d l e m AD AE ⟨aAD, dAD, lAD, aAE, eAE, mAE, hdl, hem, heAD⟩
  have hQ := solid_congr a k c₄ l m f₄ g₄ h₄ p q r s p' q' r' s' π₄' π₄''
    σ₄' σ₄'' τ₄' τ₄''
    ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ⟨S₃, Q, hak, hal, ham, v₁.trans k₁, v₂.trans k₂, v₃.trans k₃⟩
  have X₃ : solid a k c₃ l e f₃ g₃ h₃ ∶ solid p q r s p' q' r' s' ∷ seg a b ∶ seg p q :=
    Proportional.of_size (Proportional.trans R₃.symm L₂)
      ((size_solid_turn₂ _ _ _ _ _ _ _ _).trans (size_solid_turn₁ _ _ _ _ _ _ _ _))
      (((size_solid_turn₂ _ _ _ _ _ _ _ _).trans
        (size_solid_turn₁ _ _ _ _ _ _ _ _)).trans hQ)
      rfl rfl
  -- four solids continuously proportional (Def. 5.10)
  obtain ⟨zP, z₁, zab, zpq, w₁⟩ := X₁
  obtain ⟨y₁, z₂, y₂, y₃, w₂⟩ := X₂
  obtain ⟨y₄, zQ, y₅, y₆, w₃⟩ := X₃
  exact ⟨zP, zQ, zab, zpq, _, _, w₁, w₂, w₃⟩

/-- Similar parallelepipeds `abcd`-`efgh`, `pqrs`-`p'q'r's'` are to one another in the
cubed ratio of their corresponding sides `ab`, `pq`: the faces about `a`, `p` are similar
(`proposition_33_corner`). -/
theorem proposition_33 : ∀ (a b c d e f g h p q r s p' q' r' s' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    SimilarSolids a b c d e f g h p q r s p' q' r' s' →
    CubedRatio' (solid a b c d e f g h) (solid p q r s p' q' r' s') (seg a b)
      (seg p q) := by
  rintro a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, ⟨⟨k₁, -, -, -, r₁, -⟩, -, ⟨k₂, -, -, -, r₂, -⟩, -, ⟨k₃, -⟩, -⟩⟩
  exact proposition_33_corner a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂
    μ₁ μ₂ ν₁ ν₂ ⟨P, Q, k₁, k₂, k₃, r₁, r₂⟩

/-- Corollary: if four straight lines `ab`, `pq`, `uv`, `wz` are continuously
proportional, as the first is to the fourth, so the parallelepiped on the first is to the
similar, similarly described, parallelepiped on the second: the first has to the fourth
the cubed ratio of that to the second (Def. 5.10) [Props. 5.11, 5.22]. -/
theorem proposition_33_corollary :
    ∀ (a b c d e f g h p q r s p' q' r' s' u v w z : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped p q r s p' q' r' s' ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂ ∧
    SimilarSolids a b c d e f g h p q r s p' q' r' s' ∧
    seg a b ∶ seg p q ∷ seg p q ∶ seg u v ∧ seg p q ∶ seg u v ∷ seg u v ∶ seg w z →
    seg a b ∶ seg w z ∷ solid a b c d e f g h ∶ solid p q r s p' q' r' s' := by
  rintro a b c d e f g h p q r s p' q' r' s' u v w z π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
    ⟨P, Q, hs, ⟨h₁, h₂, h₃, h₄, k₁⟩, ⟨h₇, h₈, h₅, h₆, k₂⟩⟩
  obtain ⟨zP, zQ, zab, zpq, x, y, w₁, w₂, w₃⟩ :=
    proposition_33 a b c d e f g h p q r s p' q' r' s' π₁ π₂ σ₁ σ₂ τ₁ τ₂ ρ₁ ρ₂ μ₁ μ₂ ν₁ ν₂
      ⟨P, Q, hs⟩
  -- `x : y` and `y : Q` as `pq : uv` and `uv : wz`, and so `P : Q` as `ab : wz`
  have w₂' := Elements.Book5.proposition_11 w₂ k₁
  have w₃' := Elements.Book5.proposition_11 (Elements.Book5.proposition_11 w₃ k₁) k₂
  have := Elements.Book5.proposition_22' (Elements.Book5.proposition_22' w₁ w₂') w₃'
  exact ⟨zab, h₆, zP, zQ, this.symm⟩

end Elements.Book11
