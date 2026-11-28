import Elements.Book11.Prop22

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book6

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- In 11.23: of two isosceles triangles `bac`, `olm` on equal bases, the one with the
lesser sides `ba` has the greater angle: `op` equal to `ba` cut off, `pq` is parallel to
`lm` [Prop. 6.2], the triangles `olm`, `opq` equiangular [Prop. 1.29], so `lm ∶ lo ∷ pq ∶
po` [Prop. 6.4], `pq` less than `lm` [Props. 5.16, 5.14], and the angle `abc` greater than
`poq` [Prop. 1.25]. -/
theorem central_lt : ∀ (b a c o l m : Point) (BA BC OL OM : Line),
    distinctPointsOnLine b a BA ∧ distinctPointsOnLine b c BC ∧ ¬ c.onLine BA ∧
    distinctPointsOnLine o l OL ∧ distinctPointsOnLine o m OM ∧ ¬ m.onLine OL ∧
    |(b─a)| = |(b─c)| ∧ |(o─l)| = |(o─m)| ∧ |(a─c)| = |(l─m)| ∧ |(b─a)| < |(o─l)| →
    ∠ a:b:c > ∠ l:o:m := by
  euclid_intros
  euclid_apply Elements.Book1.proposition_3 o l b a OL BA as p
  euclid_apply Elements.Book1.proposition_3 o m b c OM BC as q
  euclid_apply line_from_points p q as PQ
  euclid_apply line_from_points l m as LM
  have hr : (l─p) ∶ (p─o) ∷ (m─q) ∶ (q─o) :=
    Proportional.of_size (Proportional.refl (p := (l─p)) (q := (p─o))
      (by show 0 < |(l─p)|; euclid_finish) (by show 0 < |(p─o)|; euclid_finish))
      rfl rfl (by show |(l─p)| = |(m─q)|; euclid_finish)
      (by show |(p─o)| = |(q─o)|; euclid_finish)
  euclid_apply Elements.Book6.proposition_2' o l m p q OL LM OM PQ
  -- the triangles `olm`, `opq` are equiangular [Prop. 1.29]
  euclid_apply extend_point PQ q p as x
  euclid_apply extend_point PQ p q as y
  euclid_apply extend_point LM m l as u
  euclid_apply extend_point LM l m as v
  euclid_apply extend_point OL p l as w
  euclid_apply extend_point OM q m as z
  euclid_apply Elements.Book1.proposition_29 x q u m o w p l PQ LM OL
  euclid_apply Elements.Book1.proposition_29 y p v l o z q m PQ LM OM
  have hsim := Elements.Book6.proposition_4 l m o p q o LM OM OL PQ OM OL
    (by euclid_finish)
  obtain ⟨-, -, -, h₃⟩ := hsim
  -- `lm ∶ lo ∷ pq ∶ po`: `pq` less than `lm`
  have h₄ := h₃.inv
  have h₅ : |(p─q)| < |(l─m)| :=
    Proportional.lt_first h₄ (by show |(o─p)| < |(o─l)|; euclid_finish)
  -- the angle `abc` greater than `poq` [Prop. 1.25]
  euclid_apply line_from_points a c as AC
  euclid_apply Elements.Book1.proposition_25 b a c o p q BA AC BC OL PQ OM
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- In 11.23, when the centre of the circle about `lmn` falls beyond `lm`: with `def`,
`ghk` together greater than `abc`, the angle `lnm` is less than two right angles less half
of `def`, `ghk`. At `h` the angle `khm` equal to `def`, on the other side of `hk` from
`g`, and `hm` equal to `hk`: `gm` is greater than `ac` [Props. 1.24, 1.13, 1.14], so the
angle `gkm`, the base angles of the triangles `hgk`, `hkm` [Props. 1.5, 1.32], is greater
than `lnm` [Prop. 1.25]. -- Missed by Euclid. -/
theorem fan_lt : ∀ (a b c d e f g h k l m n : Point) (AB BC DE EF GH HK LM MN NL : Line),
    formRectilinearAngle a b c AB BC ∧ formRectilinearAngle d e f DE EF ∧
    formRectilinearAngle g h k GH HK ∧ ¬ c.onLine AB ∧ ¬ f.onLine DE ∧ ¬ k.onLine GH ∧
    |(b─a)| = |(b─c)| ∧ |(e─d)| = |(b─a)| ∧ |(e─f)| = |(b─a)| ∧ |(h─g)| = |(b─a)| ∧
    |(h─k)| = |(b─a)| ∧ ∠ a:b:c < ∠ d:e:f + ∠ g:h:k ∧
    ∠ a:b:c + ∠ d:e:f + ∠ g:h:k < ∟ + ∟ + ∟ + ∟ ∧ formTriangle l m n LM MN NL ∧
    |(l─m)| = |(a─c)| ∧ |(m─n)| = |(d─f)| ∧ |(n─l)| = |(g─k)| →
    ∠ l:n:m + ∠ l:n:m + ∠ d:e:f + ∠ g:h:k < ∟ + ∟ + ∟ + ∟ := by
  euclid_intros
  euclid_apply angle_between f e d DE
  euclid_apply angle_between k h g GH
  euclid_apply angle_between c b a AB
  -- the angle `khm` equal to `def` on the other side of `hk` from `g` [Prop. 1.23]
  euclid_apply exists_point_opposite HK g as x
  obtain ⟨y, hy, hyx | hyx, hyang⟩ :=
    Elements.Book1.proposition_23' h k e d f x HK DE EF (by euclid_finish)
  · exfalso
    euclid_apply line_from_points y h as YH
    exact Elements.Book1.not_on_line_of_angle y h k YH HK
      ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩ hyx
  euclid_apply line_from_points h y as HY
  euclid_apply Elements.Book6.lay_on_ray h y b a HY as m₀
  euclid_apply line_from_points k m₀ as KM
  euclid_apply line_from_points g k as GK
  euclid_apply line_from_points g m₀ as GM
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points d f as DF
  -- `km` equal to `df` [Prop. 1.4]
  euclid_apply Elements.Book1.proposition_4 h k m₀ e d f HK KM HY DE DF EF
  -- `gm` greater than `ac`
  have hgm : |(g─m₀)| > |(a─c)| := by
    rcases lt_trichotomy (∠ g:h:k + ∠ k:h:m₀) (∟ + ∟) with hs | hs | hs
    · euclid_apply Elements.Book6.inside_of_sum g k h m₀ GH HK HY
      euclid_apply Elements.Book1.proposition_24 h g m₀ b a c GH GM HY AB AC BC
      euclid_finish
    · euclid_apply Elements.Book1.proposition_14 k h g m₀ HK GH HY
      euclid_apply Elements.Book6.between_of_opposite g h m₀ HK GH
      euclid_apply Elements.Book1.proposition_20 b a c AB AC BC
      euclid_finish
    · euclid_apply extend_point GH g h as g₁
      euclid_apply Elements.Book1.proposition_13 k h g₁ g HK GH
      euclid_apply Elements.Book6.inside_of_lt k h m₀ g₁ HK HY GH
      euclid_apply sum_angles_onlyif h k m₀ g₁ HK HY
      euclid_apply Elements.Book1.proposition_13 m₀ h g₁ g HY GH
      euclid_apply Elements.Book1.proposition_24 h g m₀ b a c GH GM HY AB AC BC
      euclid_finish
  -- the base angles of `hgk`, `hkm` [Props. 1.5, 1.32], together the angle `gkm`
  euclid_apply Elements.Book1.proposition_5' h g k GH GK HK
  euclid_apply Elements.Book1.proposition_5' h k m₀ HK KM HY
  euclid_apply extend_point GK g k as z
  euclid_apply Elements.Book1.proposition_32 h g k z GH GK HK
  euclid_apply extend_point KM k m₀ as z'
  euclid_apply Elements.Book1.proposition_32 h k m₀ z' HK KM HY
  euclid_apply Elements.Book6.inside_of_sum g h k m₀ GK HK KM
  -- greater than `lnm` [Prop. 1.25]
  euclid_apply Elements.Book1.proposition_25 k g m₀ n l m GK GM KM NL LM MN
  euclid_finish

/-- `central_lt`, with equal sides too [Prop. 1.8]. -/
theorem central_le : ∀ (b a c o l m : Point) (BA BC OL OM : Line),
    distinctPointsOnLine b a BA ∧ distinctPointsOnLine b c BC ∧ ¬ c.onLine BA ∧
    distinctPointsOnLine o l OL ∧ distinctPointsOnLine o m OM ∧ ¬ m.onLine OL ∧
    |(b─a)| = |(b─c)| ∧ |(o─l)| = |(o─m)| ∧ |(a─c)| = |(l─m)| ∧ |(b─a)| ≤ |(o─l)| →
    ∠ a:b:c ≥ ∠ l:o:m := by
  euclid_intros
  rcases lt_or_eq_of_le ‹|(b─a)| ≤ |(o─l)|› with h | h
  · exact le_of_lt (central_lt b a c o l m BA BC OL OM (by euclid_finish))
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points l m as LM
  euclid_apply Elements.Book1.proposition_8 b a c o l m BA AC BC OL LM OM
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- In 11.23: `ab` is greater than `lo`, the radius of the circle about the triangle `lmn`
made of `ac`, `df`, `gk`. Euclid's proof is for the centre `o` within the triangle: if
`ab` were `lo` or less, the angles `abc`, `def`, `ghk` would be the angles `lom`, `mon`,
`nol` or greater [Props. 1.8, 1.25], which make four right angles [Props. 3.20, 1.32]. On
a side, `lm` would be the diameter, not less than `ab`, `bc` together [Prop. 1.20]; beyond
a side, `lom` would exceed `def`, `ghk` together [Prop. 3.20, `fan_lt`]. -- Missed by
Euclid. -/
theorem radius_lt : ∀ (a b c d e f g h k l m n o : Point)
    (AB BC DE EF GH HK LM MN NL : Line) (α : Circle),
    formRectilinearAngle a b c AB BC ∧ formRectilinearAngle d e f DE EF ∧
    formRectilinearAngle g h k GH HK ∧ ¬ c.onLine AB ∧ ¬ f.onLine DE ∧ ¬ k.onLine GH ∧
    |(b─a)| = |(b─c)| ∧ |(e─d)| = |(b─a)| ∧ |(e─f)| = |(b─a)| ∧ |(h─g)| = |(b─a)| ∧
    |(h─k)| = |(b─a)| ∧
    ∠ a:b:c + ∠ d:e:f > ∠ g:h:k ∧ ∠ d:e:f + ∠ g:h:k > ∠ a:b:c ∧
    ∠ g:h:k + ∠ a:b:c > ∠ d:e:f ∧ ∠ a:b:c + ∠ d:e:f + ∠ g:h:k < ∟ + ∟ + ∟ + ∟ ∧
    formTriangle l m n LM MN NL ∧ |(l─m)| = |(a─c)| ∧ |(m─n)| = |(d─f)| ∧
    |(n─l)| = |(g─k)| ∧ o.isCentre α ∧ l.onCircle α ∧ m.onCircle α ∧ n.onCircle α →
    |(o─l)| < |(b─a)| := by
  euclid_intros
  by_contra hle
  rw [not_lt] at hle
  have r₁ : |(o─m)| = |(o─l)| := by euclid_finish
  have r₂ : |(o─n)| = |(o─l)| := by euclid_finish
  euclid_apply line_from_points a c as AC
  euclid_apply line_from_points d f as DF
  euclid_apply line_from_points g k as GK
  euclid_apply Elements.Book1.proposition_20 b a c AB AC BC
  euclid_apply Elements.Book1.proposition_20 e d f DE DF EF
  euclid_apply Elements.Book1.proposition_20 h g k GH GK HK
  -- not on a side: it would be the diameter
  by_cases h₁ : o.onLine LM
  · euclid_apply between_of_eq_dist l o m LM
    euclid_finish
  by_cases h₂ : o.onLine MN
  · euclid_apply between_of_eq_dist m o n MN
    euclid_finish
  by_cases h₃ : o.onLine NL
  · euclid_apply between_of_eq_dist n o l NL
    euclid_finish
  euclid_apply line_from_points o l as OL
  euclid_apply line_from_points o m as OM
  euclid_apply line_from_points o n as ON
  euclid_apply central_le b a c o l m AB BC OL OM
  euclid_apply central_le e d f o m n DE EF OM ON
  euclid_apply central_le h g k o n l GH HK ON OL
  -- beyond a side
  by_cases s₁ : o.sameSide n LM
  swap
  · euclid_apply Elements.Book3.proposition_20' n l m o LM α
    euclid_apply fan_lt a b c d e f g h k l m n AB BC DE EF GH HK LM MN NL
    euclid_finish
  by_cases s₂ : o.sameSide l MN
  swap
  · euclid_apply Elements.Book3.proposition_20' l m n o MN α
    euclid_apply fan_lt d e f g h k a b c m n l DE EF GH HK AB BC MN NL LM
    euclid_finish
  by_cases s₃ : o.sameSide m NL
  swap
  · euclid_apply Elements.Book3.proposition_20' m n l o NL α
    euclid_apply fan_lt g h k a b c d e f n l m GH HK AB BC DE EF NL LM MN
    euclid_finish
  -- within: the angles at `o` make four right angles
  euclid_apply Elements.Book3.proposition_20 n l m o LM α
  euclid_apply Elements.Book3.proposition_20 l m n o MN α
  euclid_apply Elements.Book3.proposition_20 m n l o NL α
  euclid_apply extend_point MN m n as z
  euclid_apply Elements.Book1.proposition_32 l m n z LM MN NL
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The lemma after 11.23: of two straight lines `ab` greater than `lo`, to find `xb`, the
square on which is that by which the square on `ab` exceeds the square on `lo`. On `ab` a
semicircle, `ax` equal to `lo` inserted into it [Prop. 4.1]; the angle `axb` is right
[Prop. 3.31], so the square on `ab` is those on `ax`, `xb` [Prop. 1.47]. -/
theorem proposition_23_lemma : ∀ (a b l o : Point), a ≠ b ∧ l ≠ o ∧ |(l─o)| < |(a─b)| →
    ∃ x : Point, x ≠ b ∧
      |(x─b)| * |(x─b)| + |(l─o)| * |(l─o)| = |(a─b)| * |(a─b)| := by
  euclid_intros
  euclid_apply line_from_points a b as AB
  euclid_apply Elements.Book1.proposition_10 a b AB as e
  euclid_apply circle_from_points e a as α
  obtain ⟨x, ⟨-, hx⟩, hax⟩ := Elements.Book4.proposition_1 e a l o α (by euclid_finish)
  have hxAB : ¬ x.onLine AB := by
    intro h
    have hxa : x ≠ a := by euclid_finish
    have hxb : x ≠ b := by euclid_finish
    euclid_finish
  euclid_apply Elements.Book3.proposition_31 x a b e AB α
  euclid_apply line_from_points x a as XA
  euclid_apply line_from_points x b as XB
  euclid_apply Elements.Book1.proposition_47 x a b XA AB XB
  refine ⟨x, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- In 11.23: `r` set up at `o` at right angles to the plane, `or` the line of the lemma,
is as far as `ab` from each point `p` on the circle [Prop. 1.47]. -/
theorem apex_dist : ∀ (r o' p' : Space.Point) (π : Space.Plane) (o p a b x : Point)
    (OY : Space.Line),
    RightToPlane r o' π ∧ π.over o o' ∧ π.over p p' ∧ |(o─p)| ≠ 0 ∧
    Space.dist o' r = |(x─b)| ∧ o'.onLine OY ∧ r.onLine OY ∧
    |(x─b)| * |(x─b)| + |(o─p)| * |(o─p)| = |(a─b)| * |(a─b)| →
    Space.dist r p' = |(a─b)| := by
  rintro r o' p' π o p a b x OY ⟨hR, ho', hp, hop, hro, hoOY, hrOY, hx⟩
  have hpπ := Space.over_on_plane π p p' hp
  have hpo : p' ≠ o' := fun e => hop (by
    subst e
    have := Space.over_inj π p o p' ⟨hp, ho'⟩
    subst this
    exact zero_segment_onlyif _ _ rfl)
  have hang := hR.2.2 p' hpπ hpo
  obtain ⟨RP, hrRP, hpRP⟩ := Space.line_from_points r p' (fun e => hR.2.1 (e ▸ hpπ))
  obtain ⟨PO, hpPO, hoPO⟩ := Space.line_from_points p' o' hpo
  have h47 := proposition_1_47 o' r p' OY RP PO (by euclid_finish)
  have e₁ : Space.dist o' p' = |(o─p)| := by euclid_finish
  have e₂ : Space.dist r o' = |(x─b)| := by euclid_finish
  have e₄ : 0 ≤ Space.dist r p' := Space.dist_nonneg r p'
  have e₅ : 0 ≤ |(a─b)| := segment_gte_zero _
  rw [e₁, e₂] at h47
  nlinarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- In 11.23: on the circle `lmn` of radius `lo` in a plane, `or` set up at right angles
to it [Prop. 11.12], its square the excess of that on `ab` over that on `lo` [lemma]:
`rl`, `rm`, `rn` equal to `ab` [Prop. 1.47], so the angles at `r` equal to those at `b`,
`e`, `h` [Prop. 1.8]. -/
theorem proposition_23_space : ∀ (a b c d e f g h k l m n o x : Point)
    (AB AC BC DE DF EF GH GK HK LM MN NL : Line),
    formTriangle b a c AB AC BC ∧ formTriangle e d f DE DF EF ∧ formTriangle h
      g k GH GK HK ∧
    formTriangle l m n LM MN NL ∧
    |(b─c)| = |(b─a)| ∧ |(e─d)| = |(b─a)| ∧ |(e─f)| = |(b─a)| ∧ |(h─g)| = |(b─a)| ∧
    |(h─k)| = |(b─a)| ∧ |(l─m)| = |(a─c)| ∧ |(m─n)| = |(d─f)| ∧ |(n─l)| = |(g─k)| ∧
    |(o─m)| = |(o─l)| ∧ |(o─n)| = |(o─l)| ∧ o ≠ l ∧ x ≠ b ∧
    |(x─b)| * |(x─b)| + |(o─l)| * |(o─l)| = |(a─b)| * |(a─b)| →
    ∃ r l' m' n' : Space.Point, SolidAngle r l' m' n' ∧ Space.angle l' r m' = ∠ a:b:c ∧
      Space.angle m' r n' = ∠ d:e:f ∧ Space.angle n' r l' = ∠ g:h:k := by
  rintro a b c d e f g h k l m n o x AB AC BC DE DF EF GH GK HK LM MN NL
    ⟨t₁, t₂, t₃, t₄, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, r₁, r₂, hol, hxb, hx'⟩
  -- `or` set up at right angles to the plane of the circle [Prop. 11.12]
  obtain ⟨π, -⟩ := Space.arbitrary_plane
  obtain ⟨l', hl'⟩ := Space.push_point l π
  obtain ⟨m', hm'⟩ := Space.push_point m π
  obtain ⟨n', hn''⟩ := Space.push_point n π
  obtain ⟨o', ho'⟩ := Space.push_point o π
  obtain ⟨y, hY⟩ := proposition_12 o' π (Space.over_on_plane π o o' ho')
  obtain ⟨OY, hoOY, hyOY⟩ := Space.line_from_points o' y (fun e => hY.2.1 (e ▸ hY.1))
  obtain ⟨τ, hOYτ, -⟩ := Space.plane_from_line OY o'
  obtain ⟨o₁, ho₁⟩ := Space.pull_point o' τ (by euclid_finish)
  obtain ⟨y₁, hy₁⟩ := Space.pull_point y τ (by euclid_finish)
  obtain ⟨OY₁, hOY₁⟩ := Space.pull_line OY τ hOYτ
  obtain ⟨r₀, hr₁OY, hr₁o, hr₁r, hr₁len⟩ :=
    Elements.Book6.lay_on_ray o₁ y₁ x b OY₁ (by euclid_finish)
  obtain ⟨r, hr⟩ := Space.push_point r₀ τ
  have hrOY : r.onLine OY := by euclid_finish
  have hR := RightToPlane.of_on_line y o' r OY π ⟨hY, hyOY, hoOY, hrOY, by euclid_finish⟩
  -- `rl`, `rm`, `rn` are each equal to `ab` [Prop. 1.47]
  have hro : Space.dist o' r = |(x─b)| := by euclid_finish
  have hol' : |(o─l)| ≠ 0 := fun h0 => hol (zero_segment_if o l h0)
  have hrad : ∀ (p' : Space.Point) (p : Point), π.over p p' → |(o─p)| = |(o─l)| →
      Space.dist r p' = |(a─b)| := fun p' p hp hop =>
    apex_dist r o' p' π o p a b x OY ⟨hR, ho', hp, by rw [hop]; exact hol', hro,
      hoOY, hrOY, by rw [hop]; exact hx'⟩
  have dl := hrad l' l hl' rfl
  have dm := hrad m' m hm' r₁
  have dn := hrad n' n hn'' r₂
  -- the angles `lrm`, `mrn`, `nrl` are equal to `abc`, `def`, `ghk` [Prop. 1.8]
  have hrπ := hR.2.1
  obtain ⟨LMs, hlLM, hmLM⟩ := Space.line_from_points l' m' (by euclid_finish)
  obtain ⟨LMp, hLMp⟩ := Space.push_line LM π
  have hnLM : ¬ n'.onLine LMs := by euclid_finish
  obtain ⟨MNs, hmMN, hnMN⟩ := Space.line_from_points m' n' (by euclid_finish)
  obtain ⟨NLs, hnNL, hlNL⟩ := Space.line_from_points n' l' (by euclid_finish)
  obtain ⟨RL, hrRL, hlRL⟩ := Space.line_from_points r l' (fun e => hrπ (by euclid_finish))
  obtain ⟨RM, hrRM, hmRM⟩ := Space.line_from_points r m' (fun e => hrπ (by euclid_finish))
  obtain ⟨RN, hrRN, hnRN⟩ := Space.line_from_points r n' (fun e => hrπ (by euclid_finish))
  have a₁ := angle_of_sides r l' m' RL LMs RM b a c AB AC BC (by euclid_finish)
  have a₂ := angle_of_sides r m' n' RM MNs RN e d f DE DF EF (by euclid_finish)
  have a₃ := angle_of_sides r n' l' RN NLs RL h g k GH GK HK (by euclid_finish)
  refine ⟨r, l', m', n', fun σ hrσ hlσ hmσ hnσ => hrπ ?_, by euclid_finish,
    by euclid_finish, by euclid_finish⟩
  have : σ = π := by euclid_finish
  exact this ▸ hrσ


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 32000000 in
/-- To construct a solid angle `r` from three plane angles `abc`, `def`, `ghk`, any two
greater than the third, the three less than four right angles [Prop. 11.21]: the plane
angles `lrm`, `mrn`, `nrl` of the solid angle are equal to them. -/
theorem proposition_23 : ∀ (a b c d e f g h k : Point) (AB BC DE EF GH HK : Line),
    formRectilinearAngle a b c AB BC ∧ formRectilinearAngle d e f DE EF ∧
    formRectilinearAngle g h k GH HK ∧ ¬ c.onLine AB ∧ ¬ f.onLine DE ∧ ¬ k.onLine GH ∧
    ∠ a:b:c + ∠ d:e:f > ∠ g:h:k ∧ ∠ d:e:f + ∠ g:h:k > ∠ a:b:c ∧
    ∠ g:h:k + ∠ a:b:c > ∠ d:e:f ∧ ∠ a:b:c + ∠ d:e:f + ∠ g:h:k < ∟ + ∟ + ∟ + ∟ →
    ∃ r l m n : Space.Point, SolidAngle r l m n ∧ Space.angle l r m = ∠ a:b:c ∧
      Space.angle m r n = ∠ d:e:f ∧ Space.angle n r l = ∠ g:h:k := by
  euclid_intros
  -- `ab`, `bc`, `de`, `ef`, `gh`, `hk` cut off equal
  euclid_apply Elements.Book6.lay_on_ray b c b a BC as c₁
  euclid_apply Elements.Book6.lay_on_ray e d b a DE as d₁
  euclid_apply Elements.Book6.lay_on_ray e f b a EF as f₁
  euclid_apply Elements.Book6.lay_on_ray h g b a GH as g₁
  euclid_apply Elements.Book6.lay_on_ray h k b a HK as k₁
  have hθ₁ : ∠ a:b:c₁ = ∠ a:b:c := by euclid_finish
  have hθ₂ : ∠ d₁:e:f₁ = ∠ d:e:f := by euclid_finish
  have hθ₃ : ∠ g₁:h:k₁ = ∠ g:h:k := by euclid_finish
  -- a triangle `lmn` of `ac`, `df`, `gk` [Props. 11.22, 1.22]
  euclid_apply proposition_22 a b c₁ d₁ e f₁ g₁ h k₁ AB BC DE EF GH HK
  euclid_apply line_from_points a c₁ as AC
  euclid_apply line_from_points d₁ f₁ as DF
  euclid_apply line_from_points g₁ k₁ as GK
  obtain ⟨l, m, n, h₁, h₂, h₃⟩ :=
    Elements.Book1.proposition_22 a c₁ d₁ f₁ g₁ k₁ AC DF GK (by euclid_finish)
  have hlm : l ≠ m := by euclid_finish
  euclid_apply line_from_points l m as LM
  have hn : ¬ n.onLine LM := by
    intro hn
    rcases between_points l m n LM (by euclid_finish) with h | h | h <;> euclid_finish
  euclid_apply line_from_points m n as MN
  euclid_apply line_from_points n l as NL
  -- the circle `lmn` about it, centre `o` [Prop. 4.5]; `ab` is greater than `lo`
  obtain ⟨o, α, ho, hl, hm, hn'⟩ := Elements.Book4.proposition_5 l m n LM MN NL
    (by euclid_finish)
  euclid_apply radius_lt a b c₁ d₁ e f₁ g₁ h k₁ l m n o AB BC DE EF GH HK LM MN NL α
  -- the square on `or` that by which the square on `ab` exceeds that on `lo` [lemma]
  obtain ⟨x, hxb, hx⟩ := proposition_23_lemma a b l o (by euclid_finish)
  -- the solid angle set up on the circle
  obtain ⟨r, l', m', n', hS, a₁, a₂, a₃⟩ := proposition_23_space a b c₁ d₁ e
    f₁ g₁ h k₁ l m n
    o x AB AC BC DE DF EF GH GK HK LM MN NL (by euclid_finish)
  exact ⟨r, l', m', n', hS, by rw [a₁, hθ₁], by rw [a₂, hθ₂], by rw [a₃, hθ₃]⟩

end Elements.Book11
