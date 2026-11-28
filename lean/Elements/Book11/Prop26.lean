import Elements.Book11.Prop22

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- In System E's plane: angles `bal`, `bak` at `a` equal to `edc`, `edg` at `d`, the
points `k`, `l` on one side of `ab` exactly when `g`, `c` are on one side of `de`: the
angles `kal`, `gdc` are equal [Props. 1.13, 1.14]. -/
theorem angle_transfer : ∀ (a b l k d e c g : Point) (AB DE : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine d e DE ∧ ¬ l.onLine AB ∧
    ¬ k.onLine AB ∧ ¬ c.onLine DE ∧ ¬ g.onLine DE ∧ ∠ b:a:l = ∠ e:d:c ∧
    ∠ b:a:k = ∠ e:d:g ∧ (k.sameSide l AB ↔ g.sameSide c DE) → ∠ k:a:l = ∠ g:d:c := by
  euclid_intros
  euclid_apply line_from_points a l as AL
  euclid_apply line_from_points a k as AK
  euclid_apply line_from_points d c as DC
  euclid_apply line_from_points d g as DG
  by_cases hs : g.sameSide c DE
  · have hk : k.sameSide l AB := by tauto
    rcases lt_trichotomy (∠ e:d:g) (∠ e:d:c) with h | h | h
    · euclid_apply Elements.Book6.inside_of_lt e d c g DE DC DG
      euclid_apply Elements.Book6.inside_of_lt b a l k AB AL AK
      euclid_apply sum_angles_onlyif d e c g DE DC
      euclid_apply sum_angles_onlyif a b l k AB AL
      euclid_finish
    · euclid_apply on_line_of_eq_angle g DC d c e DE
      euclid_apply on_line_of_eq_angle k AL a l b AB
      euclid_finish
    · euclid_apply Elements.Book6.inside_of_lt e d g c DE DG DC
      euclid_apply Elements.Book6.inside_of_lt b a k l AB AK AL
      euclid_apply sum_angles_onlyif d e g c DE DG
      euclid_apply sum_angles_onlyif a b k l AB AK
      euclid_finish
  · have hk : ¬ k.sameSide l AB := by tauto
    rcases lt_trichotomy (∠ e:d:g + ∠ e:d:c) (∟ + ∟) with h | h | h
    · euclid_apply Elements.Book6.inside_of_sum c e d g DC DE DG
      euclid_apply Elements.Book6.inside_of_sum l b a k AL AB AK
      euclid_finish
    · euclid_apply Elements.Book1.proposition_14 e d c g DE DC DG
      euclid_apply Elements.Book1.proposition_14 b a l k AB AL AK
      euclid_finish
    · euclid_apply extend_point DE e d as e₁
      euclid_apply extend_point AB b a as b₁
      euclid_apply Elements.Book1.proposition_13 c d e₁ e DC DE
      euclid_apply Elements.Book1.proposition_13 g d e₁ e DG DE
      euclid_apply Elements.Book1.proposition_13 l a b₁ b AL AB
      euclid_apply Elements.Book1.proposition_13 k a b₁ b AK AB
      euclid_apply Elements.Book6.inside_of_sum c e₁ d g DC DE DG
      euclid_apply Elements.Book6.inside_of_sum l b₁ a k AL AB AK
      euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- In System E's plane: with the triangle `dec` equal to `abl`, a point `g` off `de` has
a copy `k` with `ak`, `bk`, `lk` equal to `dg`, `eg`, `cg` [Props. 1.4, 1.8, 1.23]. -/
theorem copy_point_off : ∀ (a b l d e c g : Point) (AB DE : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine d e DE ∧ ¬ l.onLine AB ∧
    ¬ c.onLine DE ∧ ¬ g.onLine DE ∧ |(a─b)| = |(d─e)| ∧ |(a─l)| = |(d─c)| ∧
    |(b─l)| = |(e─c)| →
    ∃ k : Point, |(a─k)| = |(d─g)| ∧ |(b─k)| = |(e─g)| ∧ |(l─k)| = |(c─g)| := by
  euclid_intros
  euclid_apply line_from_points a l as AL
  euclid_apply line_from_points d c as DC
  euclid_apply line_from_points b l as BL
  euclid_apply line_from_points e c as EC
  euclid_apply Elements.Book1.proposition_8 a b l d e c AB BL AL DE EC DC
  euclid_apply line_from_points d g as DG
  euclid_apply line_from_points e g as EG
  -- `k` on the side of `ab` corresponding to `g`'s side of `de`
  obtain ⟨x, hx, hx₁, hx₂⟩ : ∃ x : Point, ¬ x.onLine AB ∧
      (x.sameSide l AB → g.sameSide c DE) ∧ (g.sameSide c DE → x.sameSide l AB) := by
    by_cases hs : g.sameSide c DE
    · exact ⟨l, by euclid_finish, fun _ => hs, fun _ => by euclid_finish⟩
    euclid_apply exists_point_opposite AB l as x
    exact ⟨x, by euclid_finish, fun h => absurd h (by euclid_finish),
      fun h => absurd h hs⟩
  euclid_apply angle_between g d e DE
  obtain ⟨f, hfa, hf | hf, hfang⟩ :=
    Elements.Book1.proposition_23' a b d g e x AB DG DE (by euclid_finish)
  · exfalso
    euclid_apply line_from_points f a as FA
    exact Elements.Book1.not_on_line_of_angle f a b FA AB
      ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩ hf
  euclid_apply line_from_points a f as AF
  euclid_apply Elements.Book6.lay_on_ray a f d g AF as k
  refine ⟨k, by euclid_finish, ?_, ?_⟩
  · euclid_apply line_from_points b k as BK
    euclid_apply Elements.Book1.proposition_4 a b k d e g AB BK AF DE EG DG
    euclid_finish
  · have hkx : k.sameSide x AB := by euclid_finish
    have hside : k.sameSide l AB ↔ g.sameSide c DE :=
      ⟨fun h => ‹x.sameSide l AB → g.sameSide c DE› (by euclid_finish),
        fun h => by have := ‹g.sameSide c DE → x.sameSide l AB› h; euclid_finish⟩
    euclid_apply angle_transfer a b l k d e c g AB DE
    by_cases hgc : g.onLine DC
    · by_cases hb : between g d c
      · euclid_apply flat_angle_onlyif g d c
        euclid_apply flat_angle_if k a l
        euclid_finish
      · euclid_apply degenerated_angle_if d g c DC
        euclid_apply degenerated_angle_onlyif a l k AL
        by_cases hgc' : g = c
        · subst hgc'
          have : |(a─k)| = |(a─l)| := by euclid_finish
          euclid_assert k = l
          have e₁ : |(g─g)| = 0 := zero_segment_onlyif g g rfl
          have e₂ : |(l─k)| = 0 := zero_segment_onlyif l k ‹k = l›.symm
          linarith
        have hkl : k ≠ l := fun h => hgc' (by subst h; euclid_finish)
        rcases between_points d g c DC (by euclid_finish) with h | h | h
        · rcases between_points a k l AL (by euclid_finish) with h' | h' | h'
          · euclid_finish
          · euclid_finish
          · euclid_finish
        · exact absurd h hb
        · rcases between_points a k l AL (by euclid_finish) with h' | h' | h'
          · euclid_finish
          · euclid_finish
          · euclid_finish
    euclid_apply angle_between g d c DC
    euclid_apply Elements.Book1.not_on_line_of_angle l a k AL AF
    euclid_apply line_from_points k l as KL
    euclid_apply line_from_points g c as GC
    euclid_apply Elements.Book1.proposition_4 a k l d g c AF KL AL DG GC DC
    euclid_finish

/-- In System E's plane: with the triangle `dec` equal to `abl`, any point `g` has a copy
`k` with `ak`, `bk`, `lk` equal to `dg`, `eg`, `cg`. -/
theorem copy_point : ∀ (a b l d e c g : Point) (AB DE : Line),
    distinctPointsOnLine a b AB ∧ distinctPointsOnLine d e DE ∧ ¬ l.onLine AB ∧
    ¬ c.onLine DE ∧ |(a─b)| = |(d─e)| ∧ |(a─l)| = |(d─c)| ∧ |(b─l)| = |(e─c)| →
    ∃ k : Point, |(a─k)| = |(d─g)| ∧ |(b─k)| = |(e─g)| ∧ |(l─k)| = |(c─g)| := by
  euclid_intros
  by_cases hgd : g = d
  · subst hgd
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [zero_segment_onlyif a a rfl, zero_segment_onlyif g g rfl]
    · euclid_finish
    · euclid_finish
  by_cases hg : g.onLine DE
  · euclid_apply line_from_points a l as AL
    euclid_apply line_from_points d c as DC
    obtain ⟨k, h₁, h₂, h₃⟩ := copy_point_off a l b d c e g AL DC (by euclid_finish)
    exact ⟨k, h₁, h₃, h₂⟩
  exact copy_point_off a b l d e c g AB DE (by euclid_finish)

/-- With `hk` at right angles to the plane `σ` and `fg` to `π`, equal, points `x`, `y` of
the planes as far from the feet `k`, `g` are as far from `h`, `f` [Prop. 1.4]. -/
theorem dist_from_foot : ∀ (h k x f g y : Space.Point) (σ π : Space.Plane),
    RightToPlane h k σ ∧ RightToPlane f g π ∧ x.onPlane σ ∧ y.onPlane π ∧
    Space.dist k h = Space.dist g f ∧ Space.dist k x = Space.dist g y →
    Space.dist h x = Space.dist f y := by
  rintro h k x f g y σ π ⟨⟨hk, hh, hR⟩, ⟨hg, hf, hF⟩, hx, hy, e₁, e₂⟩
  by_cases hxk : x = k
  · subst hxk
    have : y = g := (Space.dist_zero g y (by have := Space.dist_self x; linarith)).symm
    subst this
    euclid_finish
  have hyg : y ≠ g := fun h' =>
    hxk (Space.dist_zero k x (by rw [e₂, h']; exact Space.dist_self g)).symm
  have r₁ := hR x hx hxk
  have r₂ := hF y hy hyg
  obtain ⟨KX, hkKX, hxKX⟩ := Space.line_from_points k x (Ne.symm hxk)
  obtain ⟨KH, hkKH, hhKH⟩ := Space.line_from_points k h (fun e => hh (e ▸ hk))
  obtain ⟨HX, hhHX, hxHX⟩ := Space.line_from_points h x (fun e => hh (e ▸ hx))
  obtain ⟨GY, hgGY, hyGY⟩ := Space.line_from_points g y (Ne.symm hyg)
  obtain ⟨GF, hgGF, hfGF⟩ := Space.line_from_points g f (fun e => hf (e ▸ hg))
  obtain ⟨FY, hfFY, hyFY⟩ := Space.line_from_points f y (fun e => hf (e ▸ hy))
  have := proposition_1_4 k h x g f y KH HX KX GF FY GY (by euclid_finish)
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- To construct on a given straight line `ab`, at its point `a`, a solid angle equal to a
given solid angle at `d`, contained by the angles `edc`, `edf`, `fdc`: the three plane
angles equal in order. -/
theorem proposition_26 : ∀ (a b d e c f : Space.Point), a ≠ b ∧ SolidAngle d e c f →
    ∃ l h : Space.Point, SolidAngle a b l h ∧ Space.angle b a l = Space.angle e d c ∧
      Space.angle b a h = Space.angle e d f ∧ Space.angle h a l = Space.angle f d c := by
  rintro a b d e c f ⟨hab, hS⟩
  have hde := hS.ne
  have hdc := hS.swap₁.ne
  have hdf := hS.swap₂.swap₁.ne
  obtain ⟨π, hdπ, heπ, hcπ⟩ := Space.plane_from_points d e c
  have hfπ := hS π hdπ heπ hcπ
  obtain ⟨σ, haσ, hbσ, -⟩ := Space.plane_from_points a b a
  -- `fg` perpendicular to the plane through `ed`, `dc` [Prop. 11.11]
  obtain ⟨g, hR⟩ := proposition_11 f π hfπ
  -- `de` cut off equal to `ab`; in the plane through `ab`, the angle `bal` equal to
  -- `edc`, and `bak` to `edg` [Prop. 1.23], `ak` equal to `dg`
  obtain ⟨DE, hdDE, heDE⟩ := Space.line_from_points d e hde
  obtain ⟨d', hd'⟩ := Space.pull_point d π hdπ
  obtain ⟨e', he'⟩ := Space.pull_point e π heπ
  obtain ⟨c', hc'⟩ := Space.pull_point c π hcπ
  obtain ⟨g', hg'⟩ := Space.pull_point g π hR.1
  obtain ⟨DE', hDE'⟩ := Space.pull_line DE π (by euclid_finish)
  obtain ⟨a', ha'⟩ := Space.pull_point a σ haσ
  obtain ⟨b', hb'⟩ := Space.pull_point b σ hbσ
  have hcDE := hS.off_line DE hdDE heDE
  obtain ⟨e₀', he₀DE, he₀d, he₀b, he₀len⟩ :=
    Elements.Book6.lay_on_ray d' e' a' b' DE' (by euclid_finish)
  obtain ⟨e₀, he₀⟩ := Space.push_point e₀' π
  obtain ⟨AB', haAB, hbAB⟩ := line_from_points a' b' (by euclid_finish)
  obtain ⟨x', -, -, hx'⟩ := Elements.Book1.proposition_1 a' b' AB' (by euclid_finish)
  obtain ⟨E₀C', he₀EC, hcEC⟩ := line_from_points e₀' c' (by euclid_finish)
  obtain ⟨DC', hdDC, hcDC⟩ := line_from_points d' c' (by euclid_finish)
  obtain ⟨b'', l', BL', AL', h₁, h₂, h₃, h₄, h₅, h₆, hb''AB, hb''r, hl'x, hBL, hAL⟩ :=
    superposition d' e₀' c' a' b' x' DE' E₀C' DC' AB' (by euclid_finish)
  have hb'' : b'' = b' := by euclid_finish
  subst hb''
  obtain ⟨k', hk₁, hk₂, hk₃⟩ := copy_point a' b'' l' d' e₀' c' g' AB' DE'
    (by euclid_finish)
  obtain ⟨l, hl⟩ := Space.push_point l' σ
  obtain ⟨k, hk⟩ := Space.push_point k' σ
  -- `kh` set up at right angles to the plane through `bal` [Prop. 11.12], equal to `gf`
  obtain ⟨x, hX⟩ := proposition_12 k σ (Space.over_on_plane σ k' k hk)
  obtain ⟨KX, hkKX, hxKX⟩ := Space.line_from_points k x (fun e => hX.2.1 (e ▸ hX.1))
  obtain ⟨τ, hKXτ, -⟩ := Space.plane_from_line KX k
  obtain ⟨ρ, hgρ, hfρ, -⟩ := Space.plane_from_points g f g
  obtain ⟨k₁, hk₁'⟩ := Space.pull_point k τ (by euclid_finish)
  obtain ⟨x₁, hx₁⟩ := Space.pull_point x τ (by euclid_finish)
  obtain ⟨KX₁, hKX₁⟩ := Space.pull_line KX τ hKXτ
  obtain ⟨g₁, hg₁⟩ := Space.pull_point g ρ hgρ
  obtain ⟨f₁, hf₁⟩ := Space.pull_point f ρ hfρ
  obtain ⟨h₁', hhKX, hhk, hhr, hhlen⟩ :=
    Elements.Book6.lay_on_ray k₁ x₁ g₁ f₁ KX₁ (by euclid_finish)
  obtain ⟨h, hh⟩ := Space.push_point h₁' τ
  have hRh := RightToPlane.of_on_line x k h KX σ
    ⟨hX, hxKX, hkKX, by euclid_finish, by euclid_finish⟩
  -- `ha` equal to `fd`, `hb` to `fe`, `hl` to `fc` [Prop. 1.4]
  have hkh : Space.dist k h = Space.dist g f := by euclid_finish
  have d₁ := dist_from_foot h k a f g d σ π
    ⟨hRh, hR, haσ, hdπ, hkh, by euclid_finish⟩
  have d₂ := dist_from_foot h k b f g e₀ σ π
    ⟨hRh, hR, hbσ, by euclid_finish, hkh, by euclid_finish⟩
  have d₃ := dist_from_foot h k l f g c σ π
    ⟨hRh, hR, by euclid_finish, hcπ, hkh, by euclid_finish⟩
  -- the angles `bah`, `hal` equal to `edf`, `fdc` [Prop. 1.8]
  have hhσ := hRh.2.1
  obtain ⟨AB, haAB, hbAB⟩ := Space.line_from_points a b hab
  obtain ⟨AL, haAL, hlAL⟩ := Space.line_from_points a l (by euclid_finish)
  obtain ⟨AH, haAH, hhAH⟩ := Space.line_from_points a h (fun e => hhσ (e ▸ haσ))
  obtain ⟨BH, hbBH, hhBH⟩ := Space.line_from_points b h (fun e => hhσ (e ▸ hbσ))
  obtain ⟨LH, hlLH, hhLH⟩ := Space.line_from_points l h (by euclid_finish)
  obtain ⟨DC, hdDC', hcDC'⟩ := Space.line_from_points d c hdc
  obtain ⟨DF, hdDF, hfDF⟩ := Space.line_from_points d f hdf
  obtain ⟨EF, heEF, hfEF⟩ := Space.line_from_points e₀ f
    (fun e => hfπ (e ▸ by euclid_finish))
  obtain ⟨CF, hcCF, hfCF⟩ := Space.line_from_points c f (fun e => hfπ (e ▸ hcπ))
  have a₁ := proposition_1_8 a b h d e₀ f AB BH AH DE EF DF (by euclid_finish)
  have a₂ := proposition_1_8 a l h d c f AL LH AH DC CF DF (by euclid_finish)
  have a₃ := angle_same_ray c d e₀ e DE (by euclid_finish)
  have a₄ := angle_same_ray f d e₀ e DE (by euclid_finish)
  have a₅ : Space.angle b a l = Space.angle e₀ d c := by euclid_finish
  refine ⟨l, h, fun τ' haτ hbτ hlτ hhτ => hhσ ?_, by euclid_finish, by euclid_finish,
    by euclid_finish⟩
  obtain ⟨AB₂, hAB₂⟩ := Space.push_line AB' σ
  have : ¬ l.onLine AB₂ := by euclid_finish
  have : τ' = σ := by euclid_finish
  exact this ▸ hhτ

end Elements.Book11
