import Elements.Book13.Dodecahedron
import Elements.Book13.Prop06
import Elements.Book13.Prop07

set_option systemE.smt false

namespace Elements.Book13

open Elements.Book1 Elements.Book11 Elements.Book12

/-! The face in its plane: the pentagon about its axis -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Points of a straight line `M` not meeting `L` are on one side of `L`. -/
theorem same_side_of_parallel : ∀ (a b : Point) (L M : Line),
    a.onLine M ∧ b.onLine M ∧ ¬ L.intersectsLine M ∧ ¬ a.onLine L ∧ ¬ b.onLine L →
    a.sameSide b L := by
  euclid_intros
  by_contra hn
  have : a.opposingSides b L := by euclid_finish
  have := intersection_lines_opposing a b L M ⟨this, ‹_›, ‹_›⟩
  contradiction

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The side `UV`: `b`, `c` and `w` on one side. -/
theorem axis_side_uv : ∀ (u b w c v x h : Point) (UV BC XH : Line),
    u.onLine UV ∧ x.onLine UV ∧ v.onLine UV ∧ b.onLine BC ∧ h.onLine BC ∧ c.onLine BC ∧
    x.onLine XH ∧ h.onLine XH ∧ w.onLine XH ∧ between x h w ∧ between u x v ∧
    between b h c ∧ ¬ UV.intersectsLine BC ∧ ¬ h.onLine UV →
    b.sameSide w UV ∧ w.sameSide c UV := by
  euclid_intros
  have hb : ¬ b.onLine UV := fun hb => ‹¬ UV.intersectsLine BC›
    (intersection_lines_common_point b UV BC ⟨hb, ‹_›,
      fun e => by subst e; contradiction⟩)
  have hc : ¬ c.onLine UV := fun hc => ‹¬ UV.intersectsLine BC›
    (intersection_lines_common_point c UV BC ⟨hc, ‹_›,
      fun e => by subst e; contradiction⟩)
  have := same_side_of_parallel b h UV BC ⟨‹_›, ‹_›, ‹_›, hb, ‹_›⟩
  have := same_side_of_parallel h c UV BC ⟨‹_›, ‹_›, ‹_›, ‹_›, hc⟩
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The side `UB`: `w`, `c`, `v` on one side. The parallel `uk` to the axis, `k` on
`BC` [Prop. 1.31]: `hk` is `xu` [Prop. 1.34], less than `hb`, so `k` is between `h`, `b`.
-/
theorem axis_side_ub : ∀ (u b w c v x h : Point) (UV BC XH UB : Line),
    u.onLine UV ∧ x.onLine UV ∧ v.onLine UV ∧ b.onLine BC ∧ h.onLine BC ∧ c.onLine BC ∧
    x.onLine XH ∧ h.onLine XH ∧ w.onLine XH ∧ u.onLine UB ∧ b.onLine UB ∧
    between x h w ∧ between u x v ∧ between b h c ∧ ¬ UV.intersectsLine BC ∧
    u.sameSide b XH ∧ |(x─u)| < |(h─b)| →
    w.sameSide c UB ∧ c.sameSide v UB := by
  euclid_intros
  -- `uk` parallel to the axis meets `BC` at `k`
  euclid_apply Elements.Book1.proposition_31 u x h XH as K
  have hK : K.intersectsLine BC := by
    by_contra hn
    have := parallel_line_unique h K XH BC ⟨by euclid_finish, by euclid_finish,
      by euclid_finish, by euclid_finish, by euclid_finish⟩
    euclid_finish
  euclid_apply intersection_lines K BC hK as k
  -- `hk` is `xu`, so `k` is between `h`, `b`
  have e := (proposition_34' u x k h UV BC K XH (by euclid_finish)).1
  have hk : between h k b := by
    have : k.sameSide b XH := by euclid_finish
    have hkh : k ≠ h := by euclid_finish
    have hkb : k ≠ b := by
      intro e; subst e
      linarith [segment_symmetric x u, segment_symmetric h k, segment_symmetric k h]
    rcases between_points h k b BC ⟨hkh.symm, hkb, by euclid_finish, by euclid_finish,
      by euclid_finish, by euclid_finish⟩ with h' | h' | h'
    · exact h'
    · exfalso; euclid_finish
    · have := between_if h b k h'
      have := length_pos_of_ne b k (Ne.symm hkb)
      linarith [segment_symmetric x u, segment_symmetric h k, segment_symmetric k h]
  -- `x`, `h`, `w` on one side of `UB`
  have side : x.sameSide h UB ∧ h.sameSide w UB := by
    by_cases hq : UB.intersectsLine XH
    · euclid_apply intersection_lines UB XH hq as q
      by_cases hqh : q.sameSide h UV
      · -- `u` both between `q`, `b` and not
        have h₁ : ¬ between q u b := by euclid_finish
        have h₂ : q.opposingSides b K := by euclid_finish
        have : between q u b := by euclid_finish
        contradiction
      · euclid_finish
    · euclid_finish
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The side `BW`: `c`, `v`, `u` on one side. If `BW` met `UV` at `p`, `p` would be on
`b`'s side of the axis beyond `b`; the parallel `bk` to the axis,
  `k` on `UV`: `xk` is `hb`
[Props. 1.31, 1.34], and `k` between `x`, `p`, so `p` beyond `u`. -/
theorem axis_side_bw : ∀ (u b w c v x h : Point) (UV BC XH BW : Line),
    u.onLine UV ∧ x.onLine UV ∧ v.onLine UV ∧ b.onLine BC ∧ h.onLine BC ∧ c.onLine BC ∧
    x.onLine XH ∧ h.onLine XH ∧ w.onLine XH ∧ b.onLine BW ∧ w.onLine BW ∧
    between x h w ∧ between u x v ∧ between b h c ∧ ¬ UV.intersectsLine BC ∧
    u.sameSide b XH ∧ |(x─u)| < |(h─b)| ∧ ¬ h.onLine UV →
    c.sameSide v BW ∧ v.sameSide u BW := by
  euclid_intros
  have hb : ¬ b.onLine UV := fun hb => ‹¬ UV.intersectsLine BC›
    (intersection_lines_common_point b UV BC ⟨hb, ‹_›,
      fun e => by subst e; contradiction⟩)
  have hx : ¬ x.onLine BC := by euclid_finish
  have hw : ¬ w.onLine BC := by euclid_finish
  have hxh : x.sameSide h BW ∧ h.sameSide c BW := by euclid_finish
  -- `u`, `x`, `v` on one side of `BW`
  have side : u.sameSide x BW ∧ x.sameSide v BW := by
    by_cases hq : BW.intersectsLine UV
    · euclid_apply intersection_lines BW UV hq as p
      have hpx : p ≠ x := by euclid_finish
      have px : p.sameSide x BC := same_side_of_parallel p x BC UV
        ⟨‹_›, ‹_›, by euclid_finish, by euclid_finish, hx⟩
      have hpb : p.sameSide b XH := by
        by_contra hn
        have : between b w p := by euclid_finish
        euclid_finish
      have hbwp : between w b p := by euclid_finish
      -- `bk` parallel to the axis meets `UV` at `k`
      euclid_apply Elements.Book1.proposition_31 b x h XH as K
      have hK : K.intersectsLine UV := by
        by_contra hn
        have := parallel_line_unique x K XH UV ⟨by euclid_finish, by euclid_finish,
          by euclid_finish, by euclid_finish, by euclid_finish⟩
        euclid_finish
      euclid_apply intersection_lines K UV hK as k
      have e := (proposition_34' k x b h UV BC K XH (by euclid_finish)).1
      have wx : w.sameSide x K := same_side_of_parallel w x K XH
        ⟨‹_›, ‹_›, by euclid_finish, by euclid_finish, by euclid_finish⟩
      have hxkp : between x k p := by euclid_finish
      have l₁ := between_if x k p hxkp
      have l₂ := length_pos_of_ne k p (by euclid_finish)
      have hxup : between x u p := by
        have hup : u ≠ p := by
          intro e'; subst e'
          linarith [segment_symmetric x u, segment_symmetric h b, segment_symmetric x k]
        rcases between_points x u p UV ⟨by euclid_finish, hup, hpx, by euclid_finish,
          by euclid_finish, by euclid_finish⟩ with h' | h' | h'
        · exact h'
        · exfalso; euclid_finish
        · have := between_if x p u h'
          have := length_pos_of_ne p u (Ne.symm hup)
          linarith [segment_symmetric x u, segment_symmetric h b, segment_symmetric x k]
      euclid_finish
    · have := same_side_of_parallel u x BW UV ⟨‹_›, ‹_›, by euclid_finish,
        by euclid_finish, by euclid_finish⟩
      have := same_side_of_parallel x v BW UV ⟨‹_›, ‹_›, by euclid_finish,
        by euclid_finish, by euclid_finish⟩
      exact ⟨by assumption, by assumption⟩
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The face `wcvub` of 13.17 about its axis `xhw` is a pentagon: `uv` parallel to `bc`,
the axis through their middles `x`, `h`, `xu` less than `hb`, `xv` than `hc`. -/
theorem pentagon_of_axis : ∀ (u b w c v x h : Point) (WC CV VU UB BW BC XH : Line),
    u.onLine VU ∧ x.onLine VU ∧ v.onLine VU ∧ b.onLine BC ∧ h.onLine BC ∧ c.onLine BC ∧
    x.onLine XH ∧ h.onLine XH ∧ w.onLine XH ∧ u.onLine UB ∧ b.onLine UB ∧
    b.onLine BW ∧ w.onLine BW ∧ w.onLine WC ∧ c.onLine WC ∧ c.onLine CV ∧ v.onLine CV ∧
    between x h w ∧ between u x v ∧ between b h c ∧ ¬ VU.intersectsLine BC ∧
    u.sameSide b XH ∧ |(x─u)| < |(h─b)| ∧ |(x─v)| < |(h─c)| ∧ ¬ h.onLine VU →
    pentagon w c v u b WC CV VU UB BW := by
  euclid_intros
  have s₁ := axis_side_uv u b w c v x h VU BC XH (by euclid_finish)
  have s₂ := axis_side_ub u b w c v x h VU BC XH UB (by euclid_finish)
  have s₃ := axis_side_bw u b w c v x h VU BC XH BW (by euclid_finish)
  have s₄ := axis_side_ub v c w b u x h VU BC XH CV (by euclid_finish)
  have s₅ := axis_side_bw v c w b u x h VU BC XH WC (by euclid_finish)
  euclid_finish

/-! The ridge and the axis -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Perpendiculars `ru`, `px`, `sv` of equal length on one side of `rs`, `p` between `r`,
`s`: `x` is between `u`, `v`, `ux` is `rp` and `xv` is `ps` [Props. 1.33, 1.14]. -/
theorem rect_mid : ∀ (r p s u x v : Point) (L : Line),
    r.onLine L ∧ p.onLine L ∧ s.onLine L ∧ between r p s ∧ u.sameSide x L ∧
    x.sameSide v L ∧ ∠ u:r:p = ∟ ∧ ∠ x:p:r = ∟ ∧ ∠ v:s:p = ∟ ∧ |(r─u)| = |(p─x)| ∧
    |(p─x)| = |(s─v)| → between u x v ∧ |(u─x)| = |(r─p)| ∧ |(x─v)| = |(p─s)| := by
  euclid_intros
  obtain ⟨e₁, -, a₁⟩ := rect_side r p u x L ⟨by euclid_finish, ‹_›, ‹_›, ‹_›, ‹_›⟩
  euclid_apply line_from_points p x as PX
  have a₂ : ∠ x:p:s = ∟ := right_angle_on_lines x p r x s PX L ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
      by euclid_finish,
    by euclid_finish⟩
  obtain ⟨e₂, a₃, -⟩ := rect_side p s x v L ⟨by euclid_finish, ‹_›, a₂, ‹_›, ‹_›⟩
  euclid_apply line_from_points u r as UR
  euclid_apply line_from_points v s as VS
  obtain ⟨-, s₁⟩ := perp_parallel p r x u L PX UR (by euclid_finish)
  obtain ⟨-, s₂⟩ := perp_parallel p s x v L PX VS (by euclid_finish)
  have o : u.opposingSides v PX := by euclid_finish
  euclid_apply line_from_points x u as XU
  euclid_apply line_from_points x v as XV
  have := Elements.Book1.proposition_14 p x u v PX XU XV ⟨by euclid_finish,
      by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Euclid's 6.32 for the axis: `tw` at right angles to `hq` at `t`, `px` to `hp` at `p`,
the angle `qhp` right, `tw` to `th` as `hp` to `px` (`th` the lesser piece of `hp`, `tw`,
`px` the greater): `whx` is one straight line. -/
theorem ridge_straight : ∀ (h q t w p x : Point) (HQ HP : Line) (g k : ℝ),
    ∠ q:h:p = ∟ ∧ between h t q ∧ ∠ h:t:w = ∟ ∧ ∠ h:p:x = ∟ ∧ |(t─w)| = g ∧
    |(h─t)| = k - g ∧ |(h─p)| = k ∧ |(p─x)| = g ∧ g * g = k * (k - g) ∧ 0 < g ∧ g < k ∧
    h.onLine HQ ∧ q.onLine HQ ∧ h.onLine HP ∧ p.onLine HP ∧ w.opposingSides p HQ ∧
    t.opposingSides x HP → between w h x := by
  rintro h q t w p x HQ HP g k ⟨a₁, bt, a₂, a₃, e₁, e₂, e₃, e₄, hg, g0, gk, hH, qH, hP,
    pP,
    o₁, o₂⟩
  have nt : t ≠ h := fun e => by subst e; rw [zero_segment_onlyif t t rfl] at e₂; linarith
  have nw : w ≠ t := fun e => by subst e; rw [zero_segment_onlyif w w rfl] at e₁; linarith
  have np : p ≠ h := fun e => by subst e; rw [zero_segment_onlyif p p rfl] at e₃; linarith
  have nx : x ≠ p := fun e => by subst e; rw [zero_segment_onlyif x x rfl] at e₄; linarith
  euclid_apply line_from_points t w as TW
  euclid_apply line_from_points p x as PX
  have a₄ : ∠ t:h:p = ∟ := by euclid_finish
  euclid_apply line_from_points w h as WH
  euclid_apply line_from_points h x as HX
  -- `tw` parallel to `hp`, `th` to `px` [Prop. 1.28]
  obtain ⟨p₁, -⟩ := perp_parallel h t p w HQ HP TW (by euclid_finish)
  obtain ⟨p₂, -⟩ := perp_parallel h p t x HP HQ PX (by euclid_finish)
  have r : (t─w) ∶ (t─h) ∷ (p─h) ∶ (p─x) := Proportional.of_mul_eq
    (by show 0 < |(t─w)|; linarith)
    (by show 0 < |(t─h)|; rw [segment_symmetric]; linarith)
    (by show 0 < |(p─h)|; rw [segment_symmetric]; linarith)
    (by show 0 < |(p─x)|; linarith)
    (by
      show |(t─w)| * |(p─x)| = |(t─h)| * |(p─h)|
      rw [e₁, e₄, segment_symmetric t h, segment_symmetric p h, e₂, e₃, hg]; ring)
  exact Elements.Book6.proposition_32 t w h p x TW WH HQ HP HX PX ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, r⟩

set_option maxHeartbeats 4000000 in
/-- `rect_mid` in space: `u`, `x`, `v` raised to equal heights over `r`, `p`, `s` of `τ`,
on one side, `p` between `r`, `s` [Props. 11.6, 11.7]. -/
theorem above_mid {τ : Space.Plane} {r p s u x v : Space.Point} (Ru : RightToPlane u r τ)
    (Rx : RightToPlane x p τ) (Rv : RightToPlane v s τ) (hux : u.sameSide x τ)
    (hxv : x.sameSide v τ) (b : Space.between r p s) (e₁ : Space.dist r u = Space.dist p
      x)
    (e₂ : Space.dist p x = Space.dist s v) :
    Space.between u x v ∧ Space.dist u x = Space.dist r p ∧
      Space.dist x v = Space.dist p s := by
  have hrp : r ≠ p := (Space.between_symm _ _ _ b).2.1
  have hps : p ≠ s := (Space.between_symm _ _ _ b).2.2.2.1
  have hrs : r ≠ s := (Space.between_symm _ _ _ b).2.2.1
  have ne := fun {a c : Space.Point} (R : RightToPlane a c τ) =>
    (fun e => R.2.1 (e ▸ R.1) : a ≠ c)
  obtain ⟨U, uU, rU⟩ := Space.line_from_points u r (ne Ru)
  obtain ⟨X, xX, pX⟩ := Space.line_from_points x p (ne Rx)
  obtain ⟨V, vV, sV⟩ := Space.line_from_points v s (ne Rv)
  obtain ⟨ρ, hUρ, hXρ, -⟩ := Elements.Book11.proposition_6 u r x p U X τ ⟨Ru, Rx, hrp,
      uU, rU, xX, pX⟩
  obtain ⟨ρ', hUρ', hVρ', -⟩ := Elements.Book11.proposition_6 u r v s U V τ ⟨Ru, Rv,
      hrs, uU, rU, vV, sV⟩
  have on := fun (y : Space.Point) (M : Space.Line) (π : Space.Plane) (h : y.onLine M)
    (hM : M.inPlane π) => Space.on_plane_of_in_plane y M π ⟨h, hM⟩
  obtain ⟨L, rL, sL⟩ := Space.line_from_points r s hrs
  have pL : p.onLine L := (Space.between_on_line_1 r p s L ⟨b, rL, sL⟩)
  have hLρ' := Space.line_in_plane r s L ρ' ⟨hrs, rL, sL, on r U ρ' rU hUρ',
      on s V ρ' sV hVρ'⟩
  have hLτ := Space.line_in_plane r s L τ ⟨hrs, rL, sL, Ru.1, Rv.1⟩
  have uL : ¬ u.onLine L := fun h => Ru.2.1 (on u L τ h hLτ)
  have eρ : ρ = ρ' := Space.plane_unique r p u L ρ ρ' ⟨hrp, rL, pL, uL, on r U ρ rU hUρ,
    on p X ρ pX hXρ, on u U ρ uU hUρ, on r L ρ' rL hLρ', on p L ρ' pL hLρ',
    on u U ρ' uU hUρ'⟩
  subst eρ
  obtain ⟨r', or⟩ := Space.pull_point r ρ (on r U ρ rU hUρ)
  obtain ⟨p', op⟩ := Space.pull_point p ρ (on p X ρ pX hXρ)
  obtain ⟨s', os⟩ := Space.pull_point s ρ (on s V ρ sV hVρ')
  obtain ⟨u', ou⟩ := Space.pull_point u ρ (on u U ρ uU hUρ)
  obtain ⟨x', ox⟩ := Space.pull_point x ρ (on x X ρ xX hXρ)
  obtain ⟨v', ov⟩ := Space.pull_point v ρ (on v V ρ vV hVρ')
  obtain ⟨L', oL⟩ := Space.pull_line L ρ hLρ'
  have D' := fun {a c : Space.Point} {a' c' : Point} (ha : ρ.over a' a) (hc : ρ.over c'
      c) =>
    Space.over_dist ρ a' c' a c ⟨ha, hc⟩
  have A' := fun {a c d : Space.Point} {a' c' d' : Point} (ha : ρ.over a' a)
    (hc : ρ.over c' c) (hd : ρ.over d' d) => Space.over_angle ρ a' c' d' a c d ⟨ha, hc,
      hd⟩
  have R := rect_mid r' p' s' u' x' v' L' ⟨Space.over_on_line' ρ r' L' r L ⟨or, oL, rL⟩,
    Space.over_on_line' ρ p' L' p L ⟨op, oL, pL⟩, Space.over_on_line' ρ s' L' s L ⟨os,
      oL, sL⟩,
    Space.over_between' ρ r' p' s' r p s ⟨or, op, os, b⟩,
    pull_same_side u x L u' x' L' ρ τ ⟨ou, ox, oL, hLτ, hux⟩,
    pull_same_side x v L x' v' L' ρ τ ⟨ox, ov, oL, hLτ, hxv⟩,
    by rw [← A' ou or op]; exact Ru.2.2 p Rx.1 hrp.symm,
    by rw [← A' ox op or]; exact Rx.2.2 r Ru.1 hrp,
    by rw [← A' ov os op]; exact Rv.2.2 p Rx.1 hps,
    by rw [← D' or ou, ← D' op ox]; exact e₁, by rw [← D' op ox, ← D' os ov]; exact e₂⟩
  obtain ⟨b', f₁, f₂⟩ := R
  exact ⟨Space.over_between ρ u' x' v' u x v ⟨ou, ox, ov, b'⟩,
    by rw [D' ou ox, D' or op]; exact f₁, by rw [D' ox ov, D' op os]; exact f₂⟩

set_option maxHeartbeats 4000000 in
/-- `ridge_straight` in space, in the plane `σ` through `h`, `p`, `x`: `tw` at right
angles to the face `π` at `t` on `hq`, `px` to `τ` at `p`, `hq` to `τ` at `h`; `w`, `p` on
either side of `π`, `t`, `x` of `τ`. -/
theorem axis_space {π τ σ : Space.Plane} {h q t w p x : Space.Point} {g k : ℝ}
    (hσ : h.onPlane σ ∧ q.onPlane σ ∧ t.onPlane σ ∧ w.onPlane σ ∧ p.onPlane σ ∧
      x.onPlane σ)
    (Rq : RightToPlane q h τ) (bt : Space.between h t q) (Rw : RightToPlane w t π)
    (hπ : h.onPlane π) (qπ : q.onPlane π) (Rx : RightToPlane x p τ)
    (e₁ : Space.dist t w = g) (e₂ : Space.dist h t = k - g) (e₃ : Space.dist h p = k)
    (e₄ : Space.dist p x = g) (hg : g * g = k * (k - g)) (g0 : 0 < g) (gk : g < k)
    (s₁ : ¬ w.sameSide p π) (pπ : ¬ p.onPlane π) (s₂ : ¬ t.sameSide x τ)
    (tτ : ¬ t.onPlane τ) : Space.between w h x := by
  obtain ⟨hs, qs, ts, ws, ps, xs⟩ := hσ
  have hph : p ≠ h := fun e => by subst e; rw [Space.dist_self] at e₃; linarith
  have hqh : q ≠ h := fun e => Rq.2.1 (e ▸ Rq.1)
  obtain ⟨HQ, hHQ, qHQ⟩ := Space.line_from_points h q hqh.symm
  obtain ⟨HP, hHP, pHP⟩ := Space.line_from_points h p hph.symm
  have iσ := fun (a b : Space.Point) (L : Space.Line) (hab : a ≠ b) (ha : a.onLine L)
    (hb : b.onLine L) (ha' : a.onPlane σ) (hb' : b.onPlane σ) =>
    Space.line_in_plane a b L σ ⟨hab, ha, hb, ha', hb'⟩
  obtain ⟨h', oh⟩ := Space.pull_point h σ hs
  obtain ⟨q', oq⟩ := Space.pull_point q σ qs
  obtain ⟨t', ot⟩ := Space.pull_point t σ ts
  obtain ⟨w', ow⟩ := Space.pull_point w σ ws
  obtain ⟨p', op⟩ := Space.pull_point p σ ps
  obtain ⟨x', ox⟩ := Space.pull_point x σ xs
  obtain ⟨HQ', oHQ⟩ := Space.pull_line HQ σ (iσ h q HQ hqh.symm hHQ qHQ hs qs)
  obtain ⟨HP', oHP⟩ := Space.pull_line HP σ (iσ h p HP hph.symm hHP pHP hs ps)
  have D' := fun {a c : Space.Point} {a' c' : Point} (ha : σ.over a' a) (hc : σ.over c'
      c) =>
    Space.over_dist σ a' c' a c ⟨ha, hc⟩
  have A' := fun {a c d : Space.Point} {a' c' d' : Point} (ha : σ.over a' a)
    (hc : σ.over c' c) (hd : σ.over d' d) => Space.over_angle σ a' c' d' a c d ⟨ha, hc,
      hd⟩
  have hth : t ≠ h := (Space.between_symm _ _ _ bt).2.1.symm
  have pτ := Rx.1
  have hτ := Rq.1
  have hHQπ := Space.line_in_plane h q HQ π ⟨hqh.symm, hHQ, qHQ, hπ, qπ⟩
  have hHPτ := Space.line_in_plane h p HP τ ⟨hph.symm, hHP, pHP, hτ, pτ⟩
  have := ridge_straight h' q' t' w' p' x' HQ' HP' g k ⟨
    by rw [← A' oq oh op]; exact Rq.2.2 p pτ hph,
    Space.over_between' σ h' t' q' h t q ⟨oh, ot, oq, bt⟩,
    by rw [← A' oh ot ow, Space.angle_symm h t w ⟨hth.symm, fun e => Rw.2.1 (e ▸ Rw.1)⟩]
       exact Rw.2.2 h hπ hth.symm,
    by rw [← A' oh op ox, Space.angle_symm h p x ⟨hph.symm, fun e => Rx.2.1 (e ▸ pτ)⟩]
       exact Rx.2.2 h hτ hph.symm,
    by rw [← D' ot ow]; exact e₁, by rw [← D' oh ot]; exact e₂,
      by rw [← D' oh op]; exact e₃,
    by rw [← D' op ox]; exact e₄, hg, g0, gk,
    Space.over_on_line' σ h' HQ' h HQ ⟨oh, oHQ, hHQ⟩,
    Space.over_on_line' σ q' HQ' q HQ ⟨oq, oHQ, qHQ⟩,
    Space.over_on_line' σ h' HP' h HP ⟨oh, oHP, hHP⟩,
    Space.over_on_line' σ p' HP' p HP ⟨op, oHP, pHP⟩,
    pull_opposite w p h q HQ w' p' HQ' σ π ⟨ow, op, oHQ, hHQπ, hHQ, qHQ, hqh.symm, Rw.2.1,
      pπ, s₁⟩,
    pull_opposite t x h p HP t' x' HP' σ τ ⟨ot, ox, oHP, hHPτ, hHP, pHP, hph.symm, tτ,
      Rx.2.1, s₂⟩⟩
  exact Space.over_between σ w' h' x' w h x ⟨ow, oh, ox, this⟩

set_option maxHeartbeats 4000000 in
/-- The face `BWCVU` of 13.17 is plane and equiangular. `UV`, `BC` at right angles to the
plane `σ` of the axis `XHW` at `X`, `H` are parallel [Prop. 11.6], and their plane holds
the axis, and so `W` [Prop. 11.1]. Its angles at `W`, `V`, `U` are equal, the sides
about them `s` and the bases `c` [Prop. 1.8], and so all five [Prop. 13.7]. -/
theorem face_plane {σ : Space.Plane} {b c w u v x h : Space.Point} {g k s d : ℝ}
    (Rb : RightToPlane b h σ) (Ru : RightToPlane u x σ) (bhc : Space.between b h c)
    (uxv : Space.between u x v) (whx : Space.between w h x)
    (hub : u.sameSide b σ) (e₁ : Space.dist u x = g) (e₂ : Space.dist x v = g)
    (e₃ : Space.dist b h = k) (e₄ : Space.dist h c = k) (gk : g < k)
    (d₁ : Space.dist b w = s) (d₂ : Space.dist w c = s) (d₃ : Space.dist c v = s)
    (d₄ : Space.dist v u = s) (d₅ : Space.dist u b = s) (d₆ : Space.dist b c = d)
    (d₇ : Space.dist b v = d) (d₈ : Space.dist c u = d) (hd : 0 < d) (hds : d < s + s) :
    (∃ ρ : Space.Plane, b.onPlane ρ ∧ w.onPlane ρ ∧ c.onPlane ρ ∧ v.onPlane ρ ∧
      u.onPlane ρ) ∧
    Space.angle u b w = Space.angle b w c ∧ Space.angle w c v = Space.angle b w c ∧
    Space.angle c v u = Space.angle b w c ∧ Space.angle v u b = Space.angle b w c := by
  have hs : 0 < s := by linarith
  have ne := fun {a e : Space.Point} {t : ℝ} (h : Space.dist a e = t) (ht : 0 < t) =>
    ne_of_dist h ht
  have hxh : x ≠ h := (Space.between_symm _ _ _ whx).2.2.2.1.symm
  have hbh : b ≠ h := fun e => Rb.2.1 (e ▸ Rb.1)
  have hux : u ≠ x := fun e => Ru.2.1 (e ▸ Ru.1)
  obtain ⟨UV, uU, xU⟩ := Space.line_from_points u x hux
  obtain ⟨BC, bB, hB⟩ := Space.line_from_points b h hbh
  obtain ⟨XH, xX, hX⟩ := Space.line_from_points x h hxh
  have vU : v.onLine UV := (Space.between_on_line_2 u x v UV ⟨uxv, uU, xU⟩)
  have cB : c.onLine BC := (Space.between_on_line_2 b h c BC ⟨bhc, bB, hB⟩)
  have wX : w.onLine XH := by
    have := Space.between_symm _ _ _ whx
    exact Space.between_on_line_2 x h w XH ⟨this.1, xX, hX⟩
  obtain ⟨ρ, hUρ, hBρ, par⟩ := Elements.Book11.proposition_6 u x b h UV BC σ ⟨Ru, Rb,
      hxh, uU, xU, bB, hB⟩
  have on := fun (y : Space.Point) (M : Space.Line) (h : y.onLine M) (hM : M.inPlane ρ) =>
    Space.on_plane_of_in_plane y M ρ ⟨h, hM⟩
  have hXρ := Space.line_in_plane x h XH ρ ⟨hxh, xX, hX, on x UV xU hUρ, on h BC hB hBρ⟩
  have hXσ := Space.line_in_plane x h XH σ ⟨hxh, xX, hX, Ru.1, Rb.1⟩
  obtain ⟨b', ob⟩ := Space.pull_point b ρ (on b BC bB hBρ)
  obtain ⟨c', oc⟩ := Space.pull_point c ρ (on c BC cB hBρ)
  obtain ⟨h', oh⟩ := Space.pull_point h ρ (on h BC hB hBρ)
  obtain ⟨u', ou⟩ := Space.pull_point u ρ (on u UV uU hUρ)
  obtain ⟨v', ov⟩ := Space.pull_point v ρ (on v UV vU hUρ)
  obtain ⟨x', ox⟩ := Space.pull_point x ρ (on x UV xU hUρ)
  obtain ⟨w', ow⟩ := Space.pull_point w ρ (on w XH wX hXρ)
  obtain ⟨UV', oUV⟩ := Space.pull_line UV ρ hUρ
  obtain ⟨BC', oBC⟩ := Space.pull_line BC ρ hBρ
  obtain ⟨XH', oXH⟩ := Space.pull_line XH ρ hXρ
  have D' := fun {a e : Space.Point} {a' e' : Point} (ha : ρ.over a' a) (he : ρ.over e'
      e) =>
    Space.over_dist ρ a' e' a e ⟨ha, he⟩
  have A' := fun {a e f : Space.Point} {a' e' f' : Point} (ha : ρ.over a' a)
    (he : ρ.over e' e) (hf : ρ.over f' f) => Space.over_angle ρ a' e' f' a e f ⟨ha, he,
      hf⟩
  have L' := fun {a : Space.Point} {a' : Point} {M : Space.Line} {M' : Line}
    (ha : ρ.over a' a) (hM : ρ.overLine M' M) (h : a.onLine M) =>
    Space.over_on_line' ρ a' M' a M ⟨ha, hM, h⟩
  have pne := fun {a e : Space.Point} {a' e' : Point} (ha : ρ.over a' a) (he : ρ.over e'
      e)
    (hae : a ≠ e) => (fun h' => hae (Space.over_unique ρ a' a e ⟨ha, h' ▸ he⟩) : a' ≠ e')
  obtain ⟨UB, uUB, bUB⟩ := line_from_points u' b' (pne ou ob (ne d₅ hs))
  obtain ⟨BW, bBW, wBW⟩ := line_from_points b' w' (pne ob ow (ne d₁ hs))
  obtain ⟨WC, wWC, cWC⟩ := line_from_points w' c' (pne ow oc (ne d₂ hs))
  obtain ⟨CV, cCV, vCV⟩ := line_from_points c' v' (pne oc ov (ne d₃ hs))
  have nm : ¬ UV'.intersectsLine BC' := pull_parallel UV BC UV' BC' ρ ⟨oUV, oBC, par⟩
  have P := pentagon_of_axis u' b' w' c' v' x' h' WC CV UV' UB BW BC' XH' ⟨L' ou oUV uU,
    L' ox oUV xU, L' ov oUV vU, L' ob oBC bB, L' oh oBC hB, L' oc oBC cB, L' ox oXH xX,
    L' oh oXH hX, L' ow oXH wX, uUB, bUB, bBW, wBW, wWC, cWC, cCV, vCV,
    Space.over_between' ρ x' h' w' x h w ⟨ox, oh, ow, (Space.between_symm _ _ _ whx).1⟩,
    Space.over_between' ρ u' x' v' u x v ⟨ou, ox, ov, uxv⟩,
    Space.over_between' ρ b' h' c' b h c ⟨ob, oh, oc, bhc⟩, nm,
    pull_same_side u b XH u' b' XH' ρ σ ⟨ou, ob, oXH, hXσ, hub⟩,
    by rw [← D' ox ou, ← D' oh ob, Space.dist_symm x u, Space.dist_symm h b, e₁, e₃]
       exact gk,
    by rw [← D' ox ov, ← D' oh oc, e₂, e₄]; exact gk,
    fun hh => par h (Space.over_on_line ρ h' UV' h UV ⟨oh, oUV, hh⟩) hB⟩
  have E : equilateralPentagon w' c' v' u' b' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← D' ow oc, ← D' oc ov, d₂, d₃]
    · rw [← D' oc ov, ← D' ov ou, d₃, d₄]
    · rw [← D' ov ou, ← D' ou ob, d₄, d₅]
    · rw [← D' ou ob, ← D' ob ow, d₅, d₁]
  have t₁ := angle_eq_of_sides (x := b) (y := w) (z := c) (x₀ := c) (y₀ := v) (z₀ := u)
    hd hds (by rw [Space.dist_symm]; exact d₁) d₂ d₆ (by rw [Space.dist_symm]; exact d₃)
      d₄ d₈
  have t₂ := angle_eq_of_sides (x := b) (y := w) (z := c) (x₀ := v) (y₀ := u) (z₀ := b)
    hd hds (by rw [Space.dist_symm]; exact d₁) d₂ d₆ (by rw [Space.dist_symm]; exact d₄)
      d₅
    (by rw [Space.dist_symm]; exact d₇)
  rw [A' ob ow oc, A' oc ov ou] at t₁
  rw [A' ob ow oc, A' ov ou ob] at t₂
  obtain ⟨q₁, q₂, q₃, q₄⟩ := Elements.Book13.proposition_7 w' c' v' u' b' WC CV UV' UB BW
    ⟨P, E, Or.inr ⟨t₁, t₁.symm.trans t₂⟩⟩
  refine ⟨⟨ρ, on b BC bB hBρ, on w XH wX hXρ, on c BC cB hBρ, on v UV vU hUρ,
    on u UV uU hUρ⟩, ?_, ?_, ?_, ?_⟩ <;>
    rw [A' ob ow oc] <;> first
      | (rw [A' ou ob ow]; linarith)
      | (rw [A' ow oc ov]; linarith)
      | (rw [A' oc ov ou]; linarith)
      | (rw [A' ov ou ob]; linarith)

/-- Points at a distance whose square is positive are two. -/
theorem ne_of_sq {a b : Space.Point} {t : ℝ} (h : Space.dist a b * Space.dist a b = t)
    (ht : 0 < t) : a ≠ b := fun e => by
  subst e
  rw [Space.dist_self] at h
  linarith

/-- `h` squared and another square: positive. -/
theorem sq_add_pos {h : ℝ} (h0 : 0 < h) (x : ℝ) : 0 < h * h + x * x :=
  add_pos_of_pos_of_nonneg (mul_pos h0 h0) (mul_self_nonneg x)

/-- The greater piece `g` of `h`: twice it exceeds `h`. -/
theorem golden_gt {h g : ℝ} (hg : g * g = h * (h - g)) (g0 : 0 < g) (gh : g < h) :
    h + h < (g + g) + (g + g) := by
  nlinarith

/-- A length from its square. -/
theorem dist_of_sq {a b : Space.Point} {t : ℝ} (h : Space.dist a b * Space.dist a b = t
    * t)
    (ht : 0 ≤ t) : Space.dist a b = t := by
  have := Space.dist_nonneg a b
  rcases mul_self_eq_mul_self_iff.mp h with e | e
  · exact e
  · linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `r` between `n`, `p`, `s` between `p`, `m`, `p` between `n`, `m`: `p` is between `r`,
`s`. -/
theorem between_join : ∀ (n r p s m : Space.Point), Space.between n r p ∧
    Space.between p s m ∧ Space.between n p m → Space.between r p s := by
  rintro n r p s m ⟨h₁, h₂, h₃⟩
  obtain ⟨L, nL, mL⟩ := Space.line_from_points n m (Space.between_symm _ _ _ h₃).2.2.1
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L n
  euclid_apply Space.pull_point n π as n'
  euclid_apply Space.pull_point m π as m'
  euclid_apply Space.pull_point p π as p'
  euclid_apply Space.pull_point r π as r'
  euclid_apply Space.pull_point s π as s'
  have b₁ := Space.over_between' π n' r' p' n r p ⟨‹_›, ‹_›, ‹_›, h₁⟩
  have b₂ := Space.over_between' π p' s' m' p s m ⟨‹_›, ‹_›, ‹_›, h₂⟩
  have b₃ := Space.over_between' π n' p' m' n p m ⟨‹_›, ‹_›, ‹_›, h₃⟩
  have : between r' p' s' := by euclid_finish
  exact Space.over_between π r' p' s' r p s ⟨‹_›, ‹_›, ‹_›, this⟩

set_option maxHeartbeats 16000000 in
/-- One face of the dodecahedron, Euclid's `BWCVU`: `B`, `C` the corners `v 0`, `v 1`,
`W` (`v 8`) an end of the ridge over the base `0123`, `U`, `V` (`v 12`, `v 13`) the
ridge over the side `4510`. `H`, `Q`, `P` the middles of `BC` and the centres of the
two faces, `T`, `R`, `S` the feet of `W`, `U`, `V`, `X` raised over `P` like them. The
face is plane: `QH` is at right angles to the side face (parallel to the edge `CG`,
[Prop. 11.8]), `BH` to the plane `HPX` [Prop. 11.4], which holds `Q`, `T`, `W`
[Prop. 11.5]; `W`, `H`, `X` are on one straight line [Prop. 6.32], and `UV`, at right
angles to that plane too [Props. 11.6, 11.8], is parallel to `BC`. Equilateral, its
sides and the bases `BC`, `BV`, `CU` by the squares on them [Props. 1.47, 13.4, 13.5];
equiangular (`face_plane`), its angles those of any triangle with the sides `s`, `s` and
the base `2h`, the cube's side [Prop. 1.8]. -/
theorem face0 {w : ℕ → Space.Point} {h g : ℝ} (RG : Ridged w h g)
    (hg : g * g = h * (h - g)) (g0 : 0 < g) (gh : g < h) :
    Space.dist (w 8) (w 0) = g + g ∧ Space.dist (w 8) (w 1) = g + g ∧
    ∀ x₀ y₀ z₀ : Space.Point, Space.dist y₀ x₀ = g + g → Space.dist y₀ z₀ = g + g →
      Space.dist x₀ z₀ = h + h →
      PentaFace w (g + g) (Space.angle x₀ y₀ z₀) (0, 8, 1, 13, 12) := by
  obtain ⟨CU, hR⟩ := RG
  have h0 : 0 < h := by linarith
  have r0 : RidgeOver w h g (1, 2, 3, 0, 5, 6, 7, 4) (w 8) (w 9) :=
    hR ((1, 2, 3, 0, 5, 6, 7, 4), 8, 9) (by simp [ridges])
  have r2 : RidgeOver w h g (4, 5, 1, 0, 7, 6, 2, 3) (w 12) (w 13) :=
    hR ((4, 5, 1, 0, 7, 6, 2, 3), 12, 13) (by simp [ridges])
  obtain ⟨π₁, H, m₀, Q, T, s₀, F₀⟩ := r0
  obtain ⟨τ, n₂, m₂, P, R, S, F₂⟩ := r2
  have SQ₀ := (CU.2 (0, 1, 2, 3) (by simp [cubeFaces])).rot
  have SQ₂ := (CU.2 (0, 1, 5, 4) (by simp [cubeFaces])).rev CU.1
  obtain ⟨-, d₁₂, d₂₃, d₃₀, d₀₁, A₀, A₁, A₂, A₃⟩ := SQ₀
  obtain ⟨-, d₄₅, d₅₁, d₁₀, d₀₄, B₀, B₁, B₂, B₃⟩ := SQ₂
  obtain ⟨k₀, bk₀, ek₀⟩ := Elements.Book12.exists_mid (w 0) (w 3)
    (ne_of_dist d₃₀ (by linarith)).symm
  obtain ⟨G₁, G₂, G₃, G₄, G₅, ⟨NM, AB, HN, QN, aA, bA, par⟩, -⟩ := ridge_frame (w 1) (w 2)
    (w 3) (w 0) H m₀ Q k₀ T s₀ π₁ h g ⟨F₀.ha, F₀.hb, F₀.hc, F₀.hd, d₁₂, d₂₃, d₃₀, d₀₁, A₀,
      A₁, A₂, A₃, h0, g0, F₀.bn, F₀.en, F₀.bm, F₀.em, F₀.bp, F₀.ep, F₀.br, F₀.er, F₀.bs,
      F₀.es, bk₀, ek₀⟩
  obtain ⟨-, -, -, K₄, -, -, K₇, K₈, K₉, K₁₀, K₁₁, -, -, K₁₄, K₁₅, -, K₁₇, -, -⟩ :=
    ridge_frame (w 4) (w 5) (w 1) (w 0) n₂ m₂ P H R S τ h g ⟨F₂.ha, F₂.hb, F₂.hc, F₂.hd,
      d₄₅,
      d₅₁, d₁₀, d₀₄, B₀, B₁, B₂, B₃, h0, g0, F₂.bn, F₂.en, F₂.bm, F₂.em, F₂.bp, F₂.ep,
        F₂.br,
      F₂.er, F₂.bs, F₂.es, F₀.bn, F₀.en⟩
  -- points of the planes
  have onb := fun (a b c : Space.Point) (π : Space.Plane) (hb : Space.between a b c)
    (ha : a.onPlane π) (hc : c.onPlane π) => Space.between_on_plane a b c π ⟨hb, ha, hc⟩
  have Hτ := onb _ _ _ τ F₀.bn F₂.hd F₂.hc
  have Hπ := onb _ _ _ π₁ F₀.bn F₀.hd F₀.ha
  have m₀π := onb _ _ _ π₁ F₀.bm F₀.hb F₀.hc
  have Qπ := onb _ _ _ π₁ F₀.bp Hπ m₀π
  have n₂τ := onb _ _ _ τ F₂.bn F₂.hd F₂.ha
  have m₂τ := onb _ _ _ τ F₂.bm F₂.hb F₂.hc
  have Pτ := onb _ _ _ τ F₂.bp n₂τ m₂τ
  have Rτ := F₂.Ru.1
  have Tπ := F₀.Ru.1
  have sy := Space.dist_symm
  have ss := Space.same_side_symm
  have st := Space.same_side_trans
  have hQH : Q ≠ H := fun e => by rw [e, Space.dist_self] at G₂; linarith
  have hB : Space.dist (w 0) H = h := by
    have := Elements.Book12.dist_between _ _ _ F₀.bn
    have := F₀.en
    linarith
  have hC : Space.dist H (w 1) = h := by rw [← F₀.en]; exact hB
  -- `QH` at right angles to the side face, parallel to the edge `CG` [Prop. 11.8]
  have RQ : RightToPlane Q H τ := Elements.Book11.proposition_8 (w 2) (w 1) Q H AB NM τ
    ⟨par.symm, F₂.Rc, bA, aA, QN, HN, Hτ, hQH⟩
  -- `X` over `P` at the height `g`, on the side of `U` [Props. 11.12, 1.3]
  obtain ⟨X, RX, XU, PX⟩ := raise P R (w 12) (w 12) τ ⟨Pτ, F₂.Ru.2.1,
    fun e => F₂.Ru.2.1 (e ▸ Rτ)⟩
  rw [F₂.eu] at PX
  -- `U`, `V` on one side of the side face
  have UV : (w 12).sameSide (w 13) τ := Space.same_side_two _ (w 3) _ τ
    ⟨F₂.Ru.2.1, F₂.Rd.2.1, F₂.Rw.2.1, F₂.ud, fun h' => F₂.wd (ss _ _ τ h')⟩
  obtain ⟨uxv, ux, xv⟩ := above_mid F₂.Ru RX F₂.Rw (ss _ _ τ XU) (st _ _ _ τ ⟨XU, UV⟩)
    (between_join n₂ R P S m₂ ⟨F₂.br, F₂.bs, F₂.bp⟩) (by rw [F₂.eu, PX])
    (by rw [PX, F₂.ew])
  rw [F₂.er] at ux
  rw [F₂.es] at xv
  -- distances in the faces [Prop. 1.47]
  have q := fun (x : ℝ) => mul_self_nonneg x
  have nP : w 0 ≠ P := by
    refine ne_of_sq (t := h * h + h * h) ?_ (sq_add_pos h0 h)
    rw [sy]; exact K₁₇
  have nT₀ : w 0 ≠ T := ne_of_sq G₄ (sq_add_pos h0 _)
  have nT₁ : w 1 ≠ T := ne_of_sq G₅ (sq_add_pos h0 _)
  have nR₀ : w 0 ≠ R := ne_of_sq K₄ (sq_add_pos h0 _)
  have nR₁ : w 1 ≠ R := ne_of_sq K₁₁ (sq_add_pos h0 _)
  have nS₀ : w 0 ≠ S := ne_of_sq K₁₀ (sq_add_pos h0 _)
  have nS₁ : w 1 ≠ S := ne_of_sq K₉ (sq_add_pos h0 _)
  have nH₀ : w 0 ≠ H := ne_of_dist hB h0
  have nHP : H ≠ P := ne_of_dist K₈ h0
  have nXP : X ≠ P := fun e => RX.2.1 (e ▸ Pτ)
  have nXH : X ≠ H := fun e => RX.2.1 (e ▸ Hτ)
  have nRP : R ≠ P := ne_of_dist F₂.er g0
  have nRS : R ≠ S := ne_of_dist K₁₄ (by linarith)
  have hBX : Space.dist (w 0) X * Space.dist (w 0) X = h * h + h * h + g * g := by
    rw [above_dist RX F₂.hd nP, sy (w 0) P, K₁₇, PX]
  have hHX : Space.dist H X * Space.dist H X = h * h + g * g := by
    rw [above_dist RX Hτ nHP, K₈, PX]
  have hBW : Space.dist (w 0) (w 8) * Space.dist (w 0) (w 8) =
      h * h + (h - g) * (h - g) + g * g := by
    rw [above_dist F₀.Ru F₀.hd nT₀, G₄, F₀.eu]
  have hHW : Space.dist H (w 8) * Space.dist H (w 8) = (h - g) * (h - g) + g * g := by
    rw [above_dist F₀.Ru Hπ (ne_of_dist G₃ (by linarith)), G₃, F₀.eu]
  -- `BH` at right angles to `HP`, `HX` [Prop. 1.48], so to their plane [Prop. 11.4]
  obtain ⟨L, HL, BL⟩ := Space.line_from_points H (w 0) nH₀.symm
  have Lτ := Space.line_in_plane H (w 0) L τ ⟨nH₀.symm, HL, BL, Hτ, F₂.hd⟩
  have Lπ := Space.line_in_plane H (w 0) L π₁ ⟨nH₀.symm, HL, BL, Hπ, F₀.hd⟩
  have onp := fun (y : Space.Point) (M : Space.Line) (π : Space.Plane) (h : y.onLine M)
    (hM : M.inPlane π) => Space.on_plane_of_in_plane y M π ⟨h, hM⟩
  have aX : Space.angle (w 0) H X = ∟ := right_of_sq H (w 0) X L ⟨HL, BL, nH₀.symm,
    fun h' => RX.2.1 (onp X L τ h' Lτ), by rw [hBX, hB, hHX]; ring⟩
  have aW : Space.angle (w 0) H (w 8) = ∟ := right_of_sq H (w 0) (w 8) L ⟨HL, BL,
    nH₀.symm, fun h' => F₀.Ru.2.1 (onp (w 8) L π₁ h' Lπ), by
      rw [hBW, hB, hHW]; ring⟩
  obtain ⟨σ, Hσ, Pσ, Xσ⟩ := Space.plane_from_points H P X
  obtain ⟨HP, HHP, PHP⟩ := Space.line_from_points H P nHP
  obtain ⟨HX, HHX, XHX⟩ := Space.line_from_points H X nXH.symm
  have HPσ := Space.line_in_plane H P HP σ ⟨nHP, HHP, PHP, Hσ, Pσ⟩
  have HXσ := Space.line_in_plane H X HX σ ⟨nXH.symm, HHX, XHX, Hσ, Xσ⟩
  have HPτ := Space.line_in_plane H P HP τ ⟨nHP, HHP, PHP, Hτ, Pτ⟩
  have XHP : ¬ X.onLine HP := fun h' => RX.2.1 (onp X HP τ h' HPτ)
  have nPX : HP ≠ HX := fun e => XHP (e ▸ XHX)
  have RB : RightToPlane (w 0) H σ := Elements.Book11.proposition_4 P X H (w 0) HP HX σ
      ⟨HPσ, HXσ, HHP, HHX,
    PHP, XHX, nHP.symm, nXH, nPX, nH₀, K₇, aX⟩
  -- `Q` and `W` in that plane [Prop. 11.5], and `T` on `HQ`
  have Qσ := Elements.Book11.proposition_5 (w 0) H Q P X HP HX σ ⟨HPσ, HXσ, HHP, HHX,
      PHP, XHX, nHP.symm,
    nXH, hQH, nPX, nH₀, G₁, K₇, aX⟩
  have Wσ := Elements.Book11.proposition_5 (w 0) H (w 8) P X HP HX σ ⟨HPσ, HXσ, HHP,
      HHX, PHP, XHX,
    nHP.symm, nXH, ne_of_sq hHW (add_pos_of_nonneg_of_pos
      (mul_self_nonneg _) (mul_pos g0 g0)) |>.symm, nPX, nH₀, aW, K₇, aX⟩
  obtain ⟨HQ, HHQ, QHQ⟩ := Space.line_from_points H Q hQH.symm
  have Tσ := onp T HQ σ (Space.between_on_line_1 H T Q HQ ⟨F₀.br, HHQ, QHQ⟩)
    (Space.line_in_plane H Q HQ σ ⟨hQH.symm, HHQ, QHQ, Hσ, Qσ⟩)
  -- the sides of the faces
  have rs := Space.ray_same_side
  have bss := Space.between_same_side
  have w45 : (w 4).sameSide (w 5) π₁ := Space.same_side_two _ (w 8) _ π₁
    ⟨F₀.Rd.2.1, F₀.Ru.2.1, F₀.Ra.2.1, fun h' => F₀.ud (ss _ _ π₁ h'), F₀.ua⟩
  have n₂4 : n₂.sameSide (w 4) π₁ := rs _ _ _ π₁ ⟨F₂.bn, F₀.hd, F₀.Rd.2.1⟩
  have m₂5 : m₂.sameSide (w 5) π₁ :=
    rs _ _ _ π₁ ⟨(Space.between_symm _ _ _ F₂.bm).1, F₀.ha, F₀.Ra.2.1⟩
  have nm₂ : n₂.sameSide m₂ π₁ := st _ _ _ π₁ ⟨n₂4, st _ _ _ π₁ ⟨w45, ss _ _ π₁ m₂5⟩⟩
  have P4 : P.sameSide (w 4) π₁ :=
    st _ _ _ π₁ ⟨ss _ _ π₁ (bss _ _ _ π₁ ⟨F₂.bp, nm₂⟩), n₂4⟩
  have s₁ : ¬ (w 8).sameSide P π₁ := fun h' => F₀.ud (st _ _ _ π₁ ⟨h', P4⟩)
  have Pπ : ¬ P.onPlane π₁ := (Space.same_side_not_on _ _ π₁ P4).1
  have w23 : (w 2).sameSide (w 3) τ := Space.same_side_two _ (w 12) _ τ
    ⟨F₂.Rc.2.1, F₂.Ru.2.1, F₂.Rd.2.1, fun h' => F₂.uc (ss _ _ τ h'), F₂.ud⟩
  have m₀3 : m₀.sameSide (w 3) τ :=
    ss _ _ τ (bss _ _ _ τ ⟨(Space.between_symm _ _ _ F₀.bm).1, ss _ _ τ w23⟩)
  have m₀τ := (Space.same_side_not_on _ _ τ m₀3).1
  have Qm : Q.sameSide m₀ τ := rs _ _ _ τ ⟨F₀.bp, Hτ, m₀τ⟩
  have Qτ := (Space.same_side_not_on _ _ τ Qm).1
  have TQ : T.sameSide Q τ := rs _ _ _ τ ⟨F₀.br, Hτ, Qτ⟩
  have T3 : T.sameSide (w 3) τ := st _ _ _ τ ⟨TQ, st _ _ _ τ ⟨Qm, m₀3⟩⟩
  have s₂ : ¬ T.sameSide X τ := fun h' =>
    F₂.ud (st _ _ _ τ ⟨ss _ _ τ (st _ _ _ τ ⟨h', XU⟩), T3⟩)
  have Tτ := (Space.same_side_not_on _ _ τ T3).1
  -- `W`, `H`, `X` on one straight line [Prop. 6.32]
  have whx := axis_space ⟨Hσ, Qσ, Tσ, Wσ, Pσ, Xσ⟩ RQ F₀.br F₀.Ru Hπ Qπ RX F₀.eu G₃ K₈ PX
    hg g0 gh s₁ Pπ s₂ Tτ
  -- `RP` at right angles to the plane `HPX` [Prop. 11.4], and `UX` parallel to it
  -- [Props. 11.6, 1.33], so at right angles too [Prop. 11.8]
  obtain ⟨PX', PPX, XPX⟩ := Space.line_from_points P X nXP.symm
  have PXσ := Space.line_in_plane P X PX' σ ⟨nXP.symm, PPX, XPX, Pσ, Xσ⟩
  have RR : RightToPlane R P σ := Elements.Book11.proposition_4 H X P R HP PX' σ ⟨HPσ,
      PXσ, PHP, PPX, HHP,
    XPX, nHP, nXP, fun e => XHP (e ▸ XPX), nRP, K₁₅, by
      rw [Space.angle_symm R P X ⟨nRP, nXP⟩]; exact RX.2.2 R Rτ nRP⟩
  have nUX : w 12 ≠ X := ne_of_dist ux g0
  obtain ⟨UX, UUX, XUX⟩ := Space.line_from_points (w 12) X nUX
  obtain ⟨RP, RRP, PRP⟩ := Space.line_from_points R P nRP
  obtain ⟨ρ, h₁, h₂, h₃⟩ := above_parallel F₂.Ru RX (ss _ _ τ XU) nRP
    (by rw [sy X P, PX, sy, F₂.eu]) UX RP UUX XUX RRP PRP
  have RU : RightToPlane (w 12) X σ := Elements.Book11.proposition_8 R P (w 12) X RP UX σ
    ⟨⟨ρ, h₂, h₁, fun y hy hy' => h₃ y hy' hy⟩, RR, RRP, PRP, UUX, XUX, Xσ, nUX⟩
  -- `U`, `B` on one side of that plane: else the square on `UB` would be greater
  have nR₀' := nR₀
  have hUB : Space.dist (w 0) (w 12) * Space.dist (w 0) (w 12) =
      h * h + (h - g) * (h - g) + g * g := by
    rw [above_dist F₂.Ru F₂.hd nR₀, K₄, F₂.eu]
  have hub : (w 12).sameSide (w 0) σ := by
    by_contra hn
    have := above_opp RU RB hn nXH
    rw [sy (w 12) (w 0), hUB, sy X H, hHX, ux, hB] at this
    have : h * g = 0 := by linear_combination (-(1 : ℝ) / 4) * this
    exact absurd this (mul_pos h0 g0).ne'
  -- the sides and the bases
  have e₁ : Space.dist (w 0) (w 8) = g + g :=
    dist_of_sq (by rw [hBW]; linear_combination (-2 : ℝ) * hg) (by linarith)
  have e₂ : Space.dist (w 8) (w 1) = g + g := dist_of_sq (by
    rw [sy, above_dist F₀.Ru F₀.ha nT₁, G₅, F₀.eu]; linear_combination (-2 : ℝ) * hg)
    (by linarith)
  have e₃ : Space.dist (w 1) (w 13) = g + g := dist_of_sq (by
    rw [above_dist F₂.Rw F₂.hc nS₁, K₉, F₂.ew]; linear_combination (-2 : ℝ) * hg)
    (by linarith)
  have e₄ : Space.dist (w 13) (w 12) = g + g := by
    rw [above_equal F₂.Rw F₂.Ru (ss _ _ τ UV) nRS.symm (by rw [sy, F₂.eu, sy, F₂.ew]),
      sy, K₁₄]
  have e₅ : Space.dist (w 12) (w 0) = g + g := dist_of_sq (by
    rw [sy, hUB]; linear_combination (-2 : ℝ) * hg) (by linarith)
  have e₇ : Space.dist (w 0) (w 13) = h + h := dist_of_sq (by
    rw [above_dist F₂.Rw F₂.hd nS₀, K₁₀, F₂.ew]; linear_combination (2 : ℝ) * hg)
    (by linarith)
  have e₈ : Space.dist (w 1) (w 12) = h + h := dist_of_sq (by
    rw [above_dist F₂.Ru F₂.hc nR₁, K₁₁, F₂.eu]; linear_combination (2 : ℝ) * hg)
    (by linarith)
  have hds : h + h < (g + g) + (g + g) := golden_gt hg g0 gh
  obtain ⟨⟨ρ', p₁, p₂, p₃, p₄, p₅⟩, a₁, a₂, a₃,
      a₄⟩ := face_plane RB RU F₀.bn uxv whx hub ux
    xv hB hC gh e₁ e₂ e₃ e₄ e₅ d₀₁ e₇ e₈ (by linarith) hds
  refine ⟨by rw [sy]; exact e₁, e₂, fun x₀ y₀ z₀ r₁ r₂ r₃ => ?_⟩
  have θ := angle_eq_of_sides (by linarith) hds (by rw [sy]; exact e₁) e₂ d₀₁ r₁ r₂ r₃
  exact ⟨⟨ρ', p₁, p₂, p₃, p₄, p₅⟩, e₁, e₂, e₃, e₄, e₅, by rw [a₁, θ], θ, by rw [a₂, θ],
    by rw [a₃, θ], by rw [a₄, θ]⟩

set_option maxHeartbeats 4000000 in
/-- The end `U` (`v 12`) of a ridge is on the cube's sphere. `O'` raised over the centre
`P` of the face, inside, to half the side is the middle of the diagonal `BF`
(`v 0`, `v 6`) [Prop. 1.47], so the centre of the sphere [Prop. 11.38]; and the square on
`O'U` is those on `PR` and on `O'P`, `RU` together, three times that on half the side,
as the square on `O'B` [Props. 13.4, 13.5]. -/
theorem sphere0 {w : ℕ → Space.Point} {h g : ℝ} (RG : Ridged w h g)
    (hg : g * g = h * (h - g)) (g0 : 0 < g) (gh : g < h) {o : Space.Point} {r : ℝ}
    (E : Enclosed 8 w o r) (hr : r * r = h * h + h * h + h * h) (r0 : 0 < r) :
    Space.dist o (w 12) = r := by
  obtain ⟨CU, hR⟩ := RG
  have h0 : 0 < h := by linarith
  have r2 : RidgeOver w h g (4, 5, 1, 0, 7, 6, 2, 3) (w 12) (w 13) :=
    hR ((4, 5, 1, 0, 7, 6, 2, 3), 12, 13) (by simp [ridges])
  obtain ⟨τ, n₂, m₂, P, R, S, F₂⟩ := r2
  have SQ₂ := (CU.2 (0, 1, 5, 4) (by simp [cubeFaces])).rev CU.1
  obtain ⟨-, d₄₅, d₅₁, d₁₀, d₀₄, B₀, B₁, B₂, B₃⟩ := SQ₂
  obtain ⟨-, -, d₅₆, -, -, -, -, -, -⟩ := CU.2 (4, 5, 6, 7) (by simp [cubeFaces])
  obtain ⟨k, bk,
      ek⟩ := Elements.Book12.exists_mid (w 0) (w 1) (ne_of_dist d₁₀ (by linarith)).symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, K₁₇, K₁₈, K₁₉⟩ :=
    ridge_frame (w 4) (w 5) (w 1) (w 0) n₂ m₂ P k R S τ h g ⟨F₂.ha, F₂.hb, F₂.hc, F₂.hd,
      d₄₅,
      d₅₁, d₁₀, d₀₄, B₀, B₁, B₂, B₃, h0, g0, F₂.bn, F₂.en, F₂.bm, F₂.em, F₂.bp, F₂.ep,
        F₂.br,
      F₂.er, F₂.bs, F₂.es, bk, ek⟩
  have sy := Space.dist_symm
  have ss := Space.same_side_symm
  have st := Space.same_side_trans
  have onb := fun (a b c : Space.Point) (π : Space.Plane) (hb : Space.between a b c)
    (ha : a.onPlane π) (hc : c.onPlane π) => Space.between_on_plane a b c π ⟨hb, ha, hc⟩
  have Pτ := onb _ _ _ τ F₂.bp (onb _ _ _ τ F₂.bn F₂.hd F₂.ha) (onb _ _ _ τ F₂.bm F₂.hb
      F₂.hc)
  have hn : Space.dist (w 0) n₂ = h := by
    have := Elements.Book12.dist_between _ _ _ F₂.bn
    have := F₂.en
    linarith
  -- `O'` over `P` on the side of the cube [Props. 11.12, 1.3]
  obtain ⟨o', Ro, o3, Po⟩ := raise P (w 0) n₂ (w 3) τ ⟨Pτ, F₂.Rd.2.1,
    ne_of_dist hn h0⟩
  rw [hn] at Po
  have w36 : (w 3).sameSide (w 6) τ := Space.same_side_two _ (w 12) _ τ
    ⟨F₂.Rd.2.1, F₂.Ru.2.1, F₂.Rb.2.1, fun h' => F₂.ud (ss _ _ τ h'), F₂.ub⟩
  have q := fun (x : ℝ) => mul_self_nonneg x
  have nP : w 0 ≠ P := by
    refine ne_of_sq (t := h * h + h * h) ?_ (sq_add_pos h0 h)
    rw [sy]; exact K₁₇
  have nP5 : P ≠ w 5 := ne_of_sq K₁₈ (sq_add_pos h0 h)
  have n05 : w 0 ≠ w 5 := ne_of_sq K₁₉ (add_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith)))
  have nPR : P ≠ R := ne_of_dist (by rw [sy]; exact F₂.er) g0
  have e₁ : Space.dist (w 0) o' = r := dist_of_sq (by
    rw [above_dist Ro F₂.hd nP, sy (w 0) P, K₁₇, Po, hr]) r0.le
  have e₂ : Space.dist o' (w 6) = r := dist_of_sq (by
    rw [above_sq Ro F₂.Rb (st _ _ _ τ ⟨o3, w36⟩) nP5, K₁₈, sy o' P, Po, sy (w 6) (w 5),
      d₅₆, hr]; ring) r0.le
  have e₃ : Space.dist (w 0) (w 6) = r + r := dist_of_sq (by
    rw [above_dist F₂.Rb F₂.hd n05, K₁₉, d₅₆]; linear_combination (-4 : ℝ) * hr)
    (by linarith)
  have eo : o = o' := mid_unique r0 (by rw [sy]; exact E 0 (by norm_num)) (E 6 (by
      norm_num))
    e₁ e₂ e₃
  subst eo
  refine dist_of_sq ?_ r0.le
  have hop : ¬ o.sameSide (w 12) τ := fun h' => F₂.ud (st _ _ _ τ ⟨ss _ _ τ h', o3⟩)
  rw [above_opp Ro F₂.Ru hop nPR, sy P R, F₂.er, sy o P, Po, sy (w 12) R, F₂.eu, hr]
  linear_combination (2 : ℝ) * hg

/-! The construction -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- On the ray from `p` towards `n`, at `g` less than `pn`: between `p`, `n`. -/
theorem lay_short : ∀ (p n r : Point) (L : Line), p.onLine L ∧ n.onLine L ∧ r.onLine L ∧
    r ≠ p ∧ ¬ between r p n ∧ |(p─r)| < |(p─n)| → between p r n := by
  euclid_intros
  have hrn : r ≠ n := fun e => by subst e; linarith
  have hpn : p ≠ n := by euclid_finish
  rcases between_points p r n L ⟨‹r ≠ p›.symm, hrn, hpn.symm, ‹_›, ‹_›, ‹_›⟩
    with h' | h' | h'
  · exact h'
  · exact absurd h' ‹_›
  · have := between_if p n r h'
    have := length_pos_of_ne n r hrn.symm
    linarith

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- In the square `abcd` with the side `2h`, the middles `n`, `m` of `da`, `bc` [Prop.
1.10], the centre `p` the middle of `nm`, and `r`, `s` on `pn`, `pm` at `g` from `p`
[Prop. 1.3] (Euclid's `R`, `S`, `RP`, `PS` the greater pieces of `NP`, `PO`). -/
theorem ridge_points : ∀ (a b c d c₀ c₁ : Point) (h g : ℝ),
    |(a─b)| = h + h ∧ |(b─c)| = h + h ∧ |(c─d)| = h + h ∧ |(d─a)| = h + h ∧
    ∠ d:a:b = ∟ ∧ ∠ a:b:c = ∟ ∧ ∠ b:c:d = ∟ ∧ ∠ c:d:a = ∟ ∧ 0 < g ∧ g < h ∧
    |(c₀─c₁)| = g →
    ∃ n m p r s : Point, between d n a ∧ |(d─n)| = |(n─a)| ∧ between b m c ∧
      |(b─m)| = |(m─c)| ∧ between n p m ∧ |(n─p)| = |(p─m)| ∧ between n r p ∧
      |(r─p)| = g ∧ between p s m ∧ |(p─s)| = g := by
  rintro a b c d c₀ c₁ h g ⟨ab, bc, cd, da, A, B, C, D, g0, gh, e₀⟩
  have ne : ∀ x y : Point, |(x─y)| = h + h → x ≠ y := fun x y e hxy => by
    have := zero_segment_onlyif x y hxy
    linarith
  have nab := ne a b ab
  have nbc := ne b c bc
  have ncd := ne c d cd
  have nda := ne d a da
  have n₀ : c₀ ≠ c₁ := fun e => by
    have := zero_segment_onlyif c₀ c₁ e
    linarith
  euclid_apply line_from_points a b as AB
  euclid_apply line_from_points d a as DA
  euclid_apply line_from_points b c as BC
  euclid_apply line_from_points c d as CD
  have A' : ∠ b:a:d = ∟ := by euclid_finish
  have D' : ∠ a:d:c = ∟ := by euclid_finish
  have o₁ := off_line_of_right d a b DA ⟨by euclid_finish, by euclid_finish, nda.symm,
    nab.symm, A⟩
  have o₂ := off_line_of_right a d c DA ⟨by euclid_finish, by euclid_finish, nda,
    ncd, D'⟩
  have o₃ := off_line_of_right b a d AB ⟨by euclid_finish, by euclid_finish, nab, nda, A'⟩
  have o₄ := off_line_of_right a b c AB ⟨by euclid_finish, by euclid_finish, nab.symm,
    nbc.symm, B⟩
  obtain ⟨p₁, s₁⟩ := perp_parallel a d b c DA AB CD (by euclid_finish)
  euclid_apply Elements.Book1.proposition_10 d a DA as n
  euclid_apply Elements.Book1.proposition_10 b c BC as m
  have q₁ : |(n─a)| = h := by
    have := between_if d n a ‹_›
    linarith [segment_symmetric d a]
  have q₂ : |(b─m)| = h := by
    have := between_if b m c ‹_›
    linarith
  obtain ⟨r₁, -, -⟩ := rect_side a b n m AB ⟨by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by rw [segment_symmetric a n, q₁, q₂]⟩
  have hnm : n ≠ m := fun e => by
    subst e
    rw [zero_segment_onlyif n n rfl] at r₁
    linarith
  euclid_apply line_from_points n m as NM
  euclid_apply Elements.Book1.proposition_10 n m NM as p
  have q₃ : |(p─n)| = h := by
    have := between_if n p m ‹_›
    linarith [segment_symmetric n p]
  have q₄ : |(p─m)| = h := by
    have := between_if n p m ‹_›
    linarith
  euclid_apply Elements.Book6.lay_on_ray p n c₀ c₁ NM as r
  euclid_apply Elements.Book6.lay_on_ray p m c₀ c₁ NM as s
  have b₁ := lay_short p n r NM ⟨by euclid_finish, by euclid_finish, ‹_›, ‹_›, ‹_›,
    by linarith⟩
  have b₂ := lay_short p m s NM ⟨by euclid_finish, by euclid_finish, ‹_›, ‹_›, ‹_›,
    by linarith⟩
  refine ⟨n, m, p, r, s, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, (between_symm p r n b₁).1,
    by linarith [segment_symmetric p r], b₂, by linarith⟩

/-- `eb` at right angles to `ba`, `bc`, themselves at right angles in `π`, is at right
angles to `π` [Prop. 11.4]. -/
theorem right_at : ∀ (a b c e : Space.Point) (π : Space.Plane),
    a.onPlane π ∧ b.onPlane π ∧ c.onPlane π ∧ a ≠ b ∧ c ≠ b ∧ e ≠ b ∧
    Space.angle a b c = ∟ ∧ Space.angle e b a = ∟ ∧ Space.angle e b c = ∟ →
    RightToPlane e b π := by
  rintro a b c e π ⟨ha, hb, hc, hab, hcb, heb, A, B, C⟩
  obtain ⟨BA, bA, aA⟩ := Space.line_from_points b a hab.symm
  obtain ⟨BC, bC, cC⟩ := Space.line_from_points b c hcb.symm
  have hc' := right_off_line a b c BA ⟨bA, aA, hab.symm, hcb, A⟩
  exact Elements.Book11.proposition_4 a c b e BA BC π ⟨Space.line_in_plane b a BA π
      ⟨hab.symm, bA, aA, hb, ha⟩,
    Space.line_in_plane b c BC π ⟨hcb.symm, bC, cC, hb, hc⟩, bA, bC, aA, cC, hab, hcb,
    fun e => hc' (e ▸ cC), heb, B, C⟩

/-- Corners `x`, `y` raised to the same height over `a`, `b`, as far apart as `a`, `b`,
  are
on one side of the plane: else the square on `xy` would be greater (`above_opp`). -/
theorem same_side_of_edges {π : Space.Plane} {a b x y : Space.Point} {t : ℝ}
    (Rx : RightToPlane x a π) (Ry : RightToPlane y b π) (hab : a ≠ b)
    (h₁ : Space.dist a x = t) (h₂ : Space.dist b y = t) (ht : 0 < t)
    (h : Space.dist x y = Space.dist a b) : x.sameSide y π := by
  by_contra hn
  have := above_opp Rx Ry hn hab
  rw [h, Space.dist_symm x a, Space.dist_symm y b, h₁, h₂] at this
  nlinarith

set_option maxHeartbeats 16000000 in
/-- The ridge over the base `0123` of a cube with the side `2h`, parallel to `12`: the
points of `ridge_points` in the base, and `u`, `w` raised over `r`, `s` to the height `g`
outside the cube [Props. 11.12, 1.3]. -/
theorem exists_ridge {v : ℕ → Space.Point} {h g : ℝ} (CU : Cube v (h + h)) (g0 : 0 < g)
    (gh : g < h) {c₀ c₁ : Space.Point} (hc : Space.dist c₀ c₁ = g) :
    ∃ u w : Space.Point, RidgeOver v h g (1, 2, 3, 0, 5, 6, 7, 4) u w := by
  have h0 : 0 < h := by linarith
  have mem := fun (f : ℕ × ℕ × ℕ × ℕ) (hf : f ∈ cubeFaces) => CU.2 f hf
  obtain ⟨⟨π, p1, p2, p3, p0⟩, d₁₂, d₂₃, d₃₀, d₀₁, A₀, A₁, A₂, A₃⟩ :=
    (mem (0, 1, 2, 3) (by simp [cubeFaces])).rot
  obtain ⟨-, d₄₅, d₅₆, d₆₇, d₇₄, -, -, -, -⟩ := mem (4, 5, 6, 7) (by simp [cubeFaces])
  obtain ⟨-, -, d₁₅, -, d₄₀, F₀, F₁, -, -⟩ := mem (0, 1, 5, 4) (by simp [cubeFaces])
  obtain ⟨-, -, d₂₆, -, -, G₀, G₁, -, -⟩ := mem (1, 2, 6, 5) (by simp [cubeFaces])
  obtain ⟨-, -, -, -, d₇₃, H₀, H₁, -, -⟩ := mem (3, 2, 6, 7) (by simp [cubeFaces])
  obtain ⟨-, -, -, -, -, I₀, I₁, -, -⟩ := mem (0, 3, 7, 4) (by simp [cubeFaces])
  have ne := fun {x y : Space.Point} (e : Space.dist x y = h + h) => ne_of_dist e (by
      linarith)
  have an := fun (x y z : Space.Point) (hx : x ≠ y) (hz : z ≠ y) => Space.angle_symm x y z
    ⟨hx, hz⟩
  have sy := Space.dist_symm
  -- the edges at right angles to the base [Prop. 11.4]
  have R5 := right_at (v 0) (v 1) (v 2) (v 5) π ⟨p0, p1, p2, (ne d₀₁), (ne d₁₂).symm,
    (ne d₁₅).symm, A₀, by rw [an _ _ _ (ne d₁₅).symm (ne d₀₁)]; exact F₁, G₀⟩
  have R6 := right_at (v 1) (v 2) (v 3) (v 6) π ⟨p1, p2, p3, ne d₁₂, (ne d₂₃).symm,
    (ne d₂₆).symm, A₁, by rw [an _ _ _ (ne d₂₆).symm (ne d₁₂)]; exact G₁,
    by rw [an _ _ _ (ne d₂₆).symm (ne d₂₃).symm]; exact H₁⟩
  have R7 := right_at (v 2) (v 3) (v 0) (v 7) π ⟨p2, p3, p0, ne d₂₃, (ne d₃₀).symm,
    ne d₇₃, A₂, H₀, by rw [an _ _ _ (ne d₇₃) (ne d₃₀).symm]; exact I₁⟩
  have R4 := right_at (v 3) (v 0) (v 1) (v 4) π ⟨p3, p0, p1, ne d₃₀, (ne d₀₁).symm,
    ne d₄₀, A₃, I₀, F₀⟩
  -- the corners over the base on one side of it
  have s₅₆ := same_side_of_edges (t := h + h) R5 R6 (ne d₁₂) d₁₅ d₂₆ (by linarith)
    (by rw [d₅₆, d₁₂])
  have s₆₇ := same_side_of_edges (t := h + h) R6 R7 (ne d₂₃) d₂₆ (by rw [sy]; exact d₇₃)
      (by linarith)
    (by rw [d₆₇, d₂₃])
  have s₇₄ := same_side_of_edges (t := h + h) R7 R4 (ne d₃₀) (by rw [sy]; exact d₇₃)
    (by rw [sy]; exact d₄₀) (by linarith) (by rw [d₇₄, d₃₀])
  -- the points in the base
  obtain ⟨L₀, hL₀, hL₁, -⟩ := Space.plane_from_points c₀ c₁ c₀
  obtain ⟨c₀', oc₀⟩ := Space.pull_point c₀ L₀ hL₀
  obtain ⟨c₁', oc₁⟩ := Space.pull_point c₁ L₀ hL₁
  obtain ⟨a', oa⟩ := Space.pull_point (v 1) π p1
  obtain ⟨b', ob⟩ := Space.pull_point (v 2) π p2
  obtain ⟨c', oc⟩ := Space.pull_point (v 3) π p3
  obtain ⟨d', od⟩ := Space.pull_point (v 0) π p0
  have D' := fun {x y : Space.Point} {x' y' : Point} (hx : π.over x' x) (hy : π.over y'
      y) =>
    Space.over_dist π x' y' x y ⟨hx, hy⟩
  have A' := fun {x y z : Space.Point} {x' y' z' : Point} (hx : π.over x' x)
    (hy : π.over y' y) (hz : π.over z' z) => Space.over_angle π x' y' z' x y z ⟨hx, hy,
      hz⟩
  obtain ⟨n', m', p', r', s', b₁, e₁, b₂, e₂, b₃, e₃, b₄, e₄, b₅, e₅⟩ :=
    ridge_points a' b' c' d' c₀' c₁' h g ⟨by rw [← D' oa ob]; exact d₁₂,
      by rw [← D' ob oc]; exact d₂₃, by rw [← D' oc od]; exact d₃₀,
      by rw [← D' od oa]; exact d₀₁, by rw [← A' od oa ob]; exact A₀,
      by rw [← A' oa ob oc]; exact A₁, by rw [← A' ob oc od]; exact A₂,
      by rw [← A' oc od oa]; exact A₃, g0, gh,
      by rw [← Space.over_dist L₀ c₀' c₁' c₀ c₁ ⟨oc₀, oc₁⟩]; exact hc⟩
  obtain ⟨n, on⟩ := Space.push_point n' π
  obtain ⟨m, om⟩ := Space.push_point m' π
  obtain ⟨p, op⟩ := Space.push_point p' π
  obtain ⟨r, or⟩ := Space.push_point r' π
  obtain ⟨s, os⟩ := Space.push_point s' π
  have B' := fun {x y z : Space.Point} {x' y' z' : Point} (hx : π.over x' x)
    (hy : π.over y' y) (hz : π.over z' z) (h : between x' y' z') =>
    Space.over_between π x' y' z' x y z ⟨hx, hy, hz, h⟩
  -- `u`, `w` raised outside the cube
  obtain ⟨z, zπ, z5⟩ := Space.point_opposite (v 5) π R5.2.1
  have rπ := Space.over_on_plane π r' r or
  have sπ := Space.over_on_plane π s' s os
  have hc₀ : c₀ ≠ c₁ := ne_of_dist hc g0
  obtain ⟨u, Ru, uz, eu⟩ := raise r c₀ c₁ z π ⟨rπ, zπ, hc₀⟩
  obtain ⟨w, Rw, wz, ew⟩ := raise s c₀ c₁ z π ⟨sπ, zπ, hc₀⟩
  have ss := Space.same_side_symm
  have st := Space.same_side_trans
  have o₅ := fun (x : Space.Point) (hx : x.sameSide z π) =>
    (fun h' => z5 (st _ _ _ π ⟨ss _ _ π h', hx⟩) : ¬ x.sameSide (v 5) π)
  have o₆ := fun (x : Space.Point) (hx : x.sameSide z π) =>
    (fun h' => o₅ x hx (st _ _ _ π ⟨h', ss _ _ π s₅₆⟩) : ¬ x.sameSide (v 6) π)
  have o₇ := fun (x : Space.Point) (hx : x.sameSide z π) =>
    (fun h' => o₆ x hx (st _ _ _ π ⟨h', ss _ _ π s₆₇⟩) : ¬ x.sameSide (v 7) π)
  have o₄ := fun (x : Space.Point) (hx : x.sameSide z π) =>
    (fun h' => o₇ x hx (st _ _ _ π ⟨h', ss _ _ π s₇₄⟩) : ¬ x.sameSide (v 4) π)
  exact ⟨u, w, π, n, m, p, r, s, p1, p2, p3, p0, B' od on oa b₁,
    by rw [D' od on, D' on oa]; exact e₁, B' ob om oc b₂,
    by rw [D' ob om, D' om oc]; exact e₂,
    B' on op om b₃, by rw [D' on op, D' op om]; exact e₃, B' on or op b₄,
    by rw [D' or op]; exact e₄, B' op os om b₅, by rw [D' op os]; exact e₅, Ru, Rw,
    by rw [eu, hc], by rw [ew, hc], R5, R6, R7, R4, o₅ u uz, o₆ u uz, o₇ u uz, o₄ u uz,
    o₅ w wz, o₆ w wz, o₇ w wz, o₄ w wz⟩

set_option maxHeartbeats 16000000 in
/-- The figure of 13.17 on a cube with the side `2h`: a ridge over each face, each built
over the base of the cube turned (`exists_ridge`). -/
theorem exists_ridged {v : ℕ → Space.Point} {h g : ℝ} (CU : Cube v (h + h)) (g0 : 0 < g)
    (gh : g < h) {c₀ c₁ : Space.Point} (hc : Space.dist c₀ c₁ = g) :
    ∃ V : ℕ → Space.Point, Ridged V h g ∧ ∀ i < 8, V i = v i := by
  have T := fun (σ : List ℕ) (hσ : CubeTurn σ) =>
    exists_ridge (CU.turn σ hσ) g0 gh hc
  obtain ⟨u₀, w₀, R₀⟩ := exists_ridge CU g0 gh hc
  obtain ⟨u₁, w₁, R₁⟩ :=
    T [7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 16, 17, 15, 14, 12, 13, 19, 18]
      (turns_cube _ (by simp [turns]))
  obtain ⟨u₂, w₂, R₂⟩ :=
    T [0, 4, 5, 1, 3, 7, 6, 2, 12, 13, 16, 17, 18, 19, 10, 11, 14, 15, 8, 9]
      (turns_cube _ (by simp [turns]))
  obtain ⟨u₃, w₃, R₃⟩ :=
    T [5, 6, 2, 1, 4, 7, 3, 0, 15, 14, 19, 18, 10, 11, 17, 16, 8, 9, 13, 12]
      (turns_cube _ (by simp [turns]))
  obtain ⟨u₄, w₄, R₄⟩ :=
    T [7, 3, 2, 6, 4, 0, 1, 5, 16, 17, 12, 13, 19, 18, 9, 8, 15, 14, 11, 10]
      (turns_cube _ (by simp [turns]))
  obtain ⟨u₅, w₅, R₅⟩ :=
    T [0, 3, 7, 4, 1, 2, 6, 5, 18, 19, 14, 15, 8, 9, 16, 17, 10, 11, 12, 13]
      (turns_cube _ (by simp [turns]))
  let V : ℕ → Space.Point := fun i => match i with
    | 8 => u₀ | 9 => w₀ | 10 => w₁ | 11 => u₁ | 12 => u₂ | 13 => w₂ | 14 => w₃ | 15 => u₃
    | 16 => u₄ | 17 => w₄ | 18 => u₅ | 19 => w₅ | i => v i
  refine ⟨V, ⟨⟨CU.1, fun f hf => ?_⟩, fun r hr => ?_⟩, fun i hi => ?_⟩
  · simp only [cubeFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact CU.2 (0, 1, 2, 3) (by simp [cubeFaces])
    · exact CU.2 (4, 5, 6, 7) (by simp [cubeFaces])
    · exact CU.2 (0, 1, 5, 4) (by simp [cubeFaces])
    · exact CU.2 (1, 2, 6, 5) (by simp [cubeFaces])
    · exact CU.2 (3, 2, 6, 7) (by simp [cubeFaces])
    · exact CU.2 (0, 3, 7, 4) (by simp [cubeFaces])
  · simp only [ridges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact R₀
    · exact R₁
    · exact R₂
    · exact R₃
    · exact R₄
    · exact R₅
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! The twelve faces and the twenty corners -/

open Elements.Book5 Elements.Book6 Elements.Book10

/-- A face of five corners turned. -/
def map5 (σ : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | (a, b, c, d, e) => (turn σ a, turn σ b, turn σ c, turn σ d, turn σ e)

/-- Each face of the dodecahedron is the first turned. -/
theorem turns_faces : ∀ f ∈ dodecahedronFaces, ∃ σ ∈ turns, map5 σ (0, 8, 1, 13,
    12) = f := by
  decide

/-- Each end of a ridge is `v 12` turned. -/
theorem turns_ends : ∀ i, 8 ≤ i → i < 20 → ∃ σ ∈ turns, turn σ 12 = i := by decide

/-- The turns keep the cube's corners. -/
theorem turns_corners : ∀ σ ∈ turns, ∀ i < 8, turn σ i < 8 := by decide

/-- The figure is a dodecahedron: each face is the first turned, "similarly" (`face0`);
the angles are all those of the triangle `v 0`, `v 8`, `v 1`. -/
theorem dodecahedron_of {v : ℕ → Space.Point} {h g : ℝ} (RG : Ridged v h g)
    (hg : g * g = h * (h - g)) (g0 : 0 < g) (gh : g < h) : Dodecahedron v (g + g) := by
  obtain ⟨s₁, s₂, -⟩ := face0 RG hg g0 gh
  have d01 := (RG.1.2 (0, 1, 2, 3) (by simp [cubeFaces])).2.1
  refine ⟨by linarith, Space.angle (v 0) (v 8) (v 1), fun f hf => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := turns_faces f hf
  exact (face0 (RG.turn σ (turns_cube σ hσ) (turns_ridge σ hσ)) hg g0 gh).2.2
    (v 0) (v 8) (v 1) s₁ s₂ d01

/-- Its corners are on the sphere of the cube: each end of a ridge is `v 12` turned
(`sphere0`). -/
theorem enclosed_of {v : ℕ → Space.Point} {h g : ℝ} (RG : Ridged v h g)
    (hg : g * g = h * (h - g)) (g0 : 0 < g) (gh : g < h) {o : Space.Point} {r : ℝ}
    (E : Enclosed 8 v o r) (hr : r * r = h * h + h * h + h * h) (r0 : 0 < r) :
    Enclosed 20 v o r := by
  intro i hi
  by_cases h8 : i < 8
  · exact E i h8
  obtain ⟨σ, hσ, rfl⟩ := turns_ends i (by omega) hi
  exact sphere0 (RG.turn σ (turns_cube σ hσ) (turns_ridge σ hσ)) hg g0 gh
    (fun j hj => E _ (turns_corners σ hσ j hj)) hr r0

set_option maxHeartbeats 4000000 in
/-- The dodecahedron in a sphere with the diameter `ab`,
  on the cube of 13.15 with the side
`c` (`cube_side`, `exists_cube`, `cube_enclosed`), `s` the greater piece of `c` cut in
extreme and mean ratio [Prop. 6.30], in System E's plane as `d'e` of `d'b'`. -/
theorem dodeca_figure : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s c : ℝ) (o : Space.Point) (r : ℝ) (d' b' e : Point),
      Dodecahedron v s ∧ Enclosed 20 v o r ∧ r + r = Space.dist a b ∧ Cube v c ∧
      Space.dist a b * Space.dist a b = 3 * (c * c) ∧ extremeMeanRatio d' b' e ∧
      |(d'─b')| = c ∧ |(d'─e)| = s := by
  intro a b hab
  obtain ⟨π, ha, hb, -⟩ := Space.plane_from_points a b a
  obtain ⟨d, hd, hdb, h3⟩ := cube_side a b π ⟨hab, ha, hb⟩
  -- the side `db` cut in extreme and mean ratio at `e` [Prop. 6.30]
  obtain ⟨d', od⟩ := Space.pull_point d π hd
  obtain ⟨b', ob⟩ := Space.pull_point b π hb
  have hdb' : d' ≠ b' := fun e => hdb (Space.over_unique π d' d b ⟨od, e ▸ ob⟩)
  obtain ⟨L, dL, bL⟩ := line_from_points d' b' hdb'
  obtain ⟨e, hE, -⟩ := Elements.Book6.proposition_30 d' b' L ⟨dL, bL, hdb'⟩
  have hde : d' ≠ e := by obtain ⟨hb', -⟩ := hE; euclid_finish
  obtain ⟨y, hy, hsq⟩ := cut_of_extremeMeanRatio d' b' e hdb' hde hE
  have hy₁ : |(d'─e)| + y.val = |(d'─b')| := congrArg Subtype.val hy
  have hy₂ : |(d'─b')| * y.val = |(d'─e)| * |(d'─e)| := congrArg Subtype.val hsq
  have y0 := y.2
  set c := |(d'─b')| with hc
  set s := |(d'─e)| with hs
  have c0 : 0 < c := length_pos_of_ne d' b' hdb'
  have s0 : 0 < s := length_pos_of_ne d' e hde
  -- halves `h`, `g` of `c`, `s`; `g` the greater piece of `h`
  set h := c / 2 with hh
  set g := s / 2 with hg'
  have hg : g * g = h * (h - g) := by
    rw [hh, hg']
    have : y.val = c - s := by linarith
    rw [this] at hy₂
    nlinarith
  have g0 : 0 < g := by linarith
  have gh : g < h := by linarith
  obtain ⟨m', bm, em⟩ := Elements.Book1.proposition_10 d' e
    (Classical.choose (line_from_points d' e hde)) ⟨(Classical.choose_spec
      (line_from_points d' e hde)).1,
        (Classical.choose_spec (line_from_points d' e hde)).2,
      hde⟩
  obtain ⟨c₀, oc₀⟩ := Space.push_point d' π
  obtain ⟨c₁, oc₁⟩ := Space.push_point m' π
  have hc₀ : Space.dist c₀ c₁ = g := by
    rw [Space.over_dist π d' m' c₀ c₁ ⟨oc₀, oc₁⟩, hg']
    have := between_if d' m' e bm
    linarith
  -- the cube on `db` [Props. 11.12, 11.27], and the ridges
  obtain ⟨p, hp⟩ := Space.point_off_plane π
  obtain ⟨v, hC, -⟩ := exists_cube d b p π ⟨hdb, hd, hb, hp⟩
  have hdb₂ : Space.dist d b = h + h := by
    rw [Space.over_dist π d' b' d b ⟨od, ob⟩, hh]; ring
  rw [hdb₂] at hC
  obtain ⟨V, RG, -⟩ := exists_ridged hC g0 gh hc₀
  obtain ⟨o, hE8, hr, h3'⟩ := cube_enclosed V _ RG.1
  set r := Space.dist o (V 4)
  have r0 : 0 < r := by
    have : 0 < Space.dist (V 4) (V 2) := by nlinarith [Space.dist_nonneg (V 4) (V 2)]
    linarith
  have hr3 : r * r = h * h + h * h + h * h := by rw [hr] at h3'; nlinarith
  refine ⟨V, g + g, h + h, o, r, d', b', e, dodecahedron_of RG hg g0 gh,
    enclosed_of RG hg g0 gh hE8 hr3 r0, ?_, RG.1, ?_, hE, by rw [hh]; ring,
    by rw [hg']; ring⟩
  · have : Space.dist (V 4) (V 2) = Space.dist a b := by
      have h₁ := Space.dist_nonneg (V 4) (V 2)
      have h₂ := Space.dist_nonneg a b
      rw [hdb₂] at h3
      nlinarith
    linarith
  · rw [hdb₂] at h3; exact h3

set_option maxHeartbeats 4000000 in
/-- To construct a dodecahedron, enclose it in a sphere with the given diameter, and show
that its side is the irrational line called apotome. Euclid builds the cube of 13.15 and a
ridge over each face, its ends at the greater piece of half the side from the centre of
the face and above it (`Ridged`); one face is plane, equilateral and equiangular
(`face0`), and so are the others, the figure turned; its corners are on the cube's sphere
(`sphere0`). The diameter being rational, so is the cube's side, its square a third of
the diameter's [Prop. 13.15]; the side of the dodecahedron is the greater piece of the
cube's cut in extreme and mean ratio, an apotome [Prop. 13.6]. -/
theorem proposition_17 : ∀ (ρ : Length) (a b : Space.Point) (hab : 0 < Space.dist a b),
    Rational ρ ⟨_, hab⟩ →
    ∃ (v : ℕ → Space.Point) (s : ℝ) (hs : 0 < s) (o : Space.Point) (r : ℝ),
      Dodecahedron v s ∧ Enclosed 20 v o r ∧ r + r = Space.dist a b ∧
      Apotome ρ ⟨s, hs⟩ := by
  intro ρ a b hab hρ
  have hab' : a ≠ b := fun h => by rw [h, Space.dist_self] at hab; exact lt_irrefl _ hab
  obtain ⟨v, s, c, o, r, d', b', e, hD, hE, hr, -, h3, hM, hc,
      hs⟩ := dodeca_figure a b hab'
  have hdb : d' ≠ b' := by obtain ⟨hb', -⟩ := hM; euclid_finish
  have hde : d' ≠ e := by obtain ⟨hb', -⟩ := hM; euclid_finish
  have heb : e ≠ b' := by obtain ⟨hb', -⟩ := hM; euclid_finish
  -- the cube's side is rational: its square the third part of the diameter's
  set D : Length := ⟨_, hab⟩
  have hsq : sq D = (3 : ℕ+) • sq (Length.of d' b' hdb) := Model.ext (by
    rw [Model.val_mult]
    show Space.dist a b * Space.dist a b = _ * (|(d'─b')| * |(d'─b')|)
    rw [h3, hc]; push_cast; ring)
  have hC : Rational ρ (Length.of d' b' hdb) := Rational.of_sq (RationalArea.of_comm
    hρ.sq_rational (Commensurable.of_measures ⟨3, hsq⟩))
  -- the greater piece is an apotome [Prop. 13.6]
  have hA := (Elements.Book13.proposition_6 ρ d' b' e hdb hde heb hM hC).1
  have hs₀ : 0 < s := by rw [← hs]; exact length_pos_of_ne d' e hde
  have : Length.of d' e hde = ⟨s, hs₀⟩ := Subtype.ext hs
  exact ⟨v, s, hs₀, o, r, hD, hE, hr, this ▸ hA⟩

/-- The corollary of 13.17: the side of the dodecahedron is the greater piece of the side
of the cube cut in extreme and mean ratio; here the cube of 13.15 in the same sphere, on
which the dodecahedron is built (its corners `v 0`–`v 7`). -/
theorem proposition_17_corollary : ∀ (a b : Space.Point), a ≠ b →
    ∃ (v : ℕ → Space.Point) (s c : ℝ) (hs : 0 < s) (hc : 0 < c) (o : Space.Point) (r : ℝ),
      Dodecahedron v s ∧ Enclosed 20 v o r ∧ r + r = Space.dist a b ∧ Cube v c ∧
      CutExtremeMean ⟨c, hc⟩ ⟨s, hs⟩ := by
  intro a b hab
  obtain ⟨v, s, c, o, r, d', b', e, hD, hE, hr, hC, -, hM, hc,
      hs⟩ := dodeca_figure a b hab
  have hdb : d' ≠ b' := by obtain ⟨hb', -⟩ := hM; euclid_finish
  have hde : d' ≠ e := by obtain ⟨hb', -⟩ := hM; euclid_finish
  have hs₀ : 0 < s := by rw [← hs]; exact length_pos_of_ne d' e hde
  have hc₀ : 0 < c := by rw [← hc]; exact length_pos_of_ne d' b' hdb
  have h₁ : Length.of d' b' hdb = ⟨c, hc₀⟩ := Subtype.ext hc
  have h₂ : Length.of d' e hde = ⟨s, hs₀⟩ := Subtype.ext hs
  have := cut_of_extremeMeanRatio d' b' e hdb hde hM
  rw [h₁, h₂] at this
  exact ⟨v, s, c, hs₀, hc₀, o, r, hD, hE, hr, hC, this⟩

end Elements.Book13
