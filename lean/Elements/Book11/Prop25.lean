import Elements.Book11.Prop24

set_option systemE.smt false

namespace Elements.Book11

open Elements.Book5 Elements.Book6

/-! The figure of 11.25: equal steps along the edges, cut off by parallel planes. -/

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Steps `x₁x₂`, `x₂x₃` along a parallel `L` to `M`, with parallels `N₁`, `N₂`, `N₃`
through them to `M`: the parallelograms make the whole [Props. 1.34, 1.37]; and if the
steps are equal, so are the steps on `M` [Prop. 1.34], the diagonals `x₁y₂`, `x₂y₃`
[Props. 1.29, 1.4], and the parallelograms. -/
theorem strip : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Point) (L M N₁ N₂ N₃ : Line),
    x₁.onLine L ∧ x₂.onLine L ∧ x₃.onLine L ∧ y₁.onLine M ∧ y₂.onLine M ∧ y₃.onLine M ∧
    x₁.onLine N₁ ∧ y₁.onLine N₁ ∧ x₂.onLine N₂ ∧ y₂.onLine N₂ ∧ x₃.onLine N₃ ∧
    y₃.onLine N₃ ∧ ¬ L.intersectsLine M ∧ ¬ N₁.intersectsLine N₂ ∧
    ¬ N₂.intersectsLine N₃ ∧ ¬ N₁.intersectsLine N₃ ∧ ¬ y₁.onLine L ∧ ¬ x₁.onLine N₂ ∧
    ¬ x₂.onLine N₃ ∧ ¬ x₁.onLine N₃ ∧ between x₁ x₂ x₃ →
    between y₁ y₂ y₃ ∧
    Triangle.area △x₁:x₃:y₃ + Triangle.area △x₁:y₃:y₁ =
      Triangle.area △x₁:x₂:y₂ + Triangle.area △x₁:y₂:y₁ +
      (Triangle.area △x₂:x₃:y₃ + Triangle.area △x₂:y₃:y₂) ∧
    0 < Triangle.area △x₁:x₂:y₂ ∧
    (|(x₁─x₂)| = |(x₂─x₃)| → |(y₁─y₂)| = |(y₂─y₃)| ∧ |(x₁─y₁)| = |(x₂─y₂)| ∧
      |(x₂─y₂)| = |(x₃─y₃)| ∧ |(x₁─y₂)| = |(x₂─y₃)| ∧
      Triangle.area △x₁:x₂:y₂ + Triangle.area △x₁:y₂:y₁ =
        Triangle.area △x₂:x₃:y₃ + Triangle.area △x₂:y₃:y₂) := by
  euclid_intros
  euclid_apply line_from_points x₁ y₂ as D₁₂
  euclid_apply line_from_points x₂ y₃ as D₂₃
  euclid_apply line_from_points x₁ y₃ as D₁₃
  -- the parallelograms [Prop. 1.34]
  obtain ⟨c₁, c₂, -, -, c₃⟩ :=
    Elements.Book1.proposition_34 x₂ x₁ y₂ y₁ L M N₂ N₁ D₁₂ (by euclid_finish)
  obtain ⟨c₄, c₅, -, -, c₆⟩ :=
    Elements.Book1.proposition_34 x₃ x₂ y₃ y₂ L M N₃ N₂ D₂₃ (by euclid_finish)
  obtain ⟨-, -, -, -, c₇⟩ :=
    Elements.Book1.proposition_34 x₃ x₁ y₃ y₁ L M N₃ N₁ D₁₃ (by euclid_finish)
  have hb : between y₁ y₂ y₃ := by euclid_finish
  -- `x₁x₂y₃` is `x₁x₂y₂` [Prop. 1.37]
  have c₁₁ := Elements.Book1.proposition_37' y₃ x₁ x₂ y₂ D₁₃ L D₂₃ D₁₂ N₂ M
    (by euclid_finish)
  have c₁₂ := sum_areas_if x₁ x₃ x₂ y₃ L (by euclid_finish)
  have c₁₃ : 0 < Triangle.area △x₁:x₂:y₂ := by
    have := size_triangle_pos' (a := y₂) (b := x₁) (c := x₂) (L := L)
      ⟨‹_›, ‹_›, by euclid_finish⟩ (by euclid_finish)
    rw [size_triangle] at this
    euclid_finish
  refine ⟨hb, by euclid_finish, c₁₃, fun hd => ?_⟩
  -- the angles `x₁x₂y₂`, `x₂x₃y₃` [Prop. 1.29], so the diagonals [Prop. 1.4]
  euclid_apply extend_point N₂ y₂ x₂ as u
  euclid_apply extend_point N₃ y₃ x₃ as v
  obtain ⟨-, c₈, -⟩ := Elements.Book1.proposition_29' u y₂ v y₃ x₁ x₂ x₃ N₂ N₃ L
    (by euclid_finish)
  obtain ⟨c₉, -, -, c₁₀⟩ := Elements.Book1.proposition_4 x₂ x₁ y₂ x₃ x₂ y₃ L D₁₂ N₂ L D₂₃
    N₃ (by euclid_finish)
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish, ?_⟩
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The strip in space: in a plane `ρ`, cut off by parallel planes `κ₁`, `κ₂`, `κ₃`. -/
theorem strip_space : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Space.Point) (L M : Space.Line)
    (ρ κ₁ κ₂ κ₃ : Space.Plane),
    L.inPlane ρ ∧ M.inPlane ρ ∧ x₁.onLine L ∧ x₂.onLine L ∧ x₃.onLine L ∧ y₁.onLine M ∧
    y₂.onLine M ∧ y₃.onLine M ∧ (∀ p : Space.Point, p.onLine L → ¬ p.onLine M) ∧
    x₁.onPlane κ₁ ∧ y₁.onPlane κ₁ ∧ x₂.onPlane κ₂ ∧ y₂.onPlane κ₂ ∧ x₃.onPlane κ₃ ∧
    y₃.onPlane κ₃ ∧ ParallelPlanes κ₁ κ₂ ∧ ParallelPlanes κ₂ κ₃ ∧ ParallelPlanes κ₁ κ₃ ∧
    Space.between x₁ x₂ x₃ →
    Space.between y₁ y₂ y₃ ∧
    size (pgram x₁ x₃ y₃ y₁) = size (pgram x₁ x₂ y₂ y₁) + size (pgram x₂ x₃ y₃ y₂) ∧
    0 < size (pgram x₁ x₂ y₂ y₁) ∧
    (Space.dist x₁ x₂ = Space.dist x₂ x₃ → Space.dist y₁ y₂ = Space.dist y₂ y₃ ∧
      Space.dist x₁ y₁ = Space.dist x₂ y₂ ∧ Space.dist x₂ y₂ = Space.dist x₃ y₃ ∧
      Space.dist x₁ y₂ = Space.dist x₂ y₃ ∧
      size (pgram x₁ x₂ y₂ y₁) = size (pgram x₂ x₃ y₃ y₂)) := by
  rintro x₁ x₂ x₃ y₁ y₂ y₃ L M ρ κ₁ κ₂ κ₃ ⟨hL, hM, hx₁, hx₂, hx₃, hy₁, hy₂, hy₃, hLM,
    k₁, k₁', k₂, k₂', k₃, k₃', h₁₂, h₂₃, h₁₃, hb⟩
  have := hLM x₁ hx₁
  have := hLM x₂ hx₂
  have := hLM x₃ hx₃
  have n₁ : x₁ ≠ y₁ := fun h => hLM x₁ hx₁ (h ▸ hy₁)
  have n₂ : x₂ ≠ y₂ := fun h => hLM x₂ hx₂ (h ▸ hy₂)
  have n₃ : x₃ ≠ y₃ := fun h => hLM x₃ hx₃ (h ▸ hy₃)
  euclid_apply Space.line_from_points x₁ y₁ n₁ as N₁
  euclid_apply Space.line_from_points x₂ y₂ n₂ as N₂
  euclid_apply Space.line_from_points x₃ y₃ n₃ as N₃
  -- a common point of two of them would be on two of the parallel planes
  have p₁₂ : ∀ p : Space.Point, p.onLine N₁ → ¬ p.onLine N₂ := fun p h h' =>
    h₁₂ p (by euclid_finish) (by euclid_finish)
  have p₂₃ : ∀ p : Space.Point, p.onLine N₂ → ¬ p.onLine N₃ := fun p h h' =>
    h₂₃ p (by euclid_finish) (by euclid_finish)
  have p₁₃ : ∀ p : Space.Point, p.onLine N₁ → ¬ p.onLine N₃ := fun p h h' =>
    h₁₃ p (by euclid_finish) (by euclid_finish)
  euclid_apply Space.pull_point x₁ ρ as x₁'
  euclid_apply Space.pull_point x₂ ρ as x₂'
  euclid_apply Space.pull_point x₃ ρ as x₃'
  euclid_apply Space.pull_point y₁ ρ as y₁'
  euclid_apply Space.pull_point y₂ ρ as y₂'
  euclid_apply Space.pull_point y₃ ρ as y₃'
  euclid_apply Space.pull_line L ρ as L'
  euclid_apply Space.pull_line M ρ as M'
  euclid_apply Space.pull_line N₁ ρ as N₁'
  euclid_apply Space.pull_line N₂ ρ as N₂'
  euclid_apply Space.pull_line N₃ ρ as N₃'
  have := pull_parallel L M L' M' ρ ⟨‹_›, ‹_›, hLM⟩
  have := pull_parallel N₁ N₂ N₁' N₂' ρ ⟨‹_›, ‹_›, p₁₂⟩
  have := pull_parallel N₂ N₃ N₂' N₃' ρ ⟨‹_›, ‹_›, p₂₃⟩
  have := pull_parallel N₁ N₃ N₁' N₃' ρ ⟨‹_›, ‹_›, p₁₃⟩
  have := Space.over_between' ρ x₁' x₂' x₃' x₁ x₂ x₃ ⟨‹_›, ‹_›, ‹_›, hb⟩
  have : ¬ x₁.onLine N₂ := fun h => h₁₂ x₁ k₁ (by euclid_finish)
  have : ¬ x₂.onLine N₃ := fun h => h₂₃ x₂ k₂ (by euclid_finish)
  have : ¬ x₁.onLine N₃ := fun h => h₁₃ x₁ k₁ (by euclid_finish)
  obtain ⟨b, e₁, e₂, e₃⟩ :=
    strip x₁' x₂' x₃' y₁' y₂' y₃' L' M' N₁' N₂' N₃' (by euclid_finish)
  have o₁ := Space.over_area ρ x₁' x₂' y₂' x₁ x₂ y₂ ⟨‹_›, ‹_›, ‹_›⟩
  have o₂ := Space.over_area ρ x₁' y₂' y₁' x₁ y₂ y₁ ⟨‹_›, ‹_›, ‹_›⟩
  have o₃ := Space.over_area ρ x₂' x₃' y₃' x₂ x₃ y₃ ⟨‹_›, ‹_›, ‹_›⟩
  have o₄ := Space.over_area ρ x₂' y₃' y₂' x₂ y₃ y₂ ⟨‹_›, ‹_›, ‹_›⟩
  have o₅ := Space.over_area ρ x₁' x₃' y₃' x₁ x₃ y₃ ⟨‹_›, ‹_›, ‹_›⟩
  have o₆ := Space.over_area ρ x₁' y₃' y₁' x₁ y₃ y₁ ⟨‹_›, ‹_›, ‹_›⟩
  simp only [size_pgram]
  refine ⟨Space.over_between ρ y₁' y₂' y₃' y₁ y₂ y₃ ⟨‹_›, ‹_›, ‹_›, b⟩, by linarith,
    by linarith [area_gte_zero △x₁':y₂':y₁'], fun hd => ?_⟩
  have : |(x₁'─x₂')| = |(x₂'─x₃')| := by euclid_finish
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := e₃ this
  refine ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by linarith⟩

/-- A straight line has a point other than `a`. -/
theorem exists_point_ne (L : Space.Line) (a : Space.Point) :
    ∃ b : Space.Point, b.onLine L ∧ b ≠ a := by
  obtain ⟨π, hL, -⟩ := Space.plane_from_line L a
  euclid_apply Space.pull_line L π as L'
  euclid_apply line_nonempty L' as p'
  euclid_apply exists_distincts_points_on_line L' p' as q'
  euclid_apply Space.push_point p' π as p
  euclid_apply Space.push_point q' π as q
  by_cases hp : p = a
  · exact ⟨q, by euclid_finish, fun h => by
      have : p = q := hp.trans h.symm
      euclid_finish⟩
  · exact ⟨p, by euclid_finish, hp⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Through a point `r` off a plane `τ`, parallels `M₁`, `M₂` to two straight lines `AD`,
`AE` of `τ` meeting at `a` are different: else `AD`, `AE` would be parallel [Prop. 11.9].
-/
theorem parallels_ne : ∀ (r a d e : Space.Point) (AD AE M₁ M₂ : Space.Line)
    (τ ρ₁ ρ₂ : Space.Plane),
    a.onLine AD ∧ d.onLine AD ∧ a.onLine AE ∧ e.onLine AE ∧ a ≠ d ∧ a ≠ e ∧ AD ≠ AE ∧
    AD.inPlane τ ∧ AE.inPlane τ ∧ ¬ r.onPlane τ ∧ AD.inPlane ρ₁ ∧ M₁.inPlane ρ₁ ∧
    AE.inPlane ρ₂ ∧ M₂.inPlane ρ₂ ∧ r.onLine M₁ ∧ r.onLine M₂ ∧
    (∀ p : Space.Point, p.onLine AD → ¬ p.onLine M₁) ∧
    (∀ p : Space.Point, p.onLine AE → ¬ p.onLine M₂) → M₁ ≠ M₂ := by
  rintro r a d e AD AE M₁ M₂ τ ρ₁ ρ₂ ⟨ha, hd, ha', he, had, hae, hne, hADτ, hAEτ, hr,
    hAD₁, hM₁, hAE₂, hM₂, hrM₁, hrM₂, h₁, h₂⟩ hM
  subst hM
  have heAD : ¬ e.onLine AD := fun h => hne
    (Space.line_unique a e AD AE ⟨hae, ha, h, ha', he⟩)
  -- `AE` is not in the plane of `AD`, `M₁`, which would be `τ`
  have hAE : ¬ AE.inPlane ρ₁ := fun h => hr (by euclid_finish)
  obtain ⟨_, _, _, h⟩ := proposition_9 AD AE M₁ ρ₁ ρ₂ ⟨hAD₁, hM₁, hAE₂, hM₂, hAE, h₁, h₂⟩
  exact h a ha ha'

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Through a point `r` off a plane `τ`, a plane parallel to it: through parallels to two
straight lines of `τ` [Props. 1.31, 11.15]. -/
theorem parallel_plane : ∀ (r a d e : Space.Point) (AD AE : Space.Line) (τ : Space.Plane),
    a.onLine AD ∧ d.onLine AD ∧ a.onLine AE ∧ e.onLine AE ∧ a ≠ d ∧ a ≠ e ∧ AD ≠ AE ∧
    AD.inPlane τ ∧ AE.inPlane τ ∧ ¬ r.onPlane τ →
    ∃ κ : Space.Plane, r.onPlane κ ∧ ParallelPlanes κ τ := by
  rintro r a d e AD AE τ ⟨ha, hd, ha', he, had, hae, hne, hADτ, hAEτ, hr⟩
  have hrAD : ¬ r.onLine AD := fun h => hr (by euclid_finish)
  have hrAE : ¬ r.onLine AE := fun h => hr (by euclid_finish)
  obtain ⟨ρ₁, hAD₁, hr₁⟩ := Space.plane_from_line AD r
  obtain ⟨ρ₂, hAE₂, hr₂⟩ := Space.plane_from_line AE r
  obtain ⟨M₁, hM₁, hrM₁, h₁⟩ := proposition_1_31 r AD ρ₁ ⟨hAD₁, hr₁, hrAD⟩
  obtain ⟨M₂, hM₂, hrM₂, h₂⟩ := proposition_1_31 r AE ρ₂ ⟨hAE₂, hr₂, hrAE⟩
  have hM := parallels_ne r a d e AD AE M₁ M₂ τ ρ₁ ρ₂ ⟨ha, hd, ha', he, had, hae, hne,
    hADτ, hAEτ, hr, hAD₁, hM₁, hAE₂, hM₂, hrM₁, hrM₂, h₁, h₂⟩
  obtain ⟨q, hq, hqr⟩ := exists_point_ne M₁ r
  obtain ⟨c, hc, hcr⟩ := exists_point_ne M₂ r
  obtain ⟨κ, hM₁κ, hcκ⟩ := Space.plane_from_line M₁ c
  have hM₂κ : M₂.inPlane κ := by euclid_finish
  refine ⟨κ, by euclid_finish, proposition_15 q r c M₁ M₂ AD AE κ τ ⟨hq, hrM₁, hrM₂, hc,
    hqr, hcr, hM, ⟨ρ₁, hM₁, hAD₁, fun p h h' => h₁ p h' h⟩,
    ⟨ρ₂, hM₂, hAE₂, fun p h h' => h₂ p h' h⟩, hM₁κ, hM₂κ, hADτ, hAEτ, hr⟩⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A straight line `N` of a plane `ρ`, meeting a plane `τ` at `d`, meets a plane `κ`
parallel to `τ` which `ρ` meets at `r`: the common sections of `ρ` with `τ`, `κ` are
parallel [Prop. 11.16], and `N` meets one of them. -/
theorem meets_parallel_plane : ∀ (d r : Space.Point) (N : Space.Line)
    (ρ τ κ : Space.Plane),
    N.inPlane ρ ∧ d.onLine N ∧ d.onPlane τ ∧ ¬ N.inPlane τ ∧ ParallelPlanes κ τ ∧
    r.onPlane ρ ∧ r.onPlane κ → ∃ x : Space.Point, x.onLine N ∧ x.onPlane κ := by
  rintro d r N ρ τ κ ⟨hN, hd, hdτ, hNτ, hκ, hr, hrκ⟩
  have hdρ : d.onPlane ρ := by euclid_finish
  have hdκ : ¬ d.onPlane κ := fun h => hκ d h hdτ
  have hρτ : ρ ≠ τ := fun h => hNτ (h ▸ hN)
  have hρκ : ρ ≠ κ := fun h => hdκ (h ▸ hdρ)
  obtain ⟨T, hTρ, hTτ, hT⟩ := proposition_3 d ρ τ ⟨hρτ, hdρ, hdτ⟩
  obtain ⟨K, hKρ, hKκ, -⟩ := proposition_3 r ρ κ ⟨hρκ, hr, hrκ⟩
  have hdT := hT d hdρ hdτ
  obtain ⟨_, _, _, hTK⟩ := proposition_16 T K τ κ ρ
    ⟨fun p h h' => hκ p h' h, hTτ, hTρ, hKκ, hKρ⟩
  have hNT : N ≠ T := fun h => hNτ (h ▸ hTτ)
  euclid_apply Space.pull_point d ρ as d'
  euclid_apply Space.pull_line N ρ as N'
  euclid_apply Space.pull_line T ρ as T'
  euclid_apply Space.pull_line K ρ as K'
  have := pull_parallel T K T' K' ρ ⟨‹_›, ‹_›, hTK⟩
  have : N' ≠ T' := fun h => hNT (Space.over_line_unique ρ N' N T ⟨‹_›, h ▸ ‹_›⟩)
  have : N'.intersectsLine K' := by
    by_contra h
    have := hTK d hdT
    exact this (by
      have := parallel_line_unique d' K' N' T'
      euclid_finish)
  euclid_apply intersection_lines N' K' this as x'
  euclid_apply Space.push_point x' ρ as x
  exact ⟨x, by euclid_finish, by euclid_finish⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Planes `κ`, `μ` parallel to a plane `τ` are parallel to one another: through a common
point `z`, their common sections with the planes through `z` and two straight lines of
`τ` would be the same parallels [Prop. 11.16], and they would be one plane. -/
theorem parallel_planes_trans : ∀ (a d e : Space.Point) (AD AE : Space.Line)
    (τ κ μ : Space.Plane),
    a.onLine AD ∧ d.onLine AD ∧ a.onLine AE ∧ e.onLine AE ∧ a ≠ d ∧ a ≠ e ∧ AD ≠ AE ∧
    AD.inPlane τ ∧ AE.inPlane τ ∧ ParallelPlanes κ τ ∧ ParallelPlanes μ τ ∧ κ ≠ μ →
    ParallelPlanes κ μ := by
  rintro a d e AD AE τ κ μ ⟨ha, hd, ha', he, had, hae, hne, hADτ, hAEτ, hκ, hμ, hκμ⟩ z
    hzκ hzμ
  have hz : ¬ z.onPlane τ := hκ z hzκ
  have haτ : a.onPlane τ := by euclid_finish
  have haκ : ¬ a.onPlane κ := fun h => hκ a h haτ
  have haμ : ¬ a.onPlane μ := fun h => hμ a h haτ
  have hzAD : ¬ z.onLine AD := fun h => hz (by euclid_finish)
  have hzAE : ¬ z.onLine AE := fun h => hz (by euclid_finish)
  obtain ⟨ρ₁, hAD₁, hz₁⟩ := Space.plane_from_line AD z
  obtain ⟨ρ₂, hAE₂, hz₂⟩ := Space.plane_from_line AE z
  have ha₁ : a.onPlane ρ₁ := by euclid_finish
  have ha₂ : a.onPlane ρ₂ := by euclid_finish
  -- the common sections through `z`, parallel to `AD` and to `AE`
  have sect : ∀ (ρ ω : Space.Plane) (L : Space.Line), L.inPlane ρ → L.inPlane τ →
      a.onPlane ρ → z.onPlane ρ → ParallelPlanes ω τ → z.onPlane ω → ¬ a.onPlane ω →
      ∃ K : Space.Line, K.inPlane ρ ∧ K.inPlane ω ∧ z.onLine K ∧
        ∀ p : Space.Point, p.onLine L → ¬ p.onLine K := by
    intro ρ ω L hLρ hLτ haρ hzρ hω hzω haω
    have : ρ ≠ ω := fun h => haω (h ▸ haρ)
    obtain ⟨K, hKρ, hKω, hK⟩ := proposition_3 z ρ ω ⟨this, hzρ, hzω⟩
    obtain ⟨_, _, _, h⟩ := proposition_16 L K τ ω ρ
      ⟨fun p h h' => hω p h' h, hLτ, hLρ, hKω, hKρ⟩
    exact ⟨K, hKρ, hKω, hK z hzρ hzω, h⟩
  obtain ⟨K₁, hK₁, hK₁κ, hzK₁, pK₁⟩ := sect ρ₁ κ AD hAD₁ hADτ ha₁ hz₁ hκ hzκ haκ
  obtain ⟨M₁, hM₁, hM₁μ, hzM₁, pM₁⟩ := sect ρ₁ μ AD hAD₁ hADτ ha₁ hz₁ hμ hzμ haμ
  obtain ⟨K₂, hK₂, hK₂κ, hzK₂, pK₂⟩ := sect ρ₂ κ AE hAE₂ hAEτ ha₂ hz₂ hκ hzκ haκ
  obtain ⟨M₂, hM₂, hM₂μ, hzM₂, pM₂⟩ := sect ρ₂ μ AE hAE₂ hAEτ ha₂ hz₂ hμ hzμ haμ
  -- in each plane, one parallel through `z` [Prop. 1.30]
  have same : ∀ (ρ : Space.Plane) (L K M : Space.Line), L.inPlane ρ → K.inPlane ρ →
      M.inPlane ρ → z.onLine K → z.onLine M → ¬ z.onLine L →
      (∀ p : Space.Point, p.onLine L → ¬ p.onLine K) →
      (∀ p : Space.Point, p.onLine L → ¬ p.onLine M) → K = M := by
    intro ρ L K M hL hK hM hzK hzM hzL pK pM
    euclid_apply Space.pull_point z ρ as z'
    euclid_apply Space.pull_line L ρ as L'
    euclid_apply Space.pull_line K ρ as K'
    euclid_apply Space.pull_line M ρ as M'
    have := pull_parallel L K L' K' ρ ⟨‹_›, ‹_›, pK⟩
    have := pull_parallel L M L' M' ρ ⟨‹_›, ‹_›, pM⟩
    have := parallel_line_unique z' L' K' M' (by euclid_finish)
    exact Space.over_line_unique ρ K' K M ⟨‹_›, this ▸ ‹_›⟩
  have e₁ := same ρ₁ AD K₁ M₁ hAD₁ hK₁ hM₁ hzK₁ hzM₁ hzAD pK₁ pM₁
  have e₂ := same ρ₂ AE K₂ M₂ hAE₂ hK₂ hM₂ hzK₂ hzM₂ hzAE pK₂ pM₂
  subst e₁ e₂
  have hK := parallels_ne z a d e AD AE K₁ K₂ τ ρ₁ ρ₂ ⟨ha, hd, ha', he, had, hae, hne,
    hADτ, hAEτ, hz, hAD₁, hK₁, hAE₂, hK₂, hzK₁, hzK₂, pK₁, pK₂⟩
  -- two straight lines through `z` in both planes
  obtain ⟨k₁, hk₁, hk₁z⟩ := exists_point_ne K₁ z
  obtain ⟨k₂, hk₂, hk₂z⟩ := exists_point_ne K₂ z
  have : ¬ k₂.onLine K₁ := fun h =>
    hK (Space.line_unique z k₂ K₁ K₂ ⟨hk₂z.symm, hzK₁, h, hzK₂, hk₂⟩)
  exact hκμ (Space.plane_unique z k₁ k₂ K₁ κ μ ⟨hk₁z.symm, hzK₁, hk₁, this,
    by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish⟩)

/-! The parallelepiped as a tube along its edge `ab`, cut by planes parallel to its faces
`adhe`, `bcgf`. -/

/-- The four edges `AB`, `DC`, `EF`, `HG` of a parallelepiped along `ab`, in the faces
`π₁` (`AB`, `DC`), `π₂` (`EF`, `HG`), `σ₁` (`AB`, `EF`), `σ₂` (`DC`, `HG`), and in the
plane `ρ` of `AB`, `HG`, any two not meeting. -/
structure Tube (AB DC EF HG : Space.Line) (π₁ π₂ σ₁ σ₂ ρ : Space.Plane) : Prop where
  π : ParallelPlanes π₁ π₂
  σ : ParallelPlanes σ₁ σ₂
  AB₁ : AB.inPlane π₁
  DC₁ : DC.inPlane π₁
  EF₂ : EF.inPlane π₂
  HG₂ : HG.inPlane π₂
  AB₃ : AB.inPlane σ₁
  EF₃ : EF.inPlane σ₁
  DC₄ : DC.inPlane σ₂
  HG₄ : HG.inPlane σ₂
  AB₅ : AB.inPlane ρ
  HG₅ : HG.inPlane ρ
  ad : ∀ p : Space.Point, p.onLine AB → ¬ p.onLine DC
  ae : ∀ p : Space.Point, p.onLine AB → ¬ p.onLine EF
  ah : ∀ p : Space.Point, p.onLine AB → ¬ p.onLine HG
  dh : ∀ p : Space.Point, p.onLine DC → ¬ p.onLine HG
  eh : ∀ p : Space.Point, p.onLine EF → ¬ p.onLine HG

/-- The section of the tube by a plane `κ`, at `a`, `d`, `e`, `h`. -/
@[simp] abbrev TubeSec (AB DC EF HG : Space.Line) (a d e h : Space.Point)
    (κ : Space.Plane) : Prop :=
  a.onLine AB ∧ d.onLine DC ∧ e.onLine EF ∧ h.onLine HG ∧ a.onPlane κ ∧ d.onPlane κ ∧
    e.onPlane κ ∧ h.onPlane κ

/-- Between two sections by parallel planes, a parallelepiped. -/
theorem Tube.slab {AB DC EF HG : Space.Line} {π₁ π₂ σ₁ σ₂ ρ : Space.Plane}
    (T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ) {a₁ a₂ d₁ d₂ e₁ e₂ h₁ h₂ : Space.Point}
    {κ₁ κ₂ : Space.Plane} (s₁ : TubeSec AB DC EF HG a₁ d₁ e₁ h₁ κ₁)
    (s₂ : TubeSec AB DC EF HG a₂ d₂ e₂ h₂ κ₂) (h : ParallelPlanes κ₁ κ₂) :
    Parallelepiped a₁ a₂ d₂ d₁ e₁ e₂ h₂ h₁ π₁ π₂ σ₁ σ₂ κ₁ κ₂ := by
  obtain ⟨a₁L, d₁L, e₁L, h₁L, a₁κ, d₁κ, e₁κ, h₁κ⟩ := s₁
  obtain ⟨a₂L, d₂L, e₂L, h₂L, a₂κ, d₂κ, e₂κ, h₂κ⟩ := s₂
  have on := Space.on_plane_of_in_plane
  exact ⟨T.π, T.σ, h, on _ _ _ ⟨a₁L, T.AB₁⟩, on _ _ _ ⟨a₂L, T.AB₁⟩,
    on _ _ _ ⟨d₂L, T.DC₁⟩, on _ _ _ ⟨d₁L, T.DC₁⟩, on _ _ _ ⟨e₁L, T.EF₂⟩,
    on _ _ _ ⟨e₂L, T.EF₂⟩, on _ _ _ ⟨h₂L, T.HG₂⟩, on _ _ _ ⟨h₁L, T.HG₂⟩,
    on _ _ _ ⟨a₁L, T.AB₃⟩, on _ _ _ ⟨a₂L, T.AB₃⟩, on _ _ _ ⟨e₂L, T.EF₃⟩,
    on _ _ _ ⟨e₁L, T.EF₃⟩, on _ _ _ ⟨d₁L, T.DC₄⟩, on _ _ _ ⟨d₂L, T.DC₄⟩,
    on _ _ _ ⟨h₂L, T.HG₄⟩, on _ _ _ ⟨h₁L, T.HG₄⟩, a₁κ, d₁κ, h₁κ, e₁κ, a₂κ, d₂κ, h₂κ, e₂κ⟩

/-- Its volume is something: the tetrahedron `a₁a₂d₂h₂` is. -/
theorem Tube.slab_pos {AB DC EF HG : Space.Line} {π₁ π₂ σ₁ σ₂ ρ : Space.Plane}
    (T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ) {a₁ a₂ d₁ d₂ e₁ e₂ h₁ h₂ : Space.Point}
    {κ₁ κ₂ : Space.Plane} (s₁ : TubeSec AB DC EF HG a₁ d₁ e₁ h₁ κ₁)
    (s₂ : TubeSec AB DC EF HG a₂ d₂ e₂ h₂ κ₂) (hne : a₁ ≠ a₂) :
    0 < size (solid a₁ a₂ d₂ d₁ e₁ e₂ h₂ h₁) := by
  obtain ⟨a₁L, -, -, -⟩ := s₁
  obtain ⟨a₂L, d₂L, -, h₂L, -⟩ := s₂
  have hd : ¬ d₂.onLine AB := fun h => T.ad d₂ h d₂L
  have on := Space.on_plane_of_in_plane
  have hh : ¬ h₂.onPlane π₁ := fun h => T.π h₂ h (on _ _ _ ⟨h₂L, T.HG₂⟩)
  have := Space.volume_pos a₁ a₂ d₂ h₂ AB π₁ ⟨hne, a₁L, a₂L, hd, on _ _ _ ⟨a₁L, T.AB₁⟩,
    on _ _ _ ⟨a₂L, T.AB₁⟩, on _ _ _ ⟨d₂L, T.DC₁⟩, hh⟩
  simp only [size_solid, size_prism]
  linarith [Space.volume_nonneg a₁ a₂ e₂ h₂, Space.volume_nonneg a₁ e₁ e₂ h₂,
    Space.volume_nonneg a₁ d₁ d₂ h₂, Space.volume_nonneg a₁ d₁ h₁ h₂,
    Space.volume_nonneg a₁ e₁ h₁ h₂]

/-- Three sections by parallel planes, in order: the slabs between make the whole, the
bases [Props. 1.34, 1.37] and the solids [`solid_cut`]. -/
theorem Tube.add {AB DC EF HG : Space.Line} {π₁ π₂ σ₁ σ₂ ρ : Space.Plane}
    (T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ)
    {a₁ a₂ a₃ d₁ d₂ d₃ e₁ e₂ e₃ h₁ h₂ h₃ : Space.Point} {κ₁ κ₂ κ₃ : Space.Plane}
    (s₁ : TubeSec AB DC EF HG a₁ d₁ e₁ h₁ κ₁) (s₂ : TubeSec AB DC EF HG a₂ d₂ e₂ h₂ κ₂)
    (s₃ : TubeSec AB DC EF HG a₃ d₃ e₃ h₃ κ₃) (h₁₂ : ParallelPlanes κ₁ κ₂)
    (h₂₃ : ParallelPlanes κ₂ κ₃) (h₁₃ : ParallelPlanes κ₁ κ₃)
      (hb : Space.between a₁ a₂ a₃) :
    size (solid a₁ a₃ d₃ d₁ e₁ e₃ h₃ h₁) =
      size (solid a₁ a₂ d₂ d₁ e₁ e₂ h₂ h₁) + size (solid a₂ a₃ d₃ d₂ e₂ e₃ h₃ h₂) ∧
    size (pgram a₁ a₃ d₃ d₁) = size (pgram a₁ a₂ d₂ d₁) + size (pgram a₂ a₃ d₃ d₂) ∧
    0 < size (pgram a₁ a₂ d₂ d₁) := by
  have s₁' := s₁
  have s₂' := s₂
  have s₃' := s₃
  obtain ⟨a₁L, d₁L, e₁L, h₁L, a₁κ, d₁κ, e₁κ, h₁κ⟩ := s₁'
  obtain ⟨a₂L, d₂L, e₂L, h₂L, a₂κ, d₂κ, e₂κ, h₂κ⟩ := s₂'
  obtain ⟨a₃L, d₃L, e₃L, h₃L, a₃κ, d₃κ, e₃κ, h₃κ⟩ := s₃'
  obtain ⟨bd, fa, fp, -⟩ := strip_space a₁ a₂ a₃ d₁ d₂ d₃ AB DC π₁ κ₁ κ₂ κ₃ ⟨T.AB₁, T.DC₁,
    a₁L, a₂L, a₃L, d₁L, d₂L, d₃L, T.ad, a₁κ, d₁κ, a₂κ, d₂κ, a₃κ, d₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  obtain ⟨be, -⟩ := strip_space a₁ a₂ a₃ e₁ e₂ e₃ AB EF σ₁ κ₁ κ₂ κ₃ ⟨T.AB₃, T.EF₃,
    a₁L, a₂L, a₃L, e₁L, e₂L, e₃L, T.ae, a₁κ, e₁κ, a₂κ, e₂κ, a₃κ, e₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  obtain ⟨bh, -⟩ := strip_space a₁ a₂ a₃ h₁ h₂ h₃ AB HG ρ κ₁ κ₂ κ₃ ⟨T.AB₅, T.HG₅,
    a₁L, a₂L, a₃L, h₁L, h₂L, h₃L, T.ah, a₁κ, h₁κ, a₂κ, h₂κ, a₃κ, h₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  refine ⟨solid_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨T.slab s₁ s₃ h₁₃,
    fun p h h' => h₁₂ p h' h, h₂₃, a₂κ, d₂κ, h₂κ, e₂κ, hb, bd, bh, be⟩, fa, fp⟩

/-- Equal slabs laid side by side are equal (Def. 11.10): their tetrahedra have equal
edges, from the strips in the faces and in the plane `ρ`. -/
theorem Tube.copy {AB DC EF HG : Space.Line} {π₁ π₂ σ₁ σ₂ ρ : Space.Plane}
    (T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ)
    {a₁ a₂ a₃ d₁ d₂ d₃ e₁ e₂ e₃ h₁ h₂ h₃ : Space.Point} {κ₁ κ₂ κ₃ : Space.Plane}
    (s₁ : TubeSec AB DC EF HG a₁ d₁ e₁ h₁ κ₁) (s₂ : TubeSec AB DC EF HG a₂ d₂ e₂ h₂ κ₂)
    (s₃ : TubeSec AB DC EF HG a₃ d₃ e₃ h₃ κ₃) (h₁₂ : ParallelPlanes κ₁ κ₂)
    (h₂₃ : ParallelPlanes κ₂ κ₃) (h₁₃ : ParallelPlanes κ₁ κ₃)
      (hb : Space.between a₁ a₂ a₃)
    (hd : Space.dist a₁ a₂ = Space.dist a₂ a₃) :
    size (solid a₁ a₂ d₂ d₁ e₁ e₂ h₂ h₁) = size (solid a₂ a₃ d₃ d₂ e₂ e₃ h₃ h₂) ∧
    size (pgram a₁ a₂ d₂ d₁) = size (pgram a₂ a₃ d₃ d₂) := by
  obtain ⟨a₁L, d₁L, e₁L, h₁L, a₁κ, d₁κ, e₁κ, h₁κ⟩ := s₁
  obtain ⟨a₂L, d₂L, e₂L, h₂L, a₂κ, d₂κ, e₂κ, h₂κ⟩ := s₂
  obtain ⟨a₃L, d₃L, e₃L, h₃L, a₃κ, d₃κ, e₃κ, h₃κ⟩ := s₃
  obtain ⟨bd, -, -, sd⟩ := strip_space a₁ a₂ a₃ d₁ d₂ d₃ AB DC π₁ κ₁ κ₂ κ₃ ⟨T.AB₁, T.DC₁,
    a₁L, a₂L, a₃L, d₁L, d₂L, d₃L, T.ad, a₁κ, d₁κ, a₂κ, d₂κ, a₃κ, d₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  obtain ⟨be, -, -, se⟩ := strip_space a₁ a₂ a₃ e₁ e₂ e₃ AB EF σ₁ κ₁ κ₂ κ₃ ⟨T.AB₃, T.EF₃,
    a₁L, a₂L, a₃L, e₁L, e₂L, e₃L, T.ae, a₁κ, e₁κ, a₂κ, e₂κ, a₃κ, e₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  obtain ⟨-, -, -, sh⟩ := strip_space a₁ a₂ a₃ h₁ h₂ h₃ AB HG ρ κ₁ κ₂ κ₃ ⟨T.AB₅, T.HG₅,
    a₁L, a₂L, a₃L, h₁L, h₂L, h₃L, T.ah, a₁κ, h₁κ, a₂κ, h₂κ, a₃κ, h₃κ, h₁₂, h₂₃, h₁₃, hb⟩
  obtain ⟨dd, ad₁, ad₂, adx, fp⟩ := sd hd
  obtain ⟨de, ae₁, ae₂, aex, -⟩ := se hd
  obtain ⟨dh, ah₁, ah₂, ahx, -⟩ := sh hd
  obtain ⟨-, -, -, sdh⟩ := strip_space d₁ d₂ d₃ h₁ h₂ h₃ DC HG σ₂ κ₁ κ₂ κ₃ ⟨T.DC₄, T.HG₄,
    d₁L, d₂L, d₃L, h₁L, h₂L, h₃L, T.dh, d₁κ, h₁κ, d₂κ, h₂κ, d₃κ, h₃κ, h₁₂, h₂₃, h₁₃, bd⟩
  obtain ⟨-, -, -, seh⟩ := strip_space e₁ e₂ e₃ h₁ h₂ h₃ EF HG π₂ κ₁ κ₂ κ₃ ⟨T.EF₂, T.HG₂,
    e₁L, e₂L, e₃L, h₁L, h₂L, h₃L, T.eh, e₁κ, h₁κ, e₂κ, h₂κ, e₃κ, h₃κ, h₁₂, h₂₃, h₁₃, be⟩
  obtain ⟨-, dh₁, dh₂, dhx, -⟩ := sdh dd
  obtain ⟨-, eh₁, eh₂, ehx, -⟩ := seh de
  refine ⟨?_, fp⟩
  simp only [size_solid, size_prism]
  have c := Space.volume_congr
  rw [c a₁ a₂ d₂ h₂ a₂ a₃ d₃ h₃ ⟨hd, adx, ahx, ad₂, ah₂, dh₂⟩,
    c a₁ a₂ e₂ h₂ a₂ a₃ e₃ h₃ ⟨hd, aex, ahx, ae₂, ah₂, eh₂⟩,
    c a₁ e₁ e₂ h₂ a₂ e₂ e₃ h₃ ⟨ae₁, aex, ahx, de, ehx, eh₂⟩,
    c a₁ d₁ d₂ h₂ a₂ d₂ d₃ h₃ ⟨ad₁, adx, ahx, dd, dhx, dh₂⟩,
    c a₁ d₁ h₁ h₂ a₂ d₂ h₂ h₃ ⟨ad₁, ah₁, ahx, dh₁, dhx, dh⟩,
    c a₁ e₁ h₁ h₂ a₂ e₂ h₂ h₃ ⟨ae₁, ah₁, ahx, eh₁, ehx, dh⟩]

/-! Def. 5.5 for slabs of a solid laid along a straight line, as in 11.25. A slab is
given by its two ends, sections `s`, `t` at the points `pt s`, `pt t` of the straight line
`L` (here pulled back into System E's plane); `F s t` measures it. -/

/-- A measure of slabs: the slabs on either side of a section make the whole (C.N. 2),
equal slabs laid side by side are equal (Def. 11.10), and a slab is something. -/
structure Slabs {S : Type} (pt : S → Point) (ok : S → Prop) (F : S → S → ℝ) : Prop where
  add : ∀ s t u, ok s → ok t → ok u → between (pt s) (pt t) (pt u) → F s u = F s t + F t u
  copy : ∀ s t u, ok s → ok t → ok u → between (pt s) (pt t) (pt u) →
    |(pt s─pt t)| = |(pt t─pt u)| → F s t = F t u
  pos : ∀ s t, ok s → ok t → pt s ≠ pt t → 0 < F s t

variable {S : Type} {pt : S → Point} {ok : S → Prop} {L : Line}

/-- The slabs measured from the other end. -/
theorem Slabs.flip {F : S → S → ℝ} (h : Slabs pt ok F) : Slabs pt ok
    (fun s t => F t s) where
  add s t u hs ht hu hb := by
    rw [h.add u t s hu ht hs (by euclid_finish)]
    ring
  copy s t u hs ht hu hb he := (h.copy u t s hu ht hs (by euclid_finish)
    (by euclid_finish)).symm
  pos s t hs ht hne := h.pos t s ht hs (Ne.symm hne)

/-- Sections can be laid along `L`: beyond `t` from `s`, at the distance `st`. -/
def Extends (pt : S → Point) (ok : S → Prop) (L : Line) : Prop :=
  (∀ s, ok s → (pt s).onLine L) ∧
  ∀ s t, ok s → ok t → pt s ≠ pt t →
    ∃ u, ok u ∧ between (pt s) (pt t) (pt u) ∧ |(pt t─pt u)| = |(pt s─pt t)|

/-- Slabs laid side by side: `xn` is `m` times `xb`, for `F` and `G` together. -/
theorem Slabs.multiple {F G : S → S → ℝ} (hF : Slabs pt ok F) (hG : Slabs pt ok G)
    (he : Extends pt ok L) {x b : S} (hx : ok x) (hb : ok b) (hxb : pt x ≠ pt b)
    {K K' : Type} [Magnitude K] [Kind K] [Magnitude K'] [Kind K'] (m : ℕ+) :
    ∃ n, ok n ∧ (pt n = pt b ∨ between (pt x) (pt b) (pt n)) ∧
      ∃ (h₁ : 0 < F x n) (h₂ : 0 < G x n),
        (Kind.of (F x n) h₁ : K) = m • Kind.of (F x b) (hF.pos x b hx hb hxb) ∧
        (Kind.of (G x n) h₂ : K') = m • Kind.of (G x b) (hG.pos x b hx hb hxb) := by
  -- carry the last slab `n₁ n`, equal to `xb`
  suffices ∀ m : ℕ+, ∃ n₁ n, ok n₁ ∧ ok n ∧ pt n₁ ≠ pt n ∧
      (pt n₁ = pt x ∨ between (pt x) (pt n₁) (pt n)) ∧
      (pt n = pt b ∨ between (pt x) (pt b) (pt n)) ∧
      |(pt n₁─pt n)| = |(pt x─pt b)| ∧ F n₁ n = F x b ∧ G n₁ n = G x b ∧
      ∃ (h₁ : 0 < F x n) (h₂ : 0 < G x n),
        (Kind.of (F x n) h₁ : K) = m • Kind.of (F x b) (hF.pos x b hx hb hxb) ∧
        (Kind.of (G x n) h₂ : K') = m • Kind.of (G x b) (hG.pos x b hx hb hxb) by
    obtain ⟨_, n, _, hn, _, _, hnb, _, _, _, h⟩ := this m
    exact ⟨n, hn, hnb, h⟩
  intro m
  induction m using PNat.recOn with
  | one => exact ⟨x, b, hx, hb, hxb, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl,
      hF.pos x b hx hb hxb, hG.pos x b hx hb hxb, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨n₁, n, hn₁, hn, hne, h₁, h₂, hd, hFn, hGn, hF₀, hG₀, hFm, hGm⟩ := ih
    obtain ⟨n', hn', hb', hd'⟩ := he.2 n₁ n hn₁ hn hne
    have := he.1 x hx
    have := he.1 b hb
    have := he.1 n hn
    have := he.1 n₁ hn₁
    have := he.1 n' hn'
    have hxn : between (pt x) (pt n) (pt n') := by
      rcases h₁ with h₁ | h₁
      · rw [← h₁]
        exact hb'
      · euclid_finish
    have hnn' : pt n ≠ pt n' := by euclid_finish
    have hcF := hF.copy n₁ n n' hn₁ hn hn' hb' hd'.symm
    have hcG := hG.copy n₁ n n' hn₁ hn hn' hb' hd'.symm
    have haF := hF.add x n n' hx hn hn' hxn
    have haG := hG.add x n n' hx hn hn' hxn
    refine ⟨n, n', hn, hn', hnn', Or.inr hxn, Or.inr ?_, by rw [hd', hd],
      by rw [← hcF, hFn], by rw [← hcG, hGn], ?_⟩
    · rcases h₂ with h₂ | h₂
      · rw [← h₂]
        exact hxn
      · euclid_finish
    refine ⟨haF ▸ add_pos hF₀ (hF.pos n n' hn hn' hnn'),
      haG ▸ add_pos hG₀ (hG.pos n n' hn hn' hnn'), ?_, ?_⟩
    · rw [Magnitude.mult_succ, ← hFm, Kind.of_add]
      exact Kind.of_inj.mpr (by rw [haF, ← hcF, hFn])
    · rw [Magnitude.mult_succ, ← hGm, Kind.of_add]
      exact Kind.of_inj.mpr (by rw [haG, ← hcG, hGn])

/-- Of two slabs `lx`, `xn` on either side of `x`, the greater is on the longer side: if
`lx` exceeds `xn`, cut off `xl'` equal to `xn`; `l'x` is equal to `xn` (Def. 11.10), and a
part of `lx`. Missed by Euclid (Fitzpatrick's note). -/
theorem Slabs.compare {F : S → S → ℝ} (hF : Slabs pt ok F) (he : Extends pt ok L)
    {l x n : S} (hl : ok l) (hx : ok x) (hn : ok n) (hb : between (pt l) (pt x) (pt n)) :
    (|(pt l─pt x)| = |(pt x─pt n)| → F l x = F x n) ∧
    (|(pt l─pt x)| < |(pt x─pt n)| → F l x < F x n) ∧
    (|(pt x─pt n)| < |(pt l─pt x)| → F x n < F l x) := by
  have := he.1 l hl
  have := he.1 x hx
  have := he.1 n hn
  refine ⟨hF.copy l x n hl hx hn hb, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n', hn', hb', hd'⟩ := he.2 l x hl hx (by euclid_finish)
    have := he.1 n' hn'
    have hc := hF.copy l x n' hl hx hn' hb' hd'.symm
    have : between (pt x) (pt n') (pt n) := by
      euclid_apply between_if (pt x) (pt n') (pt n)
      euclid_finish
    have := hF.add x n' n hx hn' hn this
    have := hF.pos n' n hn' hn (by euclid_finish)
    linarith
  · obtain ⟨l', hl', hb', hd'⟩ := he.2 n x hn hx (by euclid_finish)
    have := he.1 l' hl'
    have hc := hF.copy l' x n hl' hx hn (by euclid_finish) (by euclid_finish)
    have : between (pt l) (pt l') (pt x) := by
      euclid_apply between_if (pt x) (pt l') (pt l)
      euclid_finish
    have := hF.add l l' x hl hl' hx this
    have := hF.pos l l' hl hl' (by euclid_finish)
    linarith

/-- Def. 5.5: slabs `ax`, `xb` are to one another, by two measures, in the same ratio. -/
theorem Slabs.proportion {F G : S → S → ℝ} (hF : Slabs pt ok F) (hG : Slabs pt ok G)
    (he : Extends pt ok L) {K K' : Type} [Magnitude K] [Kind K] [Magnitude K'] [Kind K']
    {a x b : S} (ha : ok a) (hx : ok x) (hb : ok b) (hab : between (pt a) (pt x) (pt b)) :
    ∃ (h₁ : 0 < F a x) (h₂ : 0 < F x b) (h₃ : 0 < G a x) (h₄ : 0 < G x b),
      Proportion (Kind.of (F a x) h₁ : K) (Kind.of (F x b) h₂)
        (Kind.of (G a x) h₃ : K') (Kind.of (G x b) h₄) := by
  have := he.1 a ha
  have := he.1 x hx
  have := he.1 b hb
  have hax : pt a ≠ pt x := by euclid_finish
  have hxb : pt x ≠ pt b := by euclid_finish
  refine ⟨hF.pos a x ha hx hax, hF.pos x b hx hb hxb, hG.pos a x ha hx hax,
    hG.pos x b hx hb hxb, ?_⟩
  -- equal multiples: `lx` of `ax`, `xn` of `xb`, of bases and solids alike
  have key : ∀ m n : ℕ+, ∃ l n' : S, ok l ∧ ok n' ∧ between (pt l) (pt x) (pt n') ∧
      ∃ (h₁ : 0 < F l x) (h₂ : 0 < F x n') (h₃ : 0 < G l x) (h₄ : 0 < G x n'),
      (Kind.of (F l x) h₁ : K) = m • Kind.of (F a x) (hF.pos a x ha hx hax) ∧
      (Kind.of (F x n') h₂ : K) = n • Kind.of (F x b) (hF.pos x b hx hb hxb) ∧
      (Kind.of (G l x) h₃ : K') = m • Kind.of (G a x) (hG.pos a x ha hx hax) ∧
      (Kind.of (G x n') h₄ : K') = n • Kind.of (G x b) (hG.pos x b hx hb hxb) := by
    intro m n
    obtain ⟨l, hl, hla, h₁, h₃, hFl, hGl⟩ :=
      Slabs.multiple (K := K) (K' := K') hF.flip hG.flip he hx ha (Ne.symm hax) m
    obtain ⟨n', hn', hnb, h₂, h₄, hFn, hGn⟩ :=
      Slabs.multiple (K := K) (K' := K') hF hG he hx hb hxb n
    have := he.1 l hl
    have := he.1 n' hn'
    refine ⟨l, n', hl, hn', ?_, h₁, h₂, h₃, h₄, hFl, hFn, hGl, hGn⟩
    rcases hla with e | e <;> rcases hnb with e' | e'
    · rw [e, e']
      exact hab
    · rw [e]
      euclid_finish
    · rw [e']
      euclid_finish
    · euclid_finish
  -- `F` and `G` compare as the lengths do [`Slabs.compare`]. Missed by Euclid.
  apply Proportion.of_imp <;> intro m n hmn <;>
    obtain ⟨l, n', hl, hn', hb', h₁, h₂, h₃, h₄, hFl, hFn, hGl, hGn⟩ := key m n <;>
    rw [← hFl, ← hFn] at hmn <;> rw [← hGl, ← hGn]
  all_goals
    obtain ⟨cF₁, cF₂, cF₃⟩ := hF.compare he hl hx hn' hb'
    obtain ⟨cG₁, cG₂, cG₃⟩ := hG.compare he hl hx hn' hb'
  · rw [Kind.of_lt] at hmn ⊢
    rcases lt_trichotomy |(pt l─pt x)| |(pt x─pt n')| with h | h | h
    · linarith [cF₂ h]
    · linarith [cF₁ h]
    · exact cG₃ h
  · rw [Kind.of_inj] at hmn ⊢
    rcases lt_trichotomy |(pt l─pt x)| |(pt x─pt n')| with h | h | h
    · linarith [cF₂ h]
    · exact cG₁ h
    · linarith [cF₃ h]
  · rw [Kind.of_lt] at hmn ⊢
    rcases lt_trichotomy |(pt l─pt x)| |(pt x─pt n')| with h | h | h
    · exact cG₂ h
    · linarith [cF₁ h]
    · linarith [cF₃ h]

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The base of a slab is something. -/
theorem Tube.pgram_pos {AB DC EF HG : Space.Line} {π₁ π₂ σ₁ σ₂ ρ : Space.Plane}
    (T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ) {a₁ a₂ d₁ d₂ e₁ e₂ h₁ h₂ : Space.Point}
    {κ₁ κ₂ : Space.Plane} (s₁ : TubeSec AB DC EF HG a₁ d₁ e₁ h₁ κ₁)
    (s₂ : TubeSec AB DC EF HG a₂ d₂ e₂ h₂ κ₂) (hne : a₁ ≠ a₂) :
    0 < size (pgram a₁ a₂ d₂ d₁) := by
  obtain ⟨a₁L, d₁L, -⟩ := s₁
  obtain ⟨a₂L, d₂L, -⟩ := s₂
  have hd : ¬ d₂.onLine AB := fun h => T.ad d₂ h d₂L
  have hAB := T.AB₁
  have := T.DC₁
  obtain ⟨a₁', o₁⟩ := Space.pull_point a₁ π₁ (by euclid_finish)
  obtain ⟨a₂', o₂⟩ := Space.pull_point a₂ π₁ (by euclid_finish)
  obtain ⟨d₁', o₃⟩ := Space.pull_point d₁ π₁ (by euclid_finish)
  obtain ⟨d₂', o₄⟩ := Space.pull_point d₂ π₁ (by euclid_finish)
  obtain ⟨AB', o₅⟩ := Space.pull_line AB π₁ hAB
  have := size_triangle_pos' (a := d₂') (b := a₁') (c := a₂') (L := AB')
    ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩ (by euclid_finish)
  rw [size_triangle] at this
  rw [size_pgram, Space.over_area π₁ a₁' a₂' d₂' a₁ a₂ d₂ ⟨o₁, o₂, o₄⟩,
    Space.over_area π₁ a₁' d₂' d₁' a₁ d₂ d₁ ⟨o₁, o₄, o₃⟩]
  have := area_gte_zero △a₁':d₂':d₁'
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Through any point `r` of the edge `AB`, a section of the parallelepiped by a plane
parallel to `adhe` [`parallel_plane`], or `adhe` itself. -/
theorem section_exists : ∀ (a b c d e f g h r : Space.Point) (AB DC EF HG : Space.Line)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ a.onLine AB ∧ b.onLine AB ∧
    d.onLine DC ∧ c.onLine DC ∧ e.onLine EF ∧ f.onLine EF ∧ h.onLine HG ∧ g.onLine HG ∧
    r.onLine AB → ∃ (d' e' h' : Space.Point) (κ : Space.Plane),
      TubeSec AB DC EF HG r d' e' h' κ ∧ (κ = τ₁ ∨ ParallelPlanes κ τ₁) := by
  rintro a b c d e f g h r AB DC EF HG π₁ π₂ σ₁ σ₂ τ₁ τ₂
    ⟨⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂,
    g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ', aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩, ha, hb, hd,
    hc, he, hf, hh, hg, hr⟩
  by_cases hra : r = a
  · subst hra
    exact ⟨d, e, h, τ₁, ⟨hr, hd, he, hh, aτ, dτ, eτ, hτ'⟩, Or.inl rfl⟩
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ'
  have := hπ a a₁
  have := hσ a aσ
  have := hπ d d₁
  -- `r` is off `adhe`, which `AB` meets at `a` only
  have hrτ : ¬ r.onPlane τ₁ := fun h' => hτ b (by euclid_finish) bτ
  have had : a ≠ d := by euclid_finish
  have hae : a ≠ e := by euclid_finish
  euclid_apply Space.line_from_points a d had as AD
  euclid_apply Space.line_from_points a e hae as AE
  have hne : AD ≠ AE := by
    intro h'
    subst h'
    exact hσ d (by euclid_finish) dσ
  obtain ⟨κ, hrκ, hκ⟩ := parallel_plane r a d e AD AE τ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, had, hae, hne, by euclid_finish,
    by euclid_finish, hrτ⟩
  -- `κ` meets `DC`, `EF` in the faces through `r`, and `HG` in the face through `DC`
  obtain ⟨d', hd', hd'κ⟩ := meets_parallel_plane d r DC π₁ τ₁ κ ⟨by euclid_finish, hd, dτ,
    fun h' => hτ c (by euclid_finish) cτ, hκ, by euclid_finish, hrκ⟩
  obtain ⟨e', he', he'κ⟩ := meets_parallel_plane e r EF σ₁ τ₁ κ ⟨by euclid_finish, he, eτ,
    fun h' => hτ f (by euclid_finish) fτ, hκ, by euclid_finish, hrκ⟩
  obtain ⟨h'', hh', hh'κ⟩ := meets_parallel_plane h d' HG σ₂ τ₁ κ ⟨by euclid_finish, hh,
    hτ', fun h' => hτ g (by euclid_finish) gτ, hκ, by euclid_finish, hd'κ⟩
  exact ⟨d', e', h'', κ, ⟨hr, hd', he', hh', hrκ, hd'κ, he'κ, hh'κ⟩, Or.inr hκ⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Sections at two points `r`, `s` of `AB` are parallel [`parallel_planes_trans`]. -/
theorem sections_parallel : ∀ (a b c d e f g h r s : Space.Point) (AB : Space.Line)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ κ μ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ a.onLine AB ∧ b.onLine AB ∧
    r.onLine AB ∧ s.onLine AB ∧ r ≠ s ∧ r.onPlane κ ∧ s.onPlane μ ∧
    (κ = τ₁ ∨ ParallelPlanes κ τ₁) ∧ (μ = τ₁ ∨ ParallelPlanes μ τ₁) →
    ParallelPlanes κ μ := by
  rintro a b c d e f g h r s AB π₁ π₂ σ₁ σ₂ τ₁ τ₂ κ μ
    ⟨⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂,
    g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ', aτ, dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩, ha, hb, hr,
    hs, hrs, hrκ, hsμ, hκ, hμ⟩
  have := hτ a aτ
  have := hτ d dτ
  have := hπ a a₁
  have := hσ a aσ
  have hab : a ≠ b := by euclid_finish
  -- `AB` is in neither plane: it meets `adhe` only at `a`
  have off : ∀ ω : Space.Plane, (ω = τ₁ ∨ ParallelPlanes ω τ₁) → ¬ AB.inPlane ω := by
    rintro ω (rfl | hω) h'
    · exact hτ b (by euclid_finish) bτ
    · exact hω a (by euclid_finish) aτ
  have hκμ : κ ≠ μ := by
    rintro rfl
    exact off κ hκ (by euclid_finish)
  have had : a ≠ d := by euclid_finish
  have hae : a ≠ e := by euclid_finish
  euclid_apply Space.line_from_points a d had as AD
  euclid_apply Space.line_from_points a e hae as AE
  have hne : AD ≠ AE := by
    intro h'
    subst h'
    exact hσ d (by euclid_finish) dσ
  rcases hκ with rfl | hκ <;> rcases hμ with rfl | hμ
  · exact absurd rfl hκμ
  · exact fun p h₁ h₂ => hμ p h₂ h₁
  · exact hκ
  · exact parallel_planes_trans a d e AD AE τ₁ κ μ ⟨by euclid_finish, by euclid_finish,
      by euclid_finish, by euclid_finish, had, hae, hne, by euclid_finish, by
        euclid_finish,
      hκ, hμ, hκμ⟩

/-- A section of the parallelepiped along `AB`, at `p` (pulled back to `p'` in the base
`π₁`), by the plane `κ` at `d`, `e`, `h` on `DC`, `EF`, `HG`. -/
structure Section where
  p : Space.Point
  p' : Point
  d : Space.Point
  e : Space.Point
  h : Space.Point
  κ : Space.Plane

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- If a parallelepiped `abcd`-`efgh` is cut by a plane `κ` parallel to the opposite
planes `adhe`, `bcgf`, then as the base `axwd` is to the base `xbcw`, so the solid
`axwd`-`eyzh` is to the solid `xbcw`-`yfgz`. Equal multiples are laid along `ab` both
ways, of the bases and of the solids alike (Def. 11.10, [Prop. 11.24]), and compared
[Def. 5.5]: `Slabs.proportion`. -/
theorem proposition_25 : ∀ (a b c d e f g h x w z y : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ κ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧ ParallelPlanes κ τ₁ ∧
    ParallelPlanes κ τ₂ ∧ x.onPlane κ ∧ w.onPlane κ ∧ z.onPlane κ ∧ y.onPlane κ ∧
    Space.between a x b ∧ Space.between d w c ∧ Space.between h z g ∧
    Space.between e y f →
    pgram a x w d ∶ pgram x b c w ∷ solid a x w d e y z h ∶ solid x b c w y f g z := by
  rintro a b c d e f g h x w z y π₁ π₂ σ₁ σ₂ τ₁ τ₂ κ ⟨P, hκ₁, hκ₂, xκ, wκ, zκ, yκ, hax,
    hdw, hhz, hey⟩
  have P' := P
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ', aτ,
    dτ, hτ', eτ, bτ, cτ, gτ, fτ⟩ := P'
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ'
  have := hπ a a₁
  have := hπ b b₁
  have := hπ c c₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hσ e eσ
  have := hσ f fσ
  -- the edges along `ab`
  obtain ⟨AB, hA, hB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, hD, hC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨EF, hE, hF⟩ := Space.line_from_points e f (by euclid_finish)
  obtain ⟨HG, hH, hG⟩ := Space.line_from_points h g (by euclid_finish)
  have hx : x.onLine AB := by euclid_finish
  have hw : w.onLine DC := by euclid_finish
  have hy : y.onLine EF := by euclid_finish
  have hz : z.onLine HG := by euclid_finish
  obtain ⟨_, _, _, ad⟩ := proposition_16 AB DC σ₁ σ₂ π₁ ⟨hσ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  obtain ⟨_, _, _, dh⟩ := proposition_16 DC HG π₁ π₂ σ₂ ⟨hπ, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  -- `AB`, `HG` are parallel [Prop. 11.9], in a plane `ρ`
  obtain ⟨ρ, hABρ, hHGρ, -⟩ := proposition_9 AB HG DC π₁ σ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish,
    fun h' => hπ h (by euclid_finish) (by euclid_finish), ad,
    fun p h₁ h₂ => dh p h₂ h₁⟩
  have T : Tube AB DC EF HG π₁ π₂ σ₁ σ₂ ρ :=
    { π := hπ, σ := hσ, AB₁ := by euclid_finish, DC₁ := by euclid_finish,
      EF₂ := by euclid_finish, HG₂ := by euclid_finish, AB₃ := by euclid_finish,
      EF₃ := by euclid_finish, DC₄ := by euclid_finish, HG₄ := by euclid_finish,
      AB₅ := hABρ, HG₅ := hHGρ, ad := ad,
      ae := fun p h₁ h₂ => hπ p (by euclid_finish) (by euclid_finish),
      ah := fun p h₁ h₂ => hσ p (by euclid_finish) (by euclid_finish),
      dh := dh,
      eh := fun p h₁ h₂ => hσ p (by euclid_finish) (by euclid_finish) }
  -- sections along `AB`, pulled back to `AB'` in `π₁`
  obtain ⟨AB', hAB'⟩ := Space.pull_line AB π₁ T.AB₁
  let ok : Section → Prop := fun s => TubeSec AB DC EF HG s.p s.d s.e s.h s.κ ∧
    (s.κ = τ₁ ∨ ParallelPlanes s.κ τ₁) ∧ π₁.over s.p' s.p
  let F : Section → Section → ℝ := fun s t => size (pgram s.p t.p t.d s.d)
  let G : Section → Section → ℝ := fun s t =>
    size (solid s.p t.p t.d s.d s.e t.e t.h s.h)
  have par : ∀ s t, ok s → ok t → s.p ≠ t.p → ParallelPlanes s.κ t.κ := fun s
    t hs ht hne =>
    sections_parallel a b c d e f g h s.p t.p AB π₁ π₂ σ₁ σ₂ τ₁ τ₂ s.κ t.κ ⟨P, hA, hB,
      hs.1.1, ht.1.1, hne, hs.1.2.2.2.2.1, ht.1.2.2.2.2.1, hs.2.1, ht.2.1⟩
  have ne : ∀ s t, ok s → ok t → s.p' ≠ t.p' → s.p ≠ t.p := fun s t hs ht hne h' =>
    hne (Space.over_inj π₁ s.p' t.p' s.p ⟨hs.2.2, h' ▸ ht.2.2⟩)
  have btw : ∀ s t u, ok s → ok t → ok u → between s.p' t.p' u.p' →
      Space.between s.p t.p u.p := fun s t u hs ht hu hb =>
    Space.over_between π₁ _ _ _ _ _ _ ⟨hs.2.2, ht.2.2, hu.2.2, hb⟩
  have three : ∀ s t u, ok s → ok t → ok u → between s.p' t.p' u.p' →
      ParallelPlanes s.κ t.κ ∧ ParallelPlanes t.κ u.κ ∧ ParallelPlanes s.κ u.κ := by
    intro s t u hs ht hu hb
    have h₁ : s.p' ≠ t.p' := by euclid_finish
    have h₂ : t.p' ≠ u.p' := by euclid_finish
    have h₃ : s.p' ≠ u.p' := by euclid_finish
    exact ⟨par s t hs ht (ne s t hs ht h₁), par t u ht hu (ne t u ht hu h₂),
      par s u hs hu (ne s u hs hu h₃)⟩
  have dist : ∀ s t, ok s → ok t → Space.dist s.p t.p = |(s.p'─t.p')| := fun s t hs ht =>
    Space.over_dist π₁ _ _ _ _ ⟨hs.2.2, ht.2.2⟩
  have sF : Slabs Section.p' ok F :=
    { add := fun s t u hs ht hu hb => by
        obtain ⟨h₁, h₂, h₃⟩ := three s t u hs ht hu hb
        exact (T.add hs.1 ht.1 hu.1 h₁ h₂ h₃ (btw s t u hs ht hu hb)).2.1
      copy := fun s t u hs ht hu hb hd => by
        obtain ⟨h₁, h₂, h₃⟩ := three s t u hs ht hu hb
        exact (T.copy hs.1 ht.1 hu.1 h₁ h₂ h₃ (btw s t u hs ht hu hb)
          (by rw [dist s t hs ht, dist t u ht hu, hd])).2
      pos := fun s t hs ht hne => T.pgram_pos hs.1 ht.1 (ne s t hs ht hne) }
  have sG : Slabs Section.p' ok G :=
    { add := fun s t u hs ht hu hb => by
        obtain ⟨h₁, h₂, h₃⟩ := three s t u hs ht hu hb
        exact (T.add hs.1 ht.1 hu.1 h₁ h₂ h₃ (btw s t u hs ht hu hb)).1
      copy := fun s t u hs ht hu hb hd => by
        obtain ⟨h₁, h₂, h₃⟩ := three s t u hs ht hu hb
        exact (T.copy hs.1 ht.1 hu.1 h₁ h₂ h₃ (btw s t u hs ht hu hb)
          (by rw [dist s t hs ht, dist t u ht hu, hd])).1
      pos := fun s t hs ht hne => T.slab_pos hs.1 ht.1 (ne s t hs ht hne) }
  -- a section beyond any other, at an equal distance [`section_exists`]
  have sE : Extends Section.p' ok AB' := by
    refine ⟨fun s hs => Space.over_on_line' π₁ _ _ _ _ ⟨hs.2.2, hAB', hs.1.1⟩,
      fun s t hs ht hne => ?_⟩
    have h₁ := Space.over_on_line' π₁ _ _ _ _ ⟨hs.2.2, hAB', hs.1.1⟩
    have h₂ := Space.over_on_line' π₁ _ _ _ _ ⟨ht.2.2, hAB', ht.1.1⟩
    obtain ⟨u', hu', hb, hd⟩ :=
      Elements.Book6.lay_beyond s.p' t.p' s.p' t.p' AB' ⟨⟨h₁, h₂, hne⟩, hne⟩
    obtain ⟨u, hu⟩ := Space.push_point u' π₁
    have huAB : u.onLine AB := Space.over_on_line π₁ u' AB' u AB ⟨hu, hAB', hu'⟩
    obtain ⟨d', e', h', μ, hsec, hμ⟩ := section_exists a b c d e f g h u AB DC EF HG
      π₁ π₂ σ₁ σ₂ τ₁ τ₂ ⟨P, hA, hB, hD, hC, hE, hF, hH, hG, huAB⟩
    exact ⟨⟨u, u', d', e', h', μ⟩, ⟨hsec, hμ, hu⟩, hb, hd⟩
  -- the sections at `a`, `x`, `b`
  obtain ⟨a', oa⟩ := Space.pull_point a π₁ a₁
  obtain ⟨x', ox⟩ := Space.pull_point x π₁ (by euclid_finish)
  obtain ⟨b', ob⟩ := Space.pull_point b π₁ b₁
  have sa : ok ⟨a, a', d, e, h, τ₁⟩ := ⟨⟨hA, hD, hE, hH, aτ, dτ, eτ, hτ'⟩, Or.inl rfl, oa⟩
  have sx : ok ⟨x, x', w, y, z, κ⟩ := ⟨⟨hx, hw, hy, hz, xκ, wκ, yκ, zκ⟩, Or.inr hκ₁, ox⟩
  have sb : ok ⟨b, b', c, f, g, τ₂⟩ :=
    ⟨⟨hB, hC, hF, hG, bτ, cτ, fτ, gτ⟩, Or.inr fun p h₁ h₂ => hτ p h₂ h₁, ob⟩
  obtain ⟨h₁, h₂, h₃, h₄, hp⟩ := Slabs.proportion (K := Area) (K' := Volume)
    sF sG sE sa sx
    sb (Space.over_between' π₁ a' x' b' a x b ⟨oa, ox, ob, hax⟩)
  exact ⟨h₁, h₂, h₃, h₄, hp⟩

end Elements.Book11
