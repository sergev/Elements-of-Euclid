import Elements.Book11.Prop28

set_option systemE.smt false

namespace Elements.Book11
open Elements.Book5 Elements.Book6

/-- Two tetrahedra on a quadrilateral `q₁q₂q₃q₄` with apex `p`, cut by one diagonal, are
the two cut by the other: both are the four about the crossing `o`. -/
theorem flip22 : ∀ (p q₁ q₂ q₃ q₄ o : Space.Point),
    Space.between q₁ o q₃ ∧ Space.between q₂ o q₄ →
    Space.volume p q₁ q₂ q₃ + Space.volume p q₁ q₃ q₄ =
      Space.volume p q₁ q₂ q₄ + Space.volume p q₂ q₃ q₄ := by
  rintro p q₁ q₂ q₃ q₄ o ⟨h₁, h₂⟩
  have := Space.volume_split q₁ p q₂ q₃ o h₁
  have := Space.volume_split q₁ p q₄ q₃ o h₁
  have := Space.volume_split q₂ p q₁ q₄ o h₂
  have := Space.volume_split q₂ p q₃ q₄ o h₂
  euclid_finish

/-- A prism on `pqr` cut through its lateral edge at `p` and `xx'` (`x` on `qr`, `x'` on
`q'r'`) is the two prisms on `pqx`, `pxr` (C.N. 2): the three tetrahedra of each, cut at
`x`, `x'` [`volume_split`], and the two that differ turned about `o`, where `qr'` crosses
`xx'` [`flip22`]. -/
theorem prism_split : ∀ (p q r x p' q' r' x' o : Space.Point),
    Space.between q x r ∧ Space.between q' x' r' ∧ Space.between q o r' ∧
    Space.between x o x' →
    size (prism p q r p' q' r') = size (prism p q x p' q' x') + size
      (prism p x r p' x' r') := by
  rintro p q r x p' q' r' x' o ⟨h₁, h₂, h₃, h₄⟩
  have := Space.volume_split q p r' r x h₁
  have := Space.volume_split q' p q r' x' h₂
  have := Space.volume_split q' p p' r' x' h₂
  have := flip22 p q x r' x' o ⟨h₃, h₄⟩
  simp only [size_prism]
  euclid_finish

/-- A prism is the same, its first two vertices exchanged: the tetrahedra on the face
`pqq'p'` turned about its centre `o`. -/
theorem prism_swap₁ : ∀ (p q r p' q' r' o : Space.Point),
    Space.between p o q' ∧ Space.between q o p' →
    size (prism q p r q' p' r') = size (prism p q r p' q' r') := by
  rintro p q r p' q' r' o ⟨h₁, h₂⟩
  have := flip22 r' p q q' p' o ⟨h₁, h₂⟩
  have := Space.volume_symm_1 q p r r'
  have : Space.volume r' p q q' = Space.volume p q q' r' := by euclid_finish
  have : Space.volume r' p q' p' = Space.volume p p' q' r' := by euclid_finish
  have : Space.volume r' p q p' = Space.volume q p p' r' := by euclid_finish
  have : Space.volume r' q q' p' = Space.volume q q' p' r' := by euclid_finish
  simp only [size_prism]
  linarith

/-- A prism is the same, its last two vertices exchanged: the tetrahedra on the face
`qrr'q'` turned about its centre `o`. -/
theorem prism_swap₂ : ∀ (p q r p' q' r' o : Space.Point),
    Space.between q o r' ∧ Space.between r o q' →
    size (prism p r q p' r' q') = size (prism p q r p' q' r') := by
  rintro p q r p' q' r' o ⟨h₁, h₂⟩
  have := flip22 p q r r' q' o ⟨h₁, h₂⟩
  have : Space.volume p r q q' = Space.volume p q r q' := by euclid_finish
  have : Space.volume p r r' q' = Space.volume p r r' q' := rfl
  have : Space.volume p p' r' q' = Space.volume p p' q' r' := by euclid_finish
  have : Space.volume p q r' q' = Space.volume p q q' r' := by euclid_finish
  simp only [size_prism]
  linarith


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- A straight line `xy` across the strip between the parallels `L`, `M`, its ends on
either side of a transversal `T` (meeting them at `b`, `f`), crosses `T` between `b`,
`f`. -/
theorem cross_strip : ∀ (b f x y : Point) (L M T : Line),
    b.onLine L ∧ x.onLine L ∧ f.onLine M ∧ y.onLine M ∧ b.onLine T ∧ f.onLine T ∧
    ¬ L.intersectsLine M ∧ ¬ y.onLine L ∧ ¬ x.onLine T ∧ ¬ y.onLine T ∧
    ¬ x.sameSide y T → ∃ o : Point, between x o y ∧ between b o f := by
  rintro b f x y L M T ⟨hb, hx, hf, hy, hbT, hfT, hLM, hyL, hxT, hyT, hs⟩
  euclid_apply line_from_points x y as XY
  euclid_apply intersection_lines_opposing x y T XY
  euclid_apply intersection_lines T XY as o
  have hxo : between x o y := by euclid_finish
  have hML : ¬ M.intersectsLine L := fun h => hLM (intersection_symm _ _ h)
  have hxM : ¬ x.onLine M := fun h => hLM (intersection_lines_common_point x L M
    ⟨hx, h, fun e => hyL (e ▸ hy)⟩)
  have hfL : ¬ f.onLine L := fun h => hLM (intersection_lines_common_point f L M
    ⟨h, hf, fun e => hyL (e ▸ hy)⟩)
  have hbM : ¬ b.onLine M := fun h => hLM (intersection_lines_common_point b L M
    ⟨hb, h, fun e => hyL (e ▸ hy)⟩)
  have hoL : ¬ o.onLine L := by euclid_finish
  have hoM : ¬ o.onLine M := by euclid_finish
  have : o.sameSide y L := pasch_2 x o y L ⟨hxo, hx, hoL⟩
  have : o.sameSide x M := pasch_2 y o x M ⟨(between_symm _ _ _ hxo).1, hy, hoM⟩
  have : f.sameSide y L := _root_.same_side_of_parallel f y L M ⟨hf, hy, hfL, hML⟩
  have : b.sameSide x M := _root_.same_side_of_parallel b x M L ⟨hb, hx, hbM, hLM⟩
  have hoT : o.onLine T := by euclid_finish
  have h₁ : o.sameSide f L := _root_.same_side_trans y o f L
    ⟨_root_.same_side_symm o y L ‹_›, _root_.same_side_symm f y L ‹_›⟩
  have h₂ : o.sameSide b M := _root_.same_side_trans x o b M
    ⟨_root_.same_side_symm o x M ‹_›, _root_.same_side_symm b x M ‹_›⟩
  refine ⟨o, hxo, ?_⟩
  rcases between_points o b f T ⟨fun e => hoL (e ▸ hb), fun e => hbM (e ▸ hf),
    fun e => hoM (e ▸ hf), hoT, hbT, hfT⟩ with h | h | h
  · exact absurd h₁ (pasch_3 o b f L ⟨h, hb⟩)
  · exact h
  · exact absurd h₂ (pasch_3 o f b M ⟨h, hf⟩)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- The diagonals of a parallelogram `qrr'q'` cut one another: `q'` is within the angle
`qrr'`, so `rq'` separates `q`, `r'` [`triple_incidence_1`]. -/
theorem pgram_cross : ∀ (q r q' r' : Point) (L M Q R : Line),
    q.onLine L ∧ r.onLine L ∧ q'.onLine M ∧ r'.onLine M ∧ q.onLine Q ∧ q'.onLine Q ∧
    r.onLine R ∧ r'.onLine R ∧ q ≠ r ∧ ¬ q'.onLine L ∧ ¬ r.onLine Q ∧
    ¬ L.intersectsLine M ∧ ¬ Q.intersectsLine R →
    ∃ o : Point, between q o r' ∧ between r o q' := by
  euclid_intros
  euclid_apply line_from_points r q' as T
  have : ¬ q.sameSide r' T :=
    triple_incidence_1 L T R r q q' r' (by euclid_finish)
  obtain ⟨o, h₁, h₂⟩ := cross_strip r q' q r' L M T (by euclid_finish)
  exact ⟨o, h₁, h₂⟩

/-- The volumes of 11.29: the solids `abcd`-`efgh`, `abcd`-`e'f'g'h'` (`e'`, `f'` on `ef`
produced, beyond `e`, `f`), each two prisms on the triangles of `abfe`, `abf'e'` along
`ad`, and the trapezoid `abf'e` made both ways, its prisms cut and turned about the points
where the diagonals of their faces cross. -/
theorem shear_volume : ∀ (a b c d e f g h e' f' g' h' o o' z₁ z₂ zi zii
    k₁ k₂ k₃ k₄ k₅ k₆ : Space.Point),
    Space.between e e' f' ∧ Space.between h h' g' ∧ Space.between e zi g' ∧
    Space.between e' zi h' ∧ Space.between e f f' ∧ Space.between h g g' ∧
    Space.between e zii g' ∧ Space.between f zii g ∧
    Space.between a o f' ∧ Space.between b o f ∧ Space.between d o' g' ∧
    Space.between c o' g ∧ Space.between a z₁ g' ∧ Space.between o z₁ o' ∧
    Space.between b z₂ g ∧ Space.between o z₂ o' ∧
    Space.between a k₁ c ∧ Space.between b k₁ d ∧ Space.between a k₂ g ∧
    Space.between f k₂ d ∧ Space.between f k₃ g' ∧ Space.between f' k₃ g ∧
    Space.between b k₄ g' ∧ Space.between f' k₄ c ∧ Space.between f' k₅ o' ∧
    Space.between o k₅ g' ∧ Space.between o k₆ g ∧ Space.between f k₆ o' ∧
    size (prism b f f' c g g') = size (prism a e e' d h h') →
    size (solid a b c d e f g h) = size (solid a b c d e' f' g' h') := by
  rintro a b c d e f g h e' f' g' h' o o' z₁ z₂ zi zii k₁ k₂ k₃ k₄ k₅ k₆
    ⟨b₁, b₂, zi₁, zi₂, b₃, b₄, zii₁, zii₂, o₁, o₂, o₁', o₂', z₁₁, z₁₂, z₂₁, z₂₂, k₁₁, k₁₂,
      k₂₁, k₂₂, k₃₁, k₃₂, k₄₁, k₄₂, k₅₁, k₅₂, k₆₁, k₆₂, hc⟩
  have hS : size (solid a b c d e f g h) =
      size (prism a b f d c g) + size (prism a e f d h g) := by
    simp only [size_solid, size_prism]
    ring
  have hS' : size (solid a b c d e' f' g' h') =
      size (prism a b f' d c g') + size (prism a e' f' d h' g') := by
    simp only [size_solid, size_prism]
    ring
  -- `aef'` cut at `e'` and at `f`
  have i₁ := prism_split a e f' e' d h g' h' zi ⟨b₁, b₂, zi₁, zi₂⟩
  have i₂ := prism_split a e f' f d h g' g zii ⟨b₃, b₄, zii₁, zii₂⟩
  -- the trapezoid `abf'f` cut by either diagonal, both into the triangles about `o`
  have s₁ := prism_swap₁ a b f' d c g' k₁ ⟨k₁₁, k₁₂⟩
  have p₁ := prism_split b a f' o c d g' o' z₁ ⟨o₁, o₁', z₁₁, z₁₂⟩
  have s₂ := prism_swap₁ a f f' d g g' k₂ ⟨k₂₁, k₂₂⟩
  have p₂ := prism_split f a f' o g d g' o' z₁ ⟨o₁, o₁', z₁₁, z₁₂⟩
  have p₃ := prism_split a b f o d c g o' z₂ ⟨o₂, o₂', z₂₁, z₂₂⟩
  have s₃ := prism_swap₂ b f f' c g g' k₃ ⟨k₃₁, k₃₂⟩
  have s₄ := prism_swap₁ b f' f c g' g k₄ ⟨k₄₁, k₄₂⟩
  have p₄ := prism_split f' b f o g' c g o' z₂ ⟨o₂, o₂', z₂₁, z₂₂⟩
  -- the small prisms are the same, turned
  have m₁ := prism_swap₁ a b o d c o' k₁ ⟨k₁₁, k₁₂⟩
  have m₂ := prism_swap₂ b f' o c g' o' k₅ ⟨k₅₁, k₅₂⟩
  have m₃ := prism_swap₁ b f' o c g' o' k₄ ⟨k₄₁, k₄₂⟩
  have m₄ := prism_swap₁ a f o d g o' k₂ ⟨k₂₁, k₂₂⟩
  have m₅ := prism_swap₂ a o f d o' g k₆ ⟨k₆₁, k₆₂⟩
  have m₆ := prism_swap₁ o f f' o' g g' k₆ ⟨k₆₁, k₆₂⟩
  have m₇ := prism_swap₂ o f f' o' g g' k₃ ⟨k₃₁, k₃₂⟩
  have m₈ := prism_swap₁ f' o f g' o' g k₅ ⟨k₅₁, k₅₂⟩
  linarith


set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `cross_strip` in a plane `ψ` of space: `x` on the side of `T` of a point `w` of a
parallel `N` to it, and `y` beyond `T` from `w`. -/
theorem cross_space : ∀ (x y w t b f : Space.Point) (Lx Ly T N : Space.Line)
    (ψ : Space.Plane),
    Lx.inPlane ψ ∧ Ly.inPlane ψ ∧ T.inPlane ψ ∧ N.inPlane ψ ∧ x.onLine Lx ∧ b.onLine Lx ∧
    b.onLine T ∧ y.onLine Ly ∧ f.onLine Ly ∧ f.onLine T ∧
    (∀ p : Space.Point, p.onLine Lx → ¬ p.onLine Ly) ∧ x.onLine N ∧ w.onLine N ∧
    (∀ p : Space.Point, p.onLine N → ¬ p.onLine T) ∧ t.onLine T ∧ Space.between w t y →
    ∃ z : Space.Point, Space.between x z y ∧ Space.between b z f := by
  rintro x y w t b f Lx Ly T N ψ ⟨hLx, hLy, hT, hN, hx, hb, hbT, hy, hf, hfT, hxy, hxN,
    hwN, hNT, htT, hwty⟩
  have hxT := hNT x hxN
  have hwT := hNT w hwN
  have hyLx : ¬ y.onLine Lx := fun h => hxy y h hy
  have hyT : ¬ y.onLine T := fun h => hwT (by euclid_finish)
  obtain ⟨x', ox⟩ := Space.pull_point x ψ (by euclid_finish)
  obtain ⟨y', oy⟩ := Space.pull_point y ψ (by euclid_finish)
  obtain ⟨w', ow⟩ := Space.pull_point w ψ (by euclid_finish)
  obtain ⟨t', ot⟩ := Space.pull_point t ψ (by euclid_finish)
  obtain ⟨b', ob⟩ := Space.pull_point b ψ (by euclid_finish)
  obtain ⟨f', of⟩ := Space.pull_point f ψ (by euclid_finish)
  obtain ⟨Lx', oLx⟩ := Space.pull_line Lx ψ hLx
  obtain ⟨Ly', oLy⟩ := Space.pull_line Ly ψ hLy
  obtain ⟨T', oT⟩ := Space.pull_line T ψ hT
  obtain ⟨N', oN⟩ := Space.pull_line N ψ hN
  have := pull_parallel Lx Ly Lx' Ly' ψ ⟨oLx, oLy, hxy⟩
  have := pull_parallel N T N' T' ψ ⟨oN, oT, hNT⟩
  have hb' := Space.over_between' ψ w' t' y' w t y ⟨ow, ot, oy, hwty⟩
  have : ¬ x'.sameSide y' T' := by
    have : x'.sameSide w' T' := _root_.same_side_of_parallel x' w' T' N'
      ⟨by euclid_finish, by euclid_finish, by euclid_finish, by euclid_finish⟩
    have : ¬ w'.sameSide y' T' := pasch_3 w' t' y' T' ⟨hb', by euclid_finish⟩
    euclid_finish
  obtain ⟨z', h₁, h₂⟩ := cross_strip b' f' x' y' Lx' Ly' T' (by euclid_finish)
  obtain ⟨z, oz⟩ := Space.push_point z' ψ
  exact ⟨z, Space.over_between ψ _ _ _ _ _ _ ⟨ox, oz, oy, h₁⟩,
    Space.over_between ψ _ _ _ _ _ _ ⟨ob, oz, of, h₂⟩⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- `pgram_cross` in a plane `ψ` of space. -/
theorem pgram_space : ∀ (q r q' r' : Space.Point) (L M Q R : Space.Line)
    (ψ : Space.Plane),
    L.inPlane ψ ∧ M.inPlane ψ ∧ Q.inPlane ψ ∧ R.inPlane ψ ∧ q.onLine L ∧ r.onLine L ∧
    q'.onLine M ∧ r'.onLine M ∧ q.onLine Q ∧ q'.onLine Q ∧ r.onLine R ∧ r'.onLine R ∧
    q ≠ r ∧ (∀ p : Space.Point, p.onLine L → ¬ p.onLine M) ∧
    (∀ p : Space.Point, p.onLine Q → ¬ p.onLine R) →
    ∃ k : Space.Point, Space.between q k r' ∧ Space.between r k q' := by
  rintro q r q' r' L M Q R ψ ⟨hL, hM, hQ, hR, hq, hr, hq', hr', hqQ, hq'Q, hrR, hr'R, hqr,
    hLM, hQR⟩
  have : ¬ q'.onLine L := fun h => hLM q' h hq'
  have : ¬ r.onLine Q := fun h => hQR r h hrR
  obtain ⟨q₀, oq⟩ := Space.pull_point q ψ (by euclid_finish)
  obtain ⟨r₀, or⟩ := Space.pull_point r ψ (by euclid_finish)
  obtain ⟨q₁, oq'⟩ := Space.pull_point q' ψ (by euclid_finish)
  obtain ⟨r₁, or'⟩ := Space.pull_point r' ψ (by euclid_finish)
  obtain ⟨L', oL⟩ := Space.pull_line L ψ hL
  obtain ⟨M', oM⟩ := Space.pull_line M ψ hM
  obtain ⟨Q', oQ⟩ := Space.pull_line Q ψ hQ
  obtain ⟨R', oR⟩ := Space.pull_line R ψ hR
  have := pull_parallel L M L' M' ψ ⟨oL, oM, hLM⟩
  have := pull_parallel Q R Q' R' ψ ⟨oQ, oR, hQR⟩
  obtain ⟨k', h₁, h₂⟩ := pgram_cross q₀ r₀ q₁ r₁ L' M' Q' R' (by euclid_finish)
  obtain ⟨k, ok⟩ := Space.push_point k' ψ
  exact ⟨k, Space.over_between ψ _ _ _ _ _ _ ⟨oq, ok, or', h₁⟩,
    Space.over_between ψ _ _ _ _ _ _ ⟨or, ok, oq', h₂⟩⟩


/-- A common point of two planes through a straight line `L` is on `L`. -/
theorem on_line_of_planes : ∀ (p c : Space.Point) (L : Space.Line) (π σ : Space.Plane),
    L.inPlane π ∧ L.inPlane σ ∧ c.onPlane π ∧ ¬ c.onPlane σ ∧ p.onPlane π ∧ p.onPlane σ →
    p.onLine L := by
  rintro p c L π σ ⟨hLπ, hLσ, hc, hcσ, hpπ, hpσ⟩
  by_contra hp
  obtain ⟨l₁, hl₁, -⟩ := exists_point_ne L c
  obtain ⟨l₂, hl₂, hl⟩ := exists_point_ne L l₁
  have := Space.plane_unique l₁ l₂ p L π σ ⟨hl.symm, hl₁, hl₂, hp, by euclid_finish,
    by euclid_finish, hpπ, by euclid_finish, by euclid_finish, hpσ⟩
  exact hcσ (this ▸ hc)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- Parallels `N₁`, `N₂`, `N₃` from `L` to `M`, in a plane `ψ`, keep the order of their
points [`strip`]. -/
theorem between_strip : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Space.Point) (L M N₁ N₂ N₃ : Space.Line)
    (ψ : Space.Plane),
    L.inPlane ψ ∧ M.inPlane ψ ∧ N₁.inPlane ψ ∧ N₂.inPlane ψ ∧ N₃.inPlane ψ ∧
    x₁.onLine L ∧ x₂.onLine L ∧ x₃.onLine L ∧ y₁.onLine M ∧ y₂.onLine M ∧ y₃.onLine M ∧
    x₁.onLine N₁ ∧ y₁.onLine N₁ ∧ x₂.onLine N₂ ∧ y₂.onLine N₂ ∧ x₃.onLine N₃ ∧
    y₃.onLine N₃ ∧ (∀ p : Space.Point, p.onLine L → ¬ p.onLine M) ∧
    (∀ p : Space.Point, p.onLine N₁ → ¬ p.onLine N₂) ∧
    (∀ p : Space.Point, p.onLine N₂ → ¬ p.onLine N₃) ∧
    (∀ p : Space.Point, p.onLine N₁ → ¬ p.onLine N₃) ∧ Space.between x₁ x₂ x₃ →
    Space.between y₁ y₂ y₃ := by
  rintro x₁ x₂ x₃ y₁ y₂ y₃ L M N₁ N₂ N₃ ψ ⟨hL, hM, hN₁, hN₂, hN₃, hx₁, hx₂, hx₃, hy₁, hy₂,
    hy₃, h₁, h₁', h₂, h₂', h₃, h₃', hLM, p₁₂, p₂₃, p₁₃, hb⟩
  have := hLM x₁ hx₁
  have : ¬ y₁.onLine L := fun h => hLM y₁ h hy₁
  have : ¬ x₁.onLine N₂ := fun h => p₁₂ x₁ h₁ h
  have : ¬ x₂.onLine N₃ := fun h => p₂₃ x₂ h₂ h
  have : ¬ x₁.onLine N₃ := fun h => p₁₃ x₁ h₁ h
  obtain ⟨x₁', o₁⟩ := Space.pull_point x₁ ψ (by euclid_finish)
  obtain ⟨x₂', o₂⟩ := Space.pull_point x₂ ψ (by euclid_finish)
  obtain ⟨x₃', o₃⟩ := Space.pull_point x₃ ψ (by euclid_finish)
  obtain ⟨y₁', o₄⟩ := Space.pull_point y₁ ψ (by euclid_finish)
  obtain ⟨y₂', o₅⟩ := Space.pull_point y₂ ψ (by euclid_finish)
  obtain ⟨y₃', o₆⟩ := Space.pull_point y₃ ψ (by euclid_finish)
  obtain ⟨L', oL⟩ := Space.pull_line L ψ hL
  obtain ⟨M', oM⟩ := Space.pull_line M ψ hM
  obtain ⟨N₁', oN₁⟩ := Space.pull_line N₁ ψ hN₁
  obtain ⟨N₂', oN₂⟩ := Space.pull_line N₂ ψ hN₂
  obtain ⟨N₃', oN₃⟩ := Space.pull_line N₃ ψ hN₃
  have := pull_parallel L M L' M' ψ ⟨oL, oM, hLM⟩
  have := pull_parallel N₁ N₂ N₁' N₂' ψ ⟨oN₁, oN₂, p₁₂⟩
  have := pull_parallel N₂ N₃ N₂' N₃' ψ ⟨oN₂, oN₃, p₂₃⟩
  have := pull_parallel N₁ N₃ N₁' N₃' ψ ⟨oN₁, oN₃, p₁₃⟩
  have := Space.over_between' ψ x₁' x₂' x₃' x₁ x₂ x₃ ⟨o₁, o₂, o₃, hb⟩
  obtain ⟨b, -⟩ := strip x₁' x₂' x₃' y₁' y₂' y₃' L' M' N₁' N₂' N₃' (by euclid_finish)
  exact Space.over_between ψ _ _ _ _ _ _ ⟨o₄, o₅, o₆, b⟩


/-- The points of a straight line not meeting a plane are on one side of it. -/
theorem same_side_of_line : ∀ (p q : Space.Point) (N : Space.Line) (τ : Space.Plane),
    p.onLine N ∧ q.onLine N ∧ (∀ x : Space.Point, x.onLine N → ¬ x.onPlane τ) →
    p.sameSide q τ := by
  rintro p q N τ ⟨hp, hq, h⟩
  by_contra hs
  obtain ⟨x, hx, hb⟩ := Space.cross_plane p q τ ⟨h p hp, h q hq, hs⟩
  exact h x (by euclid_finish) hx

/-- A straight line `N` crossing a plane `τ` at `x`, with points `p`, `q` on either side:
`x` is between them. -/
theorem between_of_cross : ∀ (p q x : Space.Point) (N : Space.Line) (τ : Space.Plane),
    p.onLine N ∧ q.onLine N ∧ x.onLine N ∧ x.onPlane τ ∧ ¬ p.onPlane τ ∧ ¬ q.onPlane τ ∧
    ¬ p.sameSide q τ → Space.between p x q := by
  rintro p q x N τ ⟨hp, hq, hx, hxτ, hpτ, hqτ, hs⟩
  obtain ⟨y, hy, hb⟩ := Space.cross_plane p q τ ⟨hpτ, hqτ, hs⟩
  have hyN : y.onLine N := by euclid_finish
  by_cases hxy : x = y
  · exact hxy ▸ hb
  · exact absurd (by euclid_finish : p.onPlane τ) hpτ

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 4000000 in
/-- In the plane of the parallels `EF`, `HG`: the straight lines `e'h'`, `f'g'` cut off by
parallels from equal steps `ee'`, `ff'` are joined by equal diagonals `eh'`, `fg'`
[Props. 1.29, 1.4]. -/
theorem shift_diag : ∀ (e e' f f' h' g' : Point) (EF HG EH FG : Line),
    e.onLine EF ∧ e'.onLine EF ∧ f.onLine EF ∧ f'.onLine EF ∧ h'.onLine HG ∧
    g'.onLine HG ∧ e'.onLine EH ∧ h'.onLine EH ∧ f'.onLine FG ∧ g'.onLine FG ∧
    ¬ EF.intersectsLine HG ∧ ¬ EH.intersectsLine FG ∧ ¬ h'.onLine EF ∧
    between e e' f' ∧ between e f f' ∧ |(e─e')| = |(f─f')| ∧
    |(e'─h')| = |(f'─g')| → |(e─h')| = |(f─g')| := by
  euclid_intros
  euclid_apply extend_point EH h' e' as u
  euclid_apply extend_point FG g' f' as v
  obtain ⟨-, h₁, -⟩ := Elements.Book1.proposition_29' u h' v g' e e' f' EH FG EF
    (by euclid_finish)
  euclid_apply line_from_points e h' as D₁
  euclid_apply line_from_points f g' as D₂
  have : ∠ e':f':g' = ∠ f:f':g' := by euclid_finish
  obtain ⟨h₂, -⟩ := Elements.Book1.proposition_4 e' e h' f' f g' EF D₁ EH EF D₂ FG
    (by euclid_finish)
  exact h₂


/-- Points `h`, `g'` of straight lines through `e`, `f'` that do not meet the plane `τ`
are on either side of it, as `e`, `f'` are. -/
theorem opposite_of_lines : ∀ (h g' e f' t : Space.Point) (N M : Space.Line)
    (τ : Space.Plane),
    h.onLine N ∧ e.onLine N ∧ g'.onLine M ∧ f'.onLine M ∧
    (∀ x : Space.Point, x.onLine N → ¬ x.onPlane τ) ∧
    (∀ x : Space.Point, x.onLine M → ¬ x.onPlane τ) ∧ t.onPlane τ ∧ Space.between e t f' →
    ¬ h.sameSide g' τ := by
  rintro h g' e f' t N M τ ⟨hh, he, hg, hf, hN, hM, ht, hb⟩ hs
  have h₁ := same_side_of_line h e N τ ⟨hh, he, hN⟩
  have h₂ := same_side_of_line g' f' M τ ⟨hg, hf, hM⟩
  have := Space.between_opposite e t f' τ ⟨hb, ht, hN e he⟩
  exact this (Space.same_side_trans e h f' τ ⟨Space.same_side_symm h e τ h₁,
    Space.same_side_trans h g' f' τ ⟨hs, h₂⟩⟩)

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 64000000 in
/-- 11.29 when the upper ends `e'f'`, `h'g'` are `ef`, `hg` moved on along their straight
lines: the figure for `shear_volume`. -/
theorem shear : ∀ (a b c d e f g h e' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a b c d e' f' g' h' π₁ π₂ σ₁ σ₂ τ₃ τ₄ ∧
    Space.between e e' f' ∧ Space.between e f f' →
    size (solid a b c d e f g h) = size (solid a b c d e' f' g' h') := by
  rintro a b c d e f g h e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ ⟨P, Q, hb₁, hb₃⟩
  -- edges and diagonals [Props. 1.34, 11.24]
  obtain ⟨l₁, l₂⟩ := P.turn₁.face
  obtain ⟨l₃, l₄⟩ := Q.turn₁.face
  obtain ⟨-, l₅, -⟩ := Q.turn₂.turn₁.diag
  obtain ⟨-, l₆, -⟩ := P.turn₂.turn₁.diag
  obtain ⟨-, l₇⟩ := P.face
  obtain ⟨-, l₈⟩ := P.turn₁.flip.face
  obtain ⟨-, l₉⟩ := Q.turn₁.flip.face
  obtain ⟨l₁₀, l₁₁⟩ := P.flip.face
  obtain ⟨l₁₂, l₁₃⟩ := Q.flip.face
  obtain ⟨⟨ψ₁, aψ, f'ψ, g'ψ, dψ⟩, -, -⟩ := Q.turn₁.diag
  obtain ⟨⟨ψ₃, aψ₃, fψ₃, gψ₃, dψ₃⟩, -, -⟩ := P.turn₁.diag
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ₂,
    aτ, dτ, hτ₁, eτ, bτ, cτ, gτ, fτ⟩ := P
  obtain ⟨-, -, hτ', -, -, -, -, e₂', f₂', g₂', h₂', -, -, fσ', eσ', -, -, gσ', hσ₂',
    aτ₃, dτ₃, hτ₃, eτ₃, bτ₄, cτ₄, gτ₄, fτ₄⟩ := Q
  have := hπ a a₁
  have := hπ b b₁
  have := hπ c c₁
  have := hπ d d₁
  have := hσ a aσ
  have := hσ b bσ
  have := hσ e eσ
  have := hσ f fσ
  have := hσ e' eσ'
  have := hσ f' fσ'
  have := hτ a aτ
  have := hτ d dτ
  have := hτ e eτ
  have := hτ h hτ₁
  have := hτ' a aτ₃
  have := hτ' d dτ₃
  have := hτ' e' eτ₃
  have := hτ' h' hτ₃
  -- the straight lines
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨DC, dDC, cDC⟩ := Space.line_from_points d c (by euclid_finish)
  obtain ⟨EF, eEF, fEF⟩ := Space.line_from_points e f (by euclid_finish)
  obtain ⟨HG, hHG, gHG⟩ := Space.line_from_points h g (by euclid_finish)
  obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
  obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
  obtain ⟨EH, eEH, hEH⟩ := Space.line_from_points e h (by euclid_finish)
  obtain ⟨FG, fFG, gFG⟩ := Space.line_from_points f g (by euclid_finish)
  obtain ⟨EH', eEH', hEH'⟩ := Space.line_from_points e' h' (by euclid_finish)
  obtain ⟨FG', fFG', gFG'⟩ := Space.line_from_points f' g' (by euclid_finish)
  have e'EF := on_line_of_planes e' a EF σ₁ π₂ ⟨by euclid_finish, by euclid_finish, aσ,
    by assumption, eσ', e₂'⟩
  have f'EF := on_line_of_planes f' a EF σ₁ π₂ ⟨by euclid_finish, by euclid_finish, aσ,
    by assumption, fσ', f₂'⟩
  have h'HG := on_line_of_planes h' d HG σ₂ π₂ ⟨by euclid_finish, by euclid_finish, dσ,
    by assumption, hσ₂', h₂'⟩
  have g'HG := on_line_of_planes g' d HG σ₂ π₂ ⟨by euclid_finish, by euclid_finish, dσ,
    by assumption, gσ', g₂'⟩
  have hee' : e ≠ e' := by euclid_finish
  have hff' : f ≠ f' := by euclid_finish
  -- `e` is off `τ₃`, `f` off `τ₄`: else `ef` would be in them
  have heτ₃ : ¬ e.onPlane τ₃ := fun h' => hτ' f' (by euclid_finish) fτ₄
  have hfτ₄ : ¬ f.onPlane τ₄ := fun h' => hτ' e' eτ₃ (by euclid_finish)
  -- `F'G'` misses `τ₂` and `τ₃`, `EH` misses `τ₂` and `τ₃`
  have nF'G'τ₂ : ∀ z : Space.Point, z.onLine FG' → ¬ z.onPlane τ₂ := fun z hz hzτ =>
    hπ z (on_line_of_planes z f BC τ₂ τ₄ ⟨by euclid_finish, by euclid_finish, fτ, hfτ₄,
      hzτ, by euclid_finish⟩ |> fun h' => by euclid_finish) (by euclid_finish)
  have nF'G'τ₃ : ∀ z : Space.Point, z.onLine FG' → ¬ z.onPlane τ₃ := fun z hz hzτ =>
    hτ' z hzτ (by euclid_finish)
  have nEHτ₂ : ∀ z : Space.Point, z.onLine EH → ¬ z.onPlane τ₂ := fun z hz hzτ =>
    hτ z (by euclid_finish) hzτ
  have nEHτ₃ : ∀ z : Space.Point, z.onLine EH → ¬ z.onPlane τ₃ := fun z hz hzτ =>
    hπ z (on_line_of_planes z e AD τ₁ τ₃ ⟨by euclid_finish, by euclid_finish, eτ, heτ₃,
      by euclid_finish, hzτ⟩ |> fun h' => by euclid_finish) (by euclid_finish)
  -- `h'`, `g` between `h`, `g'`, as `e'`, `f` between `e`, `f'`
  have hb₂ := between_of_cross h g' h' HG τ₃ ⟨hHG, g'HG, h'HG, hτ₃, nEHτ₃ h hEH,
    nF'G'τ₃ g' gFG', opposite_of_lines h g' e f' e' EH FG' τ₃ ⟨hEH, eEH, gFG', fFG',
      nEHτ₃, nF'G'τ₃, eτ₃, hb₁⟩⟩
  have hb₄ := between_of_cross h g' g HG τ₂ ⟨hHG, g'HG, gHG, gτ, nEHτ₂ h hEH,
    nF'G'τ₂ g' gFG', opposite_of_lines h g' e f' f EH FG' τ₂ ⟨hEH, eEH, gFG', fFG',
      nEHτ₂, nF'G'τ₂, fτ, hb₃⟩⟩
  have rv : ∀ {x y z : Space.Point}, Space.between x y z → Space.between z y x :=
    fun h => (Space.between_symm _ _ _ h).1
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨DH, dDH, hDH⟩ := Space.line_from_points d h (by euclid_finish)
  obtain ⟨BF, bBF, fBF⟩ := Space.line_from_points b f (by euclid_finish)
  obtain ⟨CG, cCG, gCG⟩ := Space.line_from_points c g (by euclid_finish)
  obtain ⟨AF', aAF', fAF'⟩ := Space.line_from_points a f' (by euclid_finish)
  obtain ⟨DG', dDG', gDG'⟩ := Space.line_from_points d g' (by euclid_finish)
  obtain ⟨BF', bBF', fBF'⟩ := Space.line_from_points b f' (by euclid_finish)
  obtain ⟨CG', cCG', gCG'⟩ := Space.line_from_points c g' (by euclid_finish)
  obtain ⟨AF, aAF, fAF⟩ := Space.line_from_points a f (by euclid_finish)
  obtain ⟨DG, dDG, gDG⟩ := Space.line_from_points d g (by euclid_finish)
  have nσ : ∀ (L M : Space.Line), L.inPlane σ₁ → M.inPlane σ₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hσ p (by euclid_finish) (by euclid_finish)
  have nπ : ∀ (L M : Space.Line), L.inPlane π₁ → M.inPlane π₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hπ p (by euclid_finish) (by euclid_finish)
  have nτ : ∀ (L M : Space.Line), L.inPlane τ₁ → M.inPlane τ₂ →
      ∀ p : Space.Point, p.onLine L → ¬ p.onLine M := fun L M hL hM p h₁ h₂ =>
    hτ p (by euclid_finish) (by euclid_finish)
  -- `o`, where the diagonals of `abf'f` cut, and `o'`, of `dcg'g`
  obtain ⟨o, ho₁, ho₂⟩ := cross_space a f' e f b f AB EF BF AE σ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAB, bAB, bBF, f'EF, fEF, fBF,
    nπ AB EF (by euclid_finish) (by euclid_finish), aAE, eAE,
    nτ AE BF (by euclid_finish) (by euclid_finish), fBF, hb₃⟩
  obtain ⟨o', ho₁', ho₂'⟩ := cross_space d g' h g c g DC HG CG DH σ₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, dDC, cDC, cCG, g'HG, gHG, gCG,
    nπ DC HG (by euclid_finish) (by euclid_finish), dDH, hDH,
    nτ DH CG (by euclid_finish) (by euclid_finish), gCG, hb₄⟩
  have oo' : o ≠ o' := fun h' => hσ o (by euclid_finish) (h' ▸ by euclid_finish)
  obtain ⟨OO, oOO, o'OO⟩ := Space.line_from_points o o' oo'
  have hOOτ : OO.inPlane τ₂ := by euclid_finish
  have hOOψ : OO.inPlane ψ₁ := by euclid_finish
  have nF'G'OO : ∀ p : Space.Point, p.onLine FG' → ¬ p.onLine OO := fun p h₁ h₂ =>
    nF'G'τ₂ p h₁ (by euclid_finish)
  have nF'G'FG : ∀ p : Space.Point, p.onLine FG' → ¬ p.onLine FG := fun p h₁ h₂ =>
    nF'G'τ₂ p h₁ (by euclid_finish)
  have nFGOO : ∀ p : Space.Point, p.onLine FG → ¬ p.onLine OO := fun p h₁ h₂ =>
    nF'G'FG p (on_line_of_planes p a FG' ψ₁ π₂ ⟨by euclid_finish, by euclid_finish, aψ,
      by assumption, by euclid_finish, by euclid_finish⟩) h₁
  -- where `o o'` cuts the diagonals `ag'`, `bg` of the faces through `af'`, `bf`
  obtain ⟨z₁, hz₁, hz₁'⟩ := cross_space g' a f' o o' o DG' AF' OO FG' ψ₁
    ⟨by euclid_finish,
    by euclid_finish, hOOψ, by euclid_finish, gDG', by euclid_finish, o'OO, aAF',
    by euclid_finish, oOO,
    fun p h₁ h₂ => nσ AF' DG' (by euclid_finish) (by euclid_finish) p h₂ h₁,
    gFG', fFG', nF'G'OO, oOO, rv ho₁⟩
  obtain ⟨z₂, hz₂, hz₂'⟩ := cross_space g b f o o' o CG BF OO FG τ₂ ⟨by euclid_finish,
    by euclid_finish, hOOτ, by euclid_finish, gCG, by euclid_finish, o'OO, bBF,
    by euclid_finish, oOO,
    fun p h₁ h₂ => nσ BF CG (by euclid_finish) (by euclid_finish) p h₂ h₁,
    gFG, fFG, nFGOO, oOO, rv ho₂⟩
  -- on the top face, where `eg'` cuts `e'h'` and `fg`
  have nF'G'EH' : ∀ p : Space.Point, p.onLine FG' → ¬ p.onLine EH' := fun p h₁ h₂ =>
    hτ' p (by euclid_finish) (by euclid_finish)
  have nHGEF : ∀ p : Space.Point, p.onLine HG → ¬ p.onLine EF := fun p h₁ h₂ =>
    nσ EF HG (by euclid_finish) (by euclid_finish) p h₂ h₁
  obtain ⟨zi, hzi, hzi'⟩ := cross_space g' e f' e' h' e' HG EF EH' FG' π₂
    ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, g'HG, h'HG, hEH', eEF, e'EF,
    eEH', nHGEF, gFG', fFG', nF'G'EH', eEH', rv hb₁⟩
  obtain ⟨zii, hzii, hzii'⟩ := cross_space g' e f' f g f HG EF FG FG' π₂
    ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, g'HG, gHG, gFG, eEF, fEF, fFG,
    nHGEF, gFG', fFG', nF'G'FG, fFG, rv hb₃⟩
  -- the centres of the parallelograms
  obtain ⟨k₁, hk₁, hk₁'⟩ := pgram_space a b d c AB DC AD BC π₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAB, bAB, dDC, cDC, aAD, dAD,
    bBC, cBC, by euclid_finish, nσ AB DC (by euclid_finish) (by euclid_finish),
    nτ AD BC (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₂, hk₂, hk₂'⟩ := pgram_space a f d g AF DG AD FG ψ₃ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, aAF, fAF, dDG, gDG, aAD, dAD,
    fFG, gFG, by euclid_finish, nσ AF DG (by euclid_finish) (by euclid_finish),
    nπ AD FG (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₃, hk₃, hk₃'⟩ := pgram_space f f' g g' EF HG FG FG' π₂ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, fEF, f'EF, gHG, g'HG, fFG, gFG,
    fFG', gFG', hff', nσ EF HG (by euclid_finish) (by euclid_finish),
    fun p h₁ h₂ => nF'G'FG p h₂ h₁⟩
  obtain ⟨k₄, hk₄, hk₄'⟩ := pgram_space b f' c g' BF' CG' BC FG' τ₄ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish, bBF', fBF', cCG',
      gCG', bBC, cBC,
    fFG', gFG', by euclid_finish, nσ BF' CG' (by euclid_finish) (by euclid_finish),
    nπ BC FG' (by euclid_finish) (by euclid_finish)⟩
  obtain ⟨k₅, hk₅, hk₅'⟩ := pgram_space f' o g' o' AF' DG' FG' OO ψ₁ ⟨by euclid_finish,
    by euclid_finish, by euclid_finish, hOOψ, fAF', by euclid_finish, gDG', by
      euclid_finish,
    fFG', gFG', oOO, o'OO, by euclid_finish, nσ AF' DG' (by euclid_finish)
      (by euclid_finish),
    nF'G'OO⟩
  obtain ⟨k₆, hk₆, hk₆'⟩ := pgram_space o f o' g BF CG OO FG τ₂ ⟨by euclid_finish,
    by euclid_finish, hOOτ, by euclid_finish, by euclid_finish, fBF, by
      euclid_finish, gCG,
    oOO, o'OO, fFG, gFG, by euclid_finish, nσ BF CG (by euclid_finish) (by euclid_finish),
    fun p h₁ h₂ => nFGOO p h₂ h₁⟩
  -- the prisms `aee'`-`dhh'`, `bff'`-`cgg'` are equal (Def. 11.10): their edges, from the
  -- faces, and on the top face `ee'`, `ff'`, `hh'`, `gg'` and `eh'`, `fg'` [Props. 1.29,
  -- 1.4]
  obtain ⟨e₀, oe⟩ := Space.pull_point e π₂ e₂
  obtain ⟨e₁, oe'⟩ := Space.pull_point e' π₂ e₂'
  obtain ⟨f₀, of⟩ := Space.pull_point f π₂ f₂
  obtain ⟨f₁, of'⟩ := Space.pull_point f' π₂ f₂'
  obtain ⟨h₀, oh⟩ := Space.pull_point h π₂ h₂
  obtain ⟨h₁, oh'⟩ := Space.pull_point h' π₂ h₂'
  obtain ⟨g₀, og⟩ := Space.pull_point g π₂ g₂
  obtain ⟨g₁, og'⟩ := Space.pull_point g' π₂ g₂'
  obtain ⟨EF₀, oEF⟩ := Space.pull_line EF π₂ (by euclid_finish)
  obtain ⟨HG₀, oHG⟩ := Space.pull_line HG π₂ (by euclid_finish)
  obtain ⟨EH₀, oEH⟩ := Space.pull_line EH' π₂ (by euclid_finish)
  obtain ⟨FG₀, oFG⟩ := Space.pull_line FG' π₂ (by euclid_finish)
  have := pull_parallel EF HG EF₀ HG₀ π₂ ⟨oEF, oHG,
    fun p h₁ h₂ => nσ EF HG (by euclid_finish) (by euclid_finish) p h₁ h₂⟩
  have := pull_parallel EH' FG' EH₀ FG₀ π₂ ⟨oEH, oFG,
    fun p h₁ h₂ => nF'G'EH' p h₂ h₁⟩
  have := Space.over_between' π₂ e₀ e₁ f₁ e e' f' ⟨oe, oe', of', hb₁⟩
  have := Space.over_between' π₂ e₀ f₀ f₁ e f f' ⟨oe, of, of', hb₃⟩
  have := Space.over_between' π₂ h₀ h₁ g₁ h h' g' ⟨oh, oh', og', hb₂⟩
  have := Space.over_between' π₂ h₀ g₀ g₁ h g g' ⟨oh, og, og', hb₄⟩
  have od := fun (x y : Point) (u v : Space.Point) (hx : π₂.over x u)
    (hy : π₂.over y v) =>
    Space.over_dist π₂ x y u v ⟨hx, hy⟩
  have lee : Space.dist e e' = Space.dist f f' := by
    have := between_if e₀ e₁ f₁ ‹_›
    have := between_if e₀ f₀ f₁ ‹_›
    rw [od e₀ e₁ e e' oe oe', od f₀ f₁ f f' of of']
    rw [od e₀ f₀ e f oe of] at l₁
    rw [od e₁ f₁ e' f' oe' of'] at l₃
    have := segment_symmetric e₀ f₁
    linarith
  have lhh : Space.dist h h' = Space.dist g g' := by
    have := between_if h₀ h₁ g₁ ‹_›
    have := between_if h₀ g₀ g₁ ‹_›
    rw [od h₀ h₁ h h' oh oh', od g₀ g₁ g g' og og']
    rw [od e₀ f₀ e f oe of, od h₀ g₀ h g oh og] at l₁₀
    rw [od e₁ f₁ e' f' oe' of', od h₁ g₁ h' g' oh' og'] at l₁₂
    rw [od e₀ f₀ e f oe of] at l₁
    rw [od e₁ f₁ e' f' oe' of'] at l₃
    linarith
  have leh : Space.dist e h' = Space.dist f g' := by
    have := shift_diag e₀ e₁ f₀ f₁ h₁ g₁ EF₀ HG₀ EH₀ FG₀ (by euclid_finish)
    euclid_finish
  have vc := Space.volume_congr
  have v₁ := vc b f f' g' a e e' h' ⟨by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have v₂ := vc b f g g' a e h h' ⟨by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have v₃ := vc b c g g' a d h h' ⟨by euclid_finish, by euclid_finish, by euclid_finish,
    by euclid_finish, by euclid_finish, by euclid_finish⟩
  have hc : size (prism b f f' c g g') = size (prism a e e' d h h') := by
    simp only [size_prism]
    linarith
  exact shear_volume a b c d e f g h e' f' g' h' o o' z₁ z₂ zi zii k₁ k₂ k₃ k₄ k₅ k₆
    ⟨hb₁, hb₂, rv hzi, rv hzi', hb₃, hb₄, rv hzii, rv hzii', ho₁, ho₂, ho₁', ho₂', rv hz₁,
      rv hz₁', rv hz₂, rv hz₂', hk₁, hk₁', hk₂, hk₂', hk₃, hk₃', hk₄, hk₄',
        hk₅, hk₅', hk₆,
      hk₆', hc⟩


/-- A point between `x`, `z` is nearer `x` than `z` is. -/
theorem len_lt : ∀ (x y z : Point), between x y z ∧ |(x─y)| = |(x─z)| → False := by
  euclid_intros
  have := between_if x y z ‹_›
  euclid_finish

/-- On a straight line, `ef` equal to `e'f'`: `f` between `e`, `f'` and `e` between `f`,
`e'` cannot both be. -/
theorem order_len : ∀ (e f e' f' : Point) (L : Line),
    e.onLine L ∧ f.onLine L ∧ e'.onLine L ∧ f'.onLine L ∧ between e f f' ∧
      between f e e' ∧
    |(e─f)| = |(e'─f')| → False := by
  euclid_intros
  have := between_if e f f' ‹_›
  have : between e' e f' := by euclid_finish
  have := between_if e' e f' ‹_›
  have : e ≠ e' := by euclid_finish
  have : f ≠ f' := by euclid_finish
  euclid_finish

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- Two parallelograms `abfe`, `abf'e'` on `ab`, with `ef`, `e'f'` on one straight line:
`e'f'` is `ef` moved on, or moved back, or the same [`proposition_35_order`]. -/
theorem shear_order : ∀ (a b e f e' f' : Point) (AB EF AE BF AE' BF' : Line),
    a.onLine AB ∧ b.onLine AB ∧ e.onLine EF ∧ f.onLine EF ∧ e'.onLine EF ∧ f'.onLine EF ∧
    a.onLine AE ∧ e.onLine AE ∧ b.onLine BF ∧ f.onLine BF ∧ a.onLine AE' ∧ e'.onLine AE' ∧
    b.onLine BF' ∧ f'.onLine BF' ∧ a ≠ b ∧ e ≠ f ∧ e' ≠ f' ∧ ¬ e.onLine AB ∧
    ¬ AB.intersectsLine EF ∧ ¬ AE.intersectsLine BF ∧ ¬ AE'.intersectsLine BF' ∧
    |(e─f)| = |(e'─f')| →
    (between e e' f' ∧ between e f f') ∨ (between e' e f ∧ between e' f' f) ∨
      (e = e' ∧ f = f') := by
  rintro a b e f e' f' AB EF AE BF AE' BF'
    ⟨ha, hb, he, hf, he', hf', ha₁, he₁, hb₁, hf₁, ha₂,
    he₂, hb₂, hf₂, hab, hef, hef', heAB, hABEF, hAEBF, hAEBF', hl⟩
  -- the sides of the parallelograms on the sides of each other [Prop. 1.30]
  have hd : e ≠ a ∧ e' ≠ a ∧ f ≠ b ∧ f' ≠ b ∧ ¬ EF.intersectsLine AB := by
    refine ⟨?_, ?_, ?_, ?_, fun h => hABEF (intersection_symm _ _ h)⟩ <;> euclid_finish
  obtain ⟨hea, hea', hfb, hfb', hEFAB⟩ := hd
  have s₁ : e.sameSide a BF := by euclid_finish
  have s₂ : e'.sameSide a BF' := by euclid_finish
  have s₃ : f.sameSide b AE := by euclid_finish
  have s₄ : f'.sameSide b AE' := by euclid_finish
  have o₁ := fun h => Elements.Book1.proposition_35_order e a b f e' f' EF AB BF BF'
    ⟨⟨he, hf, hef⟩, ⟨he', hf', hef'⟩, ⟨ha, hb, hab⟩, ⟨hf₁, hb₁, hfb⟩,
      ⟨hf₂, hb₂, hfb'⟩, hEFAB,
      s₁, s₂, h⟩
  have o₃ := fun h => Elements.Book1.proposition_35_order f b a e f' e' EF AB AE AE'
    ⟨⟨hf, he, hef.symm⟩, ⟨hf', he', hef'.symm⟩, ⟨hb, ha, hab.symm⟩, ⟨he₁, ha₁, hea⟩,
      ⟨he₂, ha₂, hea'⟩, hEFAB, s₃, s₄, h⟩
  have o₄ := fun h => Elements.Book1.proposition_35_order f' b a e' f e EF AB AE' AE
    ⟨⟨hf', he', hef'.symm⟩, ⟨hf, he, hef.symm⟩, ⟨hb, ha, hab.symm⟩, ⟨he₂, ha₂, hea'⟩,
      ⟨he₁, ha₁, hea⟩, hEFAB, s₄, s₃, h⟩
  by_cases h₁ : between e f f'
  · left
    have hee : e' ≠ e := by
      rintro rfl
      exact len_lt e' f f' ⟨h₁, hl⟩
    have : ¬ between f e e' := fun h => order_len e f e' f' EF
      ⟨he, hf, he', hf', h₁, h, hl⟩
    exact ⟨(between_symm _ _ _ (o₃ ⟨this, hee⟩)).1, h₁⟩
  · by_cases h₂ : f' = f
    · right; right
      refine ⟨?_, h₂.symm⟩
      by_contra hee
      subst h₂
      by_cases h₃ : between f' e e'
      · exact len_lt f' e e' ⟨h₃, by
          have := segment_symmetric e f'
          have := segment_symmetric e' f'
          linarith⟩
      · exact len_lt f' e' e ⟨o₃ ⟨h₃, Ne.symm hee⟩, by
          have := segment_symmetric e f'
          have := segment_symmetric e' f'
          linarith⟩
    · right; left
      have h₄ := o₁ ⟨h₁, h₂⟩
      have hee : e ≠ e' := by
        rintro rfl
        exact len_lt e f' f ⟨h₄, hl.symm⟩
      have : ¬ between f' e' e := fun h =>
        order_len e' f' e f EF ⟨he', hf', he, hf, h₄, h, hl.symm⟩
      exact ⟨(between_symm _ _ _ (o₄ ⟨this, hee⟩)).1, h₄⟩

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 16000000 in
/-- Parallelepipeds on the same base `abcd`, with the same height, and the ends of the
straight lines standing up on the same straight lines (`efgh`, `e'f'g'h'` in one plane
`π₂`, `ef`, `e'f'` on one straight line, and `hg`, `h'g'`: the planes `σ₁`, `σ₂` of the
faces through `ab`, `dc` common), are equal. Euclid: the prisms cut off at either end are
equal, and the rest is common: `shear`; when `e'f'` lies back from `ef`, the same with
the solids exchanged. -/
theorem proposition_29 : ∀ (a b c d e f g h e' f' g' h' : Space.Point)
    (π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ : Space.Plane),
    Parallelepiped a b c d e f g h π₁ π₂ σ₁ σ₂ τ₁ τ₂ ∧
    Parallelepiped a b c d e' f' g' h' π₁ π₂ σ₁ σ₂ τ₃ τ₄ →
    size (solid a b c d e f g h) = size (solid a b c d e' f' g' h') := by
  rintro a b c d e f g h e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ ⟨P, Q⟩
  obtain ⟨l₁, -⟩ := P.turn₁.face
  obtain ⟨l₂, -⟩ := Q.turn₁.face
  have P₀ := P
  have Q₀ := Q
  obtain ⟨hπ, hσ, hτ, a₁, b₁, c₁, d₁, e₂, f₂, g₂, h₂, aσ, bσ, fσ, eσ, dσ, cσ, gσ, hσ₂,
    aτ, dτ, hτ₁, eτ, bτ, cτ, gτ, fτ⟩ := P₀
  obtain ⟨-, -, hτ', -, -, -, -, e₂', f₂', g₂', h₂', -, -, fσ', eσ', -, -, gσ', hσ₂',
    aτ₃, dτ₃, hτ₃, eτ₃, bτ₄, cτ₄, gτ₄, fτ₄⟩ := Q₀
  have := hπ a a₁
  have := hπ b b₁
  have := hσ a aσ
  have := hτ a aτ
  have := hτ e eτ
  have := hτ' a aτ₃
  have := hτ' e' eτ₃
  obtain ⟨AB, aAB, bAB⟩ := Space.line_from_points a b (by euclid_finish)
  obtain ⟨EF, eEF, fEF⟩ := Space.line_from_points e f (by euclid_finish)
  obtain ⟨AE, aAE, eAE⟩ := Space.line_from_points a e (by euclid_finish)
  obtain ⟨BF, bBF, fBF⟩ := Space.line_from_points b f (by euclid_finish)
  obtain ⟨AE', aAE', eAE'⟩ := Space.line_from_points a e' (by euclid_finish)
  obtain ⟨BF', bBF', fBF'⟩ := Space.line_from_points b f' (by euclid_finish)
  have e'EF := on_line_of_planes e' a EF σ₁ π₂ ⟨by euclid_finish, by euclid_finish, aσ,
    by assumption, eσ', e₂'⟩
  have f'EF := on_line_of_planes f' a EF σ₁ π₂ ⟨by euclid_finish, by euclid_finish, aσ,
    by assumption, fσ', f₂'⟩
  -- in the plane of `abfe`, where `e'f'` falls [`shear_order`]
  obtain ⟨a₀, oa⟩ := Space.pull_point a σ₁ aσ
  obtain ⟨b₀, ob⟩ := Space.pull_point b σ₁ bσ
  obtain ⟨e₀, oe⟩ := Space.pull_point e σ₁ eσ
  obtain ⟨f₀, of⟩ := Space.pull_point f σ₁ fσ
  obtain ⟨e₁, oe'⟩ := Space.pull_point e' σ₁ eσ'
  obtain ⟨f₁, of'⟩ := Space.pull_point f' σ₁ fσ'
  obtain ⟨AB₀, oAB⟩ := Space.pull_line AB σ₁ (by euclid_finish)
  obtain ⟨EF₀, oEF⟩ := Space.pull_line EF σ₁ (by euclid_finish)
  obtain ⟨AE₀, oAE⟩ := Space.pull_line AE σ₁ (by euclid_finish)
  obtain ⟨BF₀, oBF⟩ := Space.pull_line BF σ₁ (by euclid_finish)
  obtain ⟨AE₁, oAE'⟩ := Space.pull_line AE' σ₁ (by euclid_finish)
  obtain ⟨BF₁, oBF'⟩ := Space.pull_line BF' σ₁ (by euclid_finish)
  have := pull_parallel AB EF AB₀ EF₀ σ₁ ⟨oAB, oEF,
    fun p h₁ h₂ => hπ p (by euclid_finish) (by euclid_finish)⟩
  have := pull_parallel AE BF AE₀ BF₀ σ₁ ⟨oAE, oBF,
    fun p h₁ h₂ => hτ p (by euclid_finish) (by euclid_finish)⟩
  have := pull_parallel AE' BF' AE₁ BF₁ σ₁ ⟨oAE', oBF',
    fun p h₁ h₂ => hτ' p (by euclid_finish) (by euclid_finish)⟩
  have hl : |(e₀─f₀)| = |(e₁─f₁)| := by
    rw [← Space.over_dist σ₁ e₀ f₀ e f ⟨oe, of⟩, ← Space.over_dist σ₁ e₁ f₁ e'
      f' ⟨oe', of'⟩]
    linarith
  rcases shear_order a₀ b₀ e₀ f₀ e₁ f₁ AB₀ EF₀ AE₀ BF₀ AE₁ BF₁ (by euclid_finish) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact shear a b c d e f g h e' f' g' h' π₁ π₂ σ₁ σ₂ τ₁ τ₂ τ₃ τ₄ ⟨P, Q,
      Space.over_between σ₁ _ _ _ _ _ _ ⟨oe, oe', of', h₁⟩,
      Space.over_between σ₁ _ _ _ _ _ _ ⟨oe, of, of', h₂⟩⟩
  · exact (shear a b c d e' f' g' h' e f g h π₁ π₂ σ₁ σ₂ τ₃ τ₄ τ₁ τ₂ ⟨Q, P,
      Space.over_between σ₁ _ _ _ _ _ _ ⟨oe', oe, of, h₁⟩,
      Space.over_between σ₁ _ _ _ _ _ _ ⟨oe', of', of, h₂⟩⟩).symm
  · -- the same ends: the same solid
    have he : e = e' := Space.over_unique σ₁ e₀ e e' ⟨oe, h₁ ▸ oe'⟩
    have hf : f = f' := Space.over_unique σ₁ f₀ f f' ⟨of, h₂ ▸ of'⟩
    subst he hf
    have := hπ d d₁
    have := hπ c c₁
    have := hσ b bσ
    have := hτ h hτ₁
    obtain ⟨AD, aAD, dAD⟩ := Space.line_from_points a d (by euclid_finish)
    obtain ⟨BC, bBC, cBC⟩ := Space.line_from_points b c (by euclid_finish)
    obtain ⟨HG, hHG, gHG⟩ := Space.line_from_points h g (by euclid_finish)
    have h₃ : τ₁ = τ₃ := Space.plane_unique a d e AD τ₁ τ₃ ⟨by euclid_finish, aAD, dAD,
      fun h' => hπ e (by euclid_finish) e₂, aτ, dτ, eτ, aτ₃, dτ₃, eτ₃⟩
    have h₄ : τ₂ = τ₄ := Space.plane_unique b c f BC τ₂ τ₄ ⟨by euclid_finish, bBC, cBC,
      fun h' => hπ f (by euclid_finish) f₂, bτ, cτ, fτ, bτ₄, cτ₄, fτ₄⟩
    subst h₃ h₄
    have h'HG := on_line_of_planes h' d HG σ₂ π₂ ⟨by euclid_finish, by euclid_finish, dσ,
      by assumption, hσ₂', h₂'⟩
    have g'HG := on_line_of_planes g' d HG σ₂ π₂ ⟨by euclid_finish, by euclid_finish, dσ,
      by assumption, gσ', g₂'⟩
    have hh : h = h' := by
      by_contra hne
      exact hτ g (by euclid_finish) gτ
    have hg : g = g' := by
      by_contra hne
      exact hτ h hτ₁ (by euclid_finish)
    rw [hh, hg]


end Elements.Book11
