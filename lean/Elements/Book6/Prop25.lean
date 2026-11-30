import SystemE
import Elements.Book1.Prop14
import Elements.Book1.Prop30
import Elements.Book1.Prop44
import Elements.Book6.Prop01
import Elements.Book6.Prop13
import Elements.Book6.Prop18
import Elements.Book6.Prop19
import Elements.Book6.Prop20
import Elements.Book6.Prop21
import Elements.Book4.Lemmas

namespace Elements.Book6

open Elements.Book5 Magnitude

/--
Prop. 1.45 applied to a given straight line `lc`, as Prop. 6.25 uses it: a parallelogram
`l l₂ c m₂` on `lc`, away from `x`, with the angle at `c` equal to `e₁e₂e₃`, equal to the
quadrilateral of the triangles `d₁d₂d₄`, `d₄d₂d₃`. Book 1's proof, its first parallelogram
applied to `lc` [Prop. 1.44].
-/
theorem proposition_25_apply : ∀ (c l x d₁ d₂ d₃ d₄ e₁ e₂ e₃ : Point)
    (CL D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ E₁₂ E₂₃ : Line),
  distinctPointsOnLine c l CL ∧ ¬(x.onLine CL) ∧ formTriangle d₁ d₂ d₄ D₁₂ D₂₄ D₄₁ ∧
  formTriangle d₄ d₂ d₃ D₂₄ D₂₃ D₃₄ ∧ formRectilinearAngle e₁ e₂ e₃ E₁₂ E₂₃ ∧
  ∠ e₁:e₂:e₃ > 0 ∧ ∠ e₁:e₂:e₃ < ∟ + ∟ →
  ∃ (l₂ m₂ : Point) (LL CM LM : Line), m₂.opposingSides x CL ∧
  formParallelogram l l₂ c m₂ LL CM CL LM ∧ ∠ l:c:m₂ = ∠ e₁:e₂:e₃ ∧
  ▱ l:l₂:c:m₂ = Triangle.area △d₁:d₂:d₄ + Triangle.area △d₄:d₂:d₃ :=
by
  euclid_intros
  euclid_apply (Elements.Book1.proposition_44' l c d₁ d₂ d₄ e₁ e₂ e₃ x CL D₁₂ D₂₄ D₄₁ E₁₂
    E₂₃) as (m₁, l₁, CM, LL, ML)
  euclid_apply (Elements.Book1.proposition_44' l₁ m₁ d₄ d₂ d₃ e₁ e₂ e₃ c ML D₂₄ D₂₃ D₃₄
    E₁₂ E₂₃) as (m₂, l₂, HM, G, LM)
  euclid_apply (Elements.Book1.proposition_29_interior l l₁ c m₁ CL ML CM)
  euclid_apply (Elements.Book1.proposition_14 l₁ m₁ c m₂ ML CM HM)
  euclid_apply (Elements.Book1.proposition_30 CL LM ML)
  use l₂, m₂, LL, CM, LM
  euclid_finish

/--
The second parallelogram of Prop. 6.25. `BE` (`mbcl`) is applied to `bc`; `CM`
(`l l₂ c f`) is applied to `CE` (`cl`) equal to `D`, in the angle `FCE` equal to `CBL`
[Prop. 1.45]. `BC` is straight-on to `CF`, and `LE` to `EM` [Prop. 1.14];
`BC : CF :: BE : EF` [Prop. 6.1], and `xy` is the mean proportional to `BC`, `CF`
[Prop. 6.13].
-/
theorem proposition_25_figure : ∀ (b c l m d₁ d₂ d₃ d₄ : Point)
    (BC BM CL ML D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ : Line),
  formParallelogram m l b c ML BC BM CL ∧ formTriangle d₁ d₂ d₄ D₁₂ D₂₄ D₄₁ ∧
  formTriangle d₄ d₂ d₃ D₂₄ D₂₃ D₃₄ →
  ∃ (f l₂ x y : Point), x ≠ y ∧ (b─c) ∶ (x─y) ∷ (x─y) ∶ (c─f) ∧
  (b─c) ∶ (c─f) ∷ □m:b:c:l ∶ □l₂:l:c:f ∧
  size (□l₂:l:c:f) = Triangle.area △d₁:d₂:d₄ + Triangle.area △d₄:d₂:d₃ :=
by
  euclid_intros
  have := angle_pos_of_not_on_line b c m BC (by euclid_finish)
  euclid_apply (Elements.Book4.angle_lt_flat m b c BC)
  euclid_apply (proposition_25_apply c l b d₁ d₂ d₃ d₄ c b m CL D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ BC BM)
    as (l₂, f, LL, CF, LM)
  euclid_apply (Elements.Book1.proposition_29_interior m l b c BM CL BC)
  euclid_apply (Elements.Book1.proposition_14 l c b f CL BC CF)
  have h₁ := proposition_1' l b c f m l₂ ML BC BM CL LM (by euclid_finish)
  euclid_apply (parallelogram_area l l₂ c f ML BC CL LM)
  obtain ⟨x, y, h₂⟩ := proposition_13 b c c f (by euclid_finish)
  refine ⟨f, l₂, x, y, size_segment_pos.mp h₂.2.1, h₂, h₁, ?_⟩
  rw [size_quadrilateral]
  area_linarith

/--
To construct a figure similar to a given one, the triangle `abc`, and equal to another,
`D`, the quadrilateral of the triangles `d₁d₂d₄`, `d₄d₂d₃` (as Prop. 1.45 takes it).
-/
theorem proposition_25 : ∀ (a b c d₁ d₂ d₃ d₄ : Point)
    (AB BC CA D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ : Line),
  formTriangle a b c AB BC CA ∧ formTriangle d₁ d₂ d₄ D₁₂ D₂₄ D₄₁ ∧
  formTriangle d₄ d₂ d₃ D₂₄ D₂₃ D₃₄ ∧ d₁.opposingSides d₃ D₂₄ →
  ∃ (k x y : Point) (XY YK KX : Line), formTriangle x y k XY YK KX ∧
  similarTriangles a b c k x y ∧
  Triangle.area △k:x:y = Triangle.area △d₁:d₂:d₄ + Triangle.area △d₄:d₂:d₃ :=
by
  euclid_intros
  -- the parallelogram `BE` (`bmcl`) applied to `BC` equal to `ABC` [Prop. 1.44], and
  -- `CM` applied to `CE` equal to `D`
  have := angle_pos_of_not_on_line b c a BC (by euclid_finish)
  euclid_apply (Elements.Book4.angle_lt_flat a b c BC)
  euclid_apply (Elements.Book1.proposition_44' c b a b c a b c a BC AB BC CA AB BC)
    as (m, l, BM, CL, ML)
  obtain ⟨f, l₂, x, y, hxy, h₂, h₁, hD⟩ := proposition_25_figure b c l m d₁ d₂ d₃ d₄ BC BM
    CL ML D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ (by euclid_finish)
  -- on the mean proportional `GH`, `KGH` similar and similarly laid down to `ABC`
  -- [Prop. 6.18]
  euclid_apply (line_from_points x y) as XY
  obtain ⟨k, YK, KX, hk, s₁⟩ := proposition_18_triangle x y b c a XY BC CA AB
    (by euclid_finish)
  have s₃ := similarTriangles_rot (similarTriangles_rot s₁)
  -- `BC : CF :: ABC : KGH` [Prop. 6.19 corollary], so `ABC : KGH :: BE : EF`
  -- [Prop. 5.11], and alternately `ABC : BE :: KGH : EF` [Prop. 5.16]
  have h₃ := proposition_19_corollary a b c k x y c f AB BC CA KX XY YK
    ⟨by euclid_finish, by euclid_finish, s₃, h₂⟩
  -- `ABC` is equal to `BE`, so `KGH` is equal to `EF` [Def. 5.5], which is equal to `D`
  have e := (h₃.symm.trans h₁).alt.eq_of_eq (by
    rw [size_quadrilateral, size_triangle]
    area_linarith)
  exact ⟨k, x, y, XY, YK, KX, by euclid_finish, s₃, e.trans hD⟩

/--
Prop. 6.25 for a quadrilateral `abcd` as the figure to be similar to: the same
construction, with Prop. 6.18 for quadrilaterals and the squared ratio of Prop. 6.20's
corollary. The constructed `pqrs` corresponds to `abcd`.
-/
theorem proposition_25' : ∀ (a b c d d₁ d₂ d₃ d₄ : Point)
    (AB BC CD DA D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ : Line),
  quadrilateral a b c d AB BC CD DA ∧ formTriangle d₁ d₂ d₄ D₁₂ D₂₄ D₄₁ ∧
  formTriangle d₄ d₂ d₃ D₂₄ D₂₃ D₃₄ ∧ d₁.opposingSides d₃ D₂₄ →
  ∃ (p q r s : Point) (PQ QR RS SP : Line), quadrilateral p q r s PQ QR RS SP ∧
  similarQuadrilaterals a b c d p q r s ∧
  Triangle.area △p:q:r + Triangle.area △p:r:s =
    Triangle.area △d₁:d₂:d₄ + Triangle.area △d₄:d₂:d₃ :=
by
  euclid_intros
  euclid_apply (line_from_points a c) as AC
  -- the parallelogram `BE` (`cl b m`) applied to `BC` equal to `ABCD` [Prop. 1.45], and
  -- `CM` applied to `CE` equal to `D`
  have := angle_pos_of_not_on_line b c a BC (by euclid_finish)
  euclid_apply (Elements.Book4.angle_lt_flat a b c BC)
  euclid_apply (proposition_25_apply b c d b a d c a b c BC AB AC BC DA CD AB BC)
    as (l, m, CL, BM, ML)
  obtain ⟨f, l₂, x, y, hxy, h₂, h₁, hD⟩ := proposition_25_figure b c l m d₁ d₂ d₃ d₄ BC BM
    CL ML D₁₂ D₂₄ D₄₁ D₂₃ D₃₄ (by euclid_finish)
  -- on the mean proportional `XY`, `XYHG` similar and similarly laid down to `BCDA`
  -- [Prop. 6.18]
  euclid_apply (line_from_points x y) as XY
  obtain ⟨g, h, YH, HG, GX, hq, s₁⟩ := proposition_18 x y b c d a XY BC CD DA AB
    (by euclid_finish)
  -- `BC : CF :: ABCD : GXYH` [Prop. 6.20 corollary]
  obtain ⟨-, -, -, -, q⟩ := proposition_20_corollary b c d a x y h g BC CD DA AB XY YH HG
    GX ⟨by euclid_finish, hq, s₁⟩
  -- so `ABCD : GXYH :: BE : EF`, and alternately `ABCD : BE :: GXYH : EF` [Props. 5.11,
  -- 5.16]; `ABCD` is equal to `BE`, so `GXYH` to `EF`, that is, to `D` [Def. 5.5]
  have e := ((q.third h₂).symm.trans h₁).alt.eq_of_eq (by
    rw [size_quadrilateral, size_quadrilateral]
    area_linarith)
  simp only [size_quadrilateral] at e hD
  refine ⟨g, x, y, h, GX, XY, YH, HG, by euclid_finish, similarQuadrilaterals_rot' s₁, ?_⟩
  area_linarith

end Elements.Book6
