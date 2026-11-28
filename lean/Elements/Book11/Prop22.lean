import Elements.Book11.Prop21

set_option systemE.smt false

namespace Elements.Book11

set_option systemE.saturateBudget 100000 in
set_option maxHeartbeats 8000000 in
/-- The argument of 11.22 for one pair: if the angles `abc`, `ghk` together exceed `def`,
the straight lines being equal, then `ac`, `gk` together exceed `df`. -/
theorem proposition_22_lemma : ∀ (a b c d e f g h k : Point) (AB BC DE EF GH HK : Line),
    formRectilinearAngle a b c AB BC ∧ formRectilinearAngle d e f DE EF ∧
    formRectilinearAngle g h k GH HK ∧ ¬ c.onLine AB ∧ ¬ f.onLine DE ∧ ¬ k.onLine GH ∧
    |(b─a)| = |(b─c)| ∧ |(e─d)| = |(b─a)| ∧ |(e─f)| = |(b─a)| ∧ |(h─g)| = |(b─a)| ∧
    |(h─k)| = |(b─a)| ∧ ∠ a:b:c + ∠ g:h:k > ∠ d:e:f → |(a─c)| + |(g─k)| > |(d─f)| := by
  euclid_intros
  euclid_apply line_from_points d f as DF
  euclid_apply Elements.Book1.proposition_20 e d f DE DF EF
  by_cases hs : ∠ a:b:c + ∠ g:h:k < ∟ + ∟
  · -- the angle `khl` equal to `abc`, on the other side of `hk` from `g` [Prop. 1.23],
    -- and `hl` equal to `ab`
    euclid_apply exists_point_opposite HK g as x
    obtain ⟨y, hy, hyx | hyx, hyang⟩ :=
      Elements.Book1.proposition_23' h k b a c x HK AB BC (by euclid_finish)
    · exfalso
      euclid_apply line_from_points y h as YH
      exact Elements.Book1.not_on_line_of_angle y h k YH HK
        ⟨by euclid_finish, by euclid_finish, by euclid_finish⟩ hyx
    euclid_apply line_from_points h y as HY
    euclid_apply Elements.Book6.lay_on_ray h y b a HY as l
    -- `kl` equal to `ac` [Prop. 1.4]
    euclid_apply line_from_points k l as KL
    euclid_apply line_from_points a c as AC
    euclid_apply Elements.Book1.proposition_4 h k l b a c HK KL HY AB AC BC
    -- the angle `ghl` is `ghk`, `khl` together, greater than `def`: `gl` greater than
    -- `df` [Prop. 1.24]
    euclid_apply Elements.Book6.inside_of_sum g k h l GH HK HY
    euclid_apply line_from_points g l as GL
    euclid_apply Elements.Book1.proposition_24 h g l e d f GH GL HY DE DF EF
    -- `gk`, `kl` together exceed `gl` [Prop. 1.20]
    euclid_apply line_from_points g k as GK
    by_cases hk : k.onLine GL
    · euclid_finish
    euclid_apply Elements.Book1.proposition_20 k g l GK GL KL
    euclid_finish
  · -- otherwise, `hl` on `gh` produced equal to `hk`: the angle `khl` is not greater
    -- than `abc` [Prop. 1.13], so `kl` not greater than `ac` [Props. 1.4, 1.24], and
    -- `gk`, `kl` together exceed `gl`, twice `ab`, which exceeds `df` [Prop. 1.20].
    -- Missed by Euclid.
    euclid_apply Elements.Book6.lay_beyond g h b a GH as l
    euclid_apply Elements.Book1.proposition_13 k h l g HK GH
    euclid_apply line_from_points k l as KL
    euclid_apply line_from_points a c as AC
    euclid_apply line_from_points g k as GK
    euclid_apply Elements.Book1.proposition_20 k g l GK GH KL
    by_cases he : ∠ k:h:l = ∠ a:b:c
    · euclid_apply Elements.Book1.proposition_4 h k l b a c HK KL GH AB AC BC
      euclid_finish
    · euclid_apply Elements.Book1.proposition_24 b a c h k l AB AC BC HK KL GH
      euclid_finish

/-- If three plane angles `abc`, `def`, `ghk`, any two greater than the third, are
contained by equal straight lines, a triangle can be made of `ac`, `df`, `gk`: any two
of them exceed the third [Prop. 1.22]. -/
theorem proposition_22 : ∀ (a b c d e f g h k : Point) (AB BC DE EF GH HK : Line),
    formRectilinearAngle a b c AB BC ∧ formRectilinearAngle d e f DE EF ∧
    formRectilinearAngle g h k GH HK ∧ ¬ c.onLine AB ∧ ¬ f.onLine DE ∧ ¬ k.onLine GH ∧
    |(b─a)| = |(b─c)| ∧ |(e─d)| = |(b─a)| ∧ |(e─f)| = |(b─a)| ∧ |(h─g)| = |(b─a)| ∧
    |(h─k)| = |(b─a)| ∧ ∠ a:b:c + ∠ d:e:f > ∠ g:h:k ∧ ∠ d:e:f + ∠ g:h:k > ∠ a:b:c ∧
    ∠ g:h:k + ∠ a:b:c > ∠ d:e:f →
    |(a─c)| + |(d─f)| > |(g─k)| ∧ |(d─f)| + |(g─k)| > |(a─c)| ∧
    |(g─k)| + |(a─c)| > |(d─f)| := by
  euclid_intros
  euclid_apply proposition_22_lemma a b c g h k d e f AB BC GH HK DE EF
  euclid_apply proposition_22_lemma d e f a b c g h k DE EF AB BC GH HK
  euclid_apply proposition_22_lemma a b c d e f g h k AB BC DE EF GH HK
  euclid_finish

end Elements.Book11
