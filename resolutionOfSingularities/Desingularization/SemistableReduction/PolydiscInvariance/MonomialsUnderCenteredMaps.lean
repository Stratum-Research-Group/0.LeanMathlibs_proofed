import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensionUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_logCoordinateSystem_ring_of_hasCenter (hB : SubalgebraSpectrumProperties k) {R A : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A) {i : K →ₐ[k] K'} {η₁ : Desingularization.LogRegularModels.SeminormPoint k K}
    {η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C0 : LogCoordinateSystem η₁') (hcen : η₁.HasCenter R) (hres : ∀ f, η₁'.v (i f) = η₁.v f)
    (hA : ∀ a ∈ A, i a ∈ C0.R) : ∀ f ∈ R, i f ∈ C0.R := by
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 f hf
  have h1 : η₁'.v (i b) = 1 := by
    rw [hres]
    exact ExtendedPresentation.toFun_eq_one_of_isUnitIn hcen hbu
  have hu := ExtendedPresentation.isUnitIn_of_toFun_eq_one C0.cen (hA b hb) h1
  rw [map_div₀, div_eq_mul_inv]
  exact C0.R.mul_mem (hA a ha) hu.2.2

theorem isMonomial_map_of_mem_monomials (hR : RegularChartLogCoordCorrespondence k) {R : Subalgebra k K} {p a : K} (ha : a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R) {i : K →ₐ[k] K'}
    {w : Desingularization.LogRegularModels.SeminormPoint k K'} (C0 : LogCoordinateSystem w) (hiR : ∀ f ∈ R, i f ∈ C0.R) (hp : C0.IsMonomial (i p)) (hpR : p ∈ R) : C0.IsMonomial (i a) := by
  obtain ⟨haR, ha0, hsub⟩ := ha
  obtain ⟨-, n, hn⟩ := hsub (Submodule.subset_span rfl : p ∈ principalIdeal p R)
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.1 hn
  refine isMonomial_of_pow_eq_mul hR C0 (f := i p) (r := i r) (n := n) hp (hiR p hpR) (hiR a haR)
    ((map_ne_zero_iff _ i.toRingHom.injective).2 ha0) (hiR r hr) ?_
  rw [← map_pow, he, map_mul]

theorem isMonomial_of_forall_eq_monomial_ratio_mul_prod (hR : RegularChartLogCoordCorrespondence k) {R : Subalgebra k K} {p : K} {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} {E : Set K'}
    (hEform : ∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    {w : Desingularization.LogRegularModels.SeminormPoint k K'} (C0 : LogCoordinateSystem w) (hiR : ∀ f ∈ R, i f ∈ C0.R) (hp : C0.IsMonomial (i p)) (hpR : p ∈ R)
    (hv : ∀ b, C0.IsMonomial (v b)) : ∀ e ∈ E, C0.IsMonomial e := by
  intro e he
  obtain ⟨a, ha, b, hb, n, rfl⟩ := hEform e he
  exact MonomialLocalization.isMonomial_mul hR C0 (MonomialLocalization.isMonomial_div hR C0 (isMonomial_map_of_mem_monomials hR ha C0 hiR hp hpR)
    (isMonomial_map_of_mem_monomials hR hb C0 hiR hp hpR)) (MonomialLocalization.isMonomial_prod_zpow hR C0 _ _ _ fun t _ => hv t)

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
