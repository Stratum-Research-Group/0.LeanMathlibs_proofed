import Desingularization.SemistableReduction.SncBlowups.GaussExtensionValuation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

noncomputable def coeffPolynomial {σ : Type} (τ : K → MvPowerSeries σ K) (P : MvPolynomial (Fin s) K) (e : σ →₀ ℕ) :
    MvPolynomial (Fin s) K :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (coeff e (τ (P.coeff d)))

theorem coeffPolynomial_coeff {σ : Type} (τ : SeriesAlgHom k K σ) (P : MvPolynomial (Fin s) K) (e : σ →₀ ℕ) (d : Fin s →₀ ℕ) :
    (coeffPolynomial τ P e).coeff d = coeff e (τ (P.coeff d)) := by
  classical
  rw [coeffPolynomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero, map_zero]

theorem eval₂_mem_adjoin {R : Subalgebra k K} (i : K →ₐ[k] K') (v : Fin s → K') (P : MvPolynomial (Fin s) K)
    (hP : ∀ d, P.coeff d ∈ R) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v) := by
  rw [MvPolynomial.eval₂_eq]
  set B := Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v)
  have hR : ∀ x ∈ R, (i : K →+* K') x ∈ B := fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hv : ∀ a, v a ∈ B := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  exact Subalgebra.sum_mem B fun d _ => Subalgebra.mul_mem B (hR _ (hP d))
    (Subalgebra.prod_mem B fun a _ => Subalgebra.pow_mem B (hv a) _)

theorem coeff_eval₂_eq_eval₂_coeffPolynomial {σ : Type} {i : K →ₐ[k] K'} {v : Fin s → K'} (τ : SeriesAlgHom k K σ) (τ' : SeriesAlgHom k K' σ)
    (hE : ExtendsFixing i v τ τ') (P : MvPolynomial (Fin s) K) (e : σ →₀ ℕ) :
    coeff e (τ' (MvPolynomial.eval₂ (i : K →+* K') v P)) = MvPolynomial.eval₂ (i : K →+* K') v (coeffPolynomial τ P e) := by
  classical
  have hC : ∀ d : Fin s →₀ ℕ, τ' (∏ a ∈ d.support, v a ^ d a) = C (∏ a ∈ d.support, v a ^ d a) := by
    intro d
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, map_pow, hE.2]
  rw [MvPolynomial.eval₂_eq, map_sum, map_sum, coeffPolynomial, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, hC, MvPowerSeries.coeff_mul_C, MvPolynomial.eval₂_monomial]
  erw [hE.1]
  rfl

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
