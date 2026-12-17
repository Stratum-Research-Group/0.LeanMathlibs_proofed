import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinValuationBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

noncomputable def coeffTaylorPoly {s : ℕ} (q : K → MvPowerSeries σ K) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) :
    MvPolynomial (Fin s) K :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (coeff d (q (P.coeff m)))

theorem coeffTaylorPoly_coeff {s : ℕ} (q : SeriesAlgHom k K σ) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) (m : Fin s →₀ ℕ) :
    (coeffTaylorPoly q d P).coeff m = coeff d (q (P.coeff m)) := by
  classical
  unfold coeffTaylorPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero, map_zero]

theorem eval₂_coeffTaylorPoly {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (q : SeriesAlgHom k K σ) (d : σ →₀ ℕ) (P : MvPolynomial (Fin s) K) :
    MvPolynomial.eval₂ (i : K →+* K') v (coeffTaylorPoly q d P) =
      ∑ m ∈ P.support, i (coeff d (q (P.coeff m))) * ∏ j ∈ m.support, v j ^ m j := by
  unfold coeffTaylorPoly
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial]
  rfl

variable {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (b : Fin s) (q : SeriesAlgHom k K σ) (q' ψ : SeriesAlgHom k K' σ)

theorem coeff_apply_algHom_eq_pow_mul (hE : ExtendsFixing i v q q') (hψ : ∀ f, ψ f = rescaleSeries (fun _ => v b) q' f) (g : K) (d : σ →₀ ℕ) :
    coeff d (ψ (i g)) = v b ^ Finsupp.degree d * i (coeff d (q g)) := by
  rw [hψ]
  simp only [rescaleSeries, coeff_rescale, prod_const_pow_eq_pow_degree]
  rw [hE.1]

theorem apply_var_eq_C (hE : ExtendsFixing i v q q') (hψ : ∀ f, ψ f = rescaleSeries (fun _ => v b) q' f) (a : Fin s) :
    ψ (v a) = MvPowerSeries.C (v a) := by
  classical
  rw [hψ]
  ext d
  simp only [rescaleSeries, coeff_rescale, prod_const_pow_eq_pow_degree, hE.2 a, coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

theorem coeff_eval₂_eq_pow_mul_coeffTaylorPoly (hE : ExtendsFixing i v q q') (hψ : ∀ f, ψ f = rescaleSeries (fun _ => v b) q' f) (P : MvPolynomial (Fin s) K)
    (d : σ →₀ ℕ) : coeff d (ψ (MvPolynomial.eval₂ (i : K →+* K') v P)) =
      v b ^ Finsupp.degree d * MvPolynomial.eval₂ (i : K →+* K') v (coeffTaylorPoly q d P) := by
  rw [MvPolynomial.eval₂_eq, eval₂_coeffTaylorPoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, apply_var_eq_C i v b q q' ψ hE hψ]
  have e : ∏ x ∈ m.support, (MvPowerSeries.C (v x) : MvPowerSeries σ K') ^ m x =
      MvPowerSeries.C (∏ x ∈ m.support, v x ^ m x) := by
    rw [map_prod]
    simp [map_pow]
  rw [e, coeff_mul_C]
  show coeff d (ψ (i (P.coeff m))) * _ = _
  rw [coeff_apply_algHom_eq_pow_mul i v b q q' ψ hE hψ]
  ring

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
