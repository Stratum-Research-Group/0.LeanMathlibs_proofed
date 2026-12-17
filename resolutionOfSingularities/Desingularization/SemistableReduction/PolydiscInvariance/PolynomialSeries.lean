import Desingularization.SemistableReduction.PolydiscInvariance.ScaledExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem map_mem_mvPowerSeriesCoeffIn (i : K →ₐ[k] K') {M : Subalgebra k K} {F : MvPowerSeries σ K} (hF : F ∈ mvPowerSeriesCoeffIn M σ) :
    MvPowerSeries.map (i : K →+* K') F ∈ mvPowerSeriesCoeffIn (M.map i) σ := fun d => by
  rw [MvPowerSeries.coeff_map]; exact ⟨_, hF d, rfl⟩

theorem map_mem_nonconstCoeffMulSubalgebra (i : K →ₐ[k] K') {M : Subalgebra k K} {c : K} {F : MvPowerSeries σ K} (hF : F ∈ nonconstCoeffMulSubalgebra M c σ) :
    MvPowerSeries.map (i : K →+* K') F ∈ nonconstCoeffMulSubalgebra (M.map i) (i c) σ := by
  refine ⟨map_mem_mvPowerSeriesCoeffIn i hF.1, fun d hd => ?_⟩
  obtain ⟨m, hm, hme⟩ := hF.2 d hd
  rw [MvPowerSeries.coeff_map, hme]
  exact ⟨i m, ⟨m, hm, rfl⟩, by simp⟩

theorem nonconstCoeffMulSubalgebra_mono {M M' : Subalgebra k K'} (h : M ≤ M') {c : K'} : nonconstCoeffMulSubalgebra M c σ ≤ nonconstCoeffMulSubalgebra M' c σ :=
  fun _ hF => ⟨fun d => h (hF.1 d), fun d hd => by
    obtain ⟨m, hm, hme⟩ := hF.2 d hd; exact ⟨m, h hm, hme⟩⟩

theorem rescale_mem_nonconstCoeffMulSubalgebra_of_mem {M : Subalgebra k K'} {F : MvPowerSeries σ K'} (hF : F ∈ mvPowerSeriesCoeffIn M σ) {t : K'} (ht : t ∈ M) :
    rescale (fun _ => t) F ∈ nonconstCoeffMulSubalgebra M t σ := by
  have h1 : F ∈ nonconstCoeffMulSubalgebra M 1 σ := ⟨hF, fun d _ => ⟨_, hF d, by ring⟩⟩
  have := rescale_mem_nonconstCoeffMulSubalgebra_mul ht h1
  rwa [one_mul] at this

def polynomialSeries (K' : Type u) [Field K'] [Algebra k K'] (σ : Type) : Subalgebra k (MvPowerSeries σ K') where
  carrier := {F | ∃ p : MvPolynomial σ K', (p : MvPowerSeries σ K') = F}
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩; exact ⟨p * r, MvPolynomial.coe_mul _ _⟩
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩; exact ⟨p + r, MvPolynomial.coe_add _ _⟩
  algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k K' c), by
    rw [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]⟩

theorem polynomialSubalgebra_le_polynomialSeries (S : Subalgebra k K') : polynomialSubalgebra S σ ≤ polynomialSeries (k := k) K' σ := by
  apply Algebra.adjoin_le
  rintro _ (⟨s, -, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨MvPolynomial.C s, MvPolynomial.coe_C _⟩
  · exact ⟨MvPolynomial.X j, MvPolynomial.coe_X _⟩

theorem C_mem_polynomialSubalgebra {S : Subalgebra k K'} {s : K'} (hs : s ∈ S) : (C s : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)

theorem X_mem_polynomialSubalgebra (S : Subalgebra k K') (j : σ) : (X j : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem mem_polynomialSubalgebra_of_coeff_mem {S : Subalgebra k K'} {F : MvPowerSeries σ K'} (hP : F ∈ polynomialSeries (k := k) K' σ)
    (hS : ∀ d, coeff d F ∈ S) : F ∈ polynomialSubalgebra S σ := by
  classical
  obtain ⟨p, rfl⟩ := hP
  rw [p.as_sum]
  rw [show ((∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) : MvPolynomial σ K') : MvPowerSeries σ K') =
      ∑ d ∈ p.support, ((MvPolynomial.monomial d (p.coeff d) : MvPolynomial σ K') : MvPowerSeries σ K') from
    map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := K')) _ _]
  apply Subalgebra.sum_mem
  intro d _
  rw [MvPolynomial.coe_monomial, MvPowerSeries.monomial_eq']
  apply Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra ?_)
  · exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (X_mem_polynomialSubalgebra S j) _
  · have := hS d
    rwa [MvPolynomial.coeff_coe] at this

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
