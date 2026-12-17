import Desingularization.SemistableReduction.PolydiscInvariance.AlgebraicityOfBoundedSeries
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem trdeg_boundedFractionField_finite (hR : η.R = ⊤) [Finite σ] [Algebra.EssFiniteType k K] :
    Algebra.trdeg k (BoundedFractionField η σ) < Cardinal.aleph0 := by
  let _ : Algebra (PolynomialFractionField K σ) (BoundedFractionField η σ) := (fractionFieldMap (σ := σ) hR).toRingHom.toAlgebra
  have : IsScalarTower k (PolynomialFractionField K σ) (BoundedFractionField η σ) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra]; exact ((fractionFieldMap (σ := σ) hR).commutes c).symm
  have hψ : ∀ p : MvPolynomial σ K,
      algebraMap (PolynomialFractionField K σ) (BoundedFractionField η σ) (algebraMap _ (PolynomialFractionField K σ) p) = polynomialToFractionField hR p :=
    fun p => fractionFieldMap_algebraMap hR p
  have := isAlgebraic_boundedFractionField hR hψ
  have : FinTrdeg K (PolynomialFractionField K σ) := inferInstance
  have : FinTrdeg k (PolynomialFractionField K σ) := FinTrdeg.trans k K (PolynomialFractionField K σ)
  have : FinTrdeg (PolynomialFractionField K σ) (BoundedFractionField η σ) :=
    FinTrdeg.of_trdeg (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
  have : FinTrdeg k (BoundedFractionField η σ) := FinTrdeg.trans k (PolynomialFractionField K σ) (BoundedFractionField η σ)
  exact trdeg_lt_aleph0 k (BoundedFractionField η σ)

theorem nonZeroDivisors_le_primeCompl_supp_gaussValuation (hG : WeightedBoundProperties k) (hR : η.R = ⊤) [Finite σ] :
    nonZeroDivisors (boundedAlgebraicSeriesAlgebra η σ) ≤ (gaussValuation hG hR (boundedAlgebraicSeriesAlgebra η σ) (boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra hG hR)).supp.primeCompl := by
  intro x hx hsupp
  exact nonZeroDivisors.ne_zero hx (eq_zero_of_gaussValuation_eq_zero hG hR _ _ ((Valuation.mem_supp_iff _ _).1 hsupp))

noncomputable def gaussValuationFractionField (hG : WeightedBoundProperties k) (hR : η.R = ⊤) [Finite σ] : Valuation (BoundedFractionField η σ) ℝ≥0 :=
  (gaussValuation hG hR (boundedAlgebraicSeriesAlgebra η σ) (boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra hG hR)).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_gaussValuation hG hR) (BoundedFractionField η σ)

theorem gaussValuationFractionField_algebraMap (hG : WeightedBoundProperties k) (hR : η.R = ⊤) [Finite σ] (x : boundedAlgebraicSeriesAlgebra η σ) :
    (gaussValuationFractionField hG hR (algebraMap _ (BoundedFractionField η σ) x) : ℝ) = gaussNorm η x.1 := by
  rw [gaussValuationFractionField, Valuation.extendToLocalization_apply_map_apply]; rfl

theorem toFun_algebraMap_base_eq_one (hR : η.R = ⊤) (c : k) (hc : c ≠ 0) : η.v (algebraMap k K c) = 1 := by
  have h1 := η.triv c
  have h2 := η.triv c⁻¹
  have hm := η.mul (algebraMap k K c) (mem_ring_of_ring_eq_top hR _) (algebraMap k K c⁻¹) (mem_ring_of_ring_eq_top hR _)
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, η.one] at hm
  nlinarith [η.nonneg (algebraMap k K c), η.nonneg (algebraMap k K c⁻¹)]

theorem gaussValuationFractionField_algebraMap_base_eq_one (hG : WeightedBoundProperties k) (hR : η.R = ⊤) [Finite σ] (c : k) (hc : c ≠ 0) :
    gaussValuationFractionField hG hR (algebraMap k (BoundedFractionField η σ) c) = 1 := by
  apply NNReal.eq
  rw [IsScalarTower.algebraMap_apply k (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ), gaussValuationFractionField_algebraMap]
  change gaussNorm η (algebraMap k (MvPowerSeries σ K) c) = 1
  rw [MvPowerSeries.algebraMap_apply, gaussNorm_C, toFun_algebraMap_base_eq_one hR c hc]

end Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
