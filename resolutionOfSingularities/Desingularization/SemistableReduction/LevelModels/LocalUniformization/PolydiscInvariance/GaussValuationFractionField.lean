import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedSeriesAlgebraic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type} {η : SeminormPoint vk K}

theorem trdeg_fractionFieldBoundedSeries_lt_alephZero (hR : η.R = ⊤) [Finite σ] [Algebra.EssFiniteType k K] :
    Algebra.trdeg k (FractionFieldBoundedSeries η σ) < Cardinal.aleph0 := by
  let _ : Algebra (FractionFieldMvPolynomial K σ) (FractionFieldBoundedSeries η σ) := (liftFractionField (σ := σ) hR).toRingHom.toAlgebra
  have : IsScalarTower k (FractionFieldMvPolynomial K σ) (FractionFieldBoundedSeries η σ) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra]; exact ((liftFractionField (σ := σ) hR).commutes c).symm
  have hψ : ∀ p : MvPolynomial σ K, algebraMap (FractionFieldMvPolynomial K σ) (FractionFieldBoundedSeries η σ) (algebraMap _ (FractionFieldMvPolynomial K σ) p) = coeFractionFieldAlgHom hR p :=
    fun p => liftFractionField_algebraMap hR p
  have := isAlgebraic_fractionFieldBoundedSeries hR hψ
  have : FinTrdeg K (FractionFieldMvPolynomial K σ) := inferInstance
  have : FinTrdeg k (FractionFieldMvPolynomial K σ) := FinTrdeg.trans k K (FractionFieldMvPolynomial K σ)
  have : FinTrdeg (FractionFieldMvPolynomial K σ) (FractionFieldBoundedSeries η σ) := FinTrdeg.of_trdeg (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
  have : FinTrdeg k (FractionFieldBoundedSeries η σ) := FinTrdeg.trans k (FractionFieldMvPolynomial K σ) (FractionFieldBoundedSeries η σ)
  exact trdeg_lt_aleph0 k (FractionFieldBoundedSeries η σ)

noncomputable def gaussValuationBounded (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] : Valuation (boundedAlgebraicSeriesAlgebra η σ) ℝ≥0 :=
  gaussValuation hG hR ((boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer) (boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra hG hR)

theorem nonZeroDivisors_le_primeCompl_supp_gaussValuationBounded (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] :
    nonZeroDivisors (boundedAlgebraicSeriesAlgebra η σ) ≤ (gaussValuationBounded (σ := σ) hG hR).supp.primeCompl := by
  intro x hx hsupp
  exact nonZeroDivisors.ne_zero hx
    (eq_zero_of_gaussValuation_eq_zero hG hR ((boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer) (boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra hG hR) ((Valuation.mem_supp_iff _ _).1 hsupp))

noncomputable def gaussValuationFractionField (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] : Valuation (FractionFieldBoundedSeries η σ) ℝ≥0 :=
  (gaussValuationBounded (σ := σ) hG hR).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_gaussValuationBounded hG hR) (FractionFieldBoundedSeries η σ)

theorem coe_gaussValuationFractionField_algebraMap (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] (x : boundedAlgebraicSeriesAlgebra η σ) :
    (gaussValuationFractionField hG hR (algebraMap _ (FractionFieldBoundedSeries η σ) x) : ℝ) = gaussNorm η x.1 := by
  rw [gaussValuationFractionField, Valuation.extendToLocalization_apply_map_apply]; rfl

theorem gaussValuationFractionField_algebraMap_baseField (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] (hk : ∀ c : k, η.v (algebraMap k K c) = ((vk c : NNReal) : ℝ)) (c : k) :
    gaussValuationFractionField hG hR (algebraMap k (FractionFieldBoundedSeries η σ) c) = vk c := by
  apply NNReal.eq
  rw [IsScalarTower.algebraMap_apply k (boundedAlgebraicSeriesAlgebra η σ) (FractionFieldBoundedSeries η σ), coe_gaussValuationFractionField_algebraMap]
  change gaussNorm η (algebraMap k (MvPowerSeries σ K) c) = _
  rw [MvPowerSeries.algebraMap_apply, gaussNorm_C, hk c]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
