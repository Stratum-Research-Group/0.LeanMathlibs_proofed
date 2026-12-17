import Desingularization.SemistableReduction.PolydiscInvariance.PolynomialsAsBoundedSeries
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {η : Desingularization.LogRegularModels.SeminormPoint k K}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

noncomputable abbrev BoundedFractionField (η : Desingularization.LogRegularModels.SeminormPoint k K) (σ : Type) := FractionRing (boundedAlgebraicSeriesAlgebra η σ)

noncomputable abbrev PolynomialFractionField (K : Type u) [Field K] (σ : Type) := FractionRing (MvPolynomial σ K)

noncomputable def polynomialToFractionField (hR : η.R = ⊤) : MvPolynomial σ K →ₐ[k] BoundedFractionField η σ :=
  (IsScalarTower.toAlgHom k (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ)).comp (polynomialToBounded hR)

theorem polynomialToFractionField_apply (hR : η.R = ⊤) (p : MvPolynomial σ K) :
    polynomialToFractionField hR p = algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ) (polynomialToBounded hR p) := rfl

theorem polynomialToFractionField_injective (hR : η.R = ⊤) : Function.Injective (polynomialToFractionField (σ := σ) hR) :=
  (IsFractionRing.injective (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ)).comp (polynomialToBounded_injective hR)

noncomputable def fractionFieldMap (hR : η.R = ⊤) : PolynomialFractionField K σ →ₐ[k] BoundedFractionField η σ := IsFractionRing.liftAlgHom (polynomialToFractionField_injective hR)

theorem fractionFieldMap_algebraMap (hR : η.R = ⊤) (p : MvPolynomial σ K) :
    fractionFieldMap hR (algebraMap _ (PolynomialFractionField K σ) p) = polynomialToFractionField hR p := by
  rw [fractionFieldMap, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

end Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
