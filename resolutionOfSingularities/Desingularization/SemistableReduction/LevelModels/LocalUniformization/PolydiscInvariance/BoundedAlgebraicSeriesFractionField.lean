import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolynomialsInBoundedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type} {η : SeminormPoint vk K}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

noncomputable abbrev FractionFieldBoundedSeries (η : SeminormPoint vk K) (σ : Type) := FractionRing (boundedAlgebraicSeriesAlgebra η σ)

noncomputable abbrev FractionFieldMvPolynomial (K : Type u) [Field K] (σ : Type) := FractionRing (MvPolynomial σ K)

noncomputable def coeFractionFieldAlgHom (hR : η.R = ⊤) : MvPolynomial σ K →ₐ[k] FractionFieldBoundedSeries η σ :=
  (IsScalarTower.toAlgHom k (boundedAlgebraicSeriesAlgebra η σ) (FractionFieldBoundedSeries η σ)).comp (coeBoundedAlgHom hR)

theorem coeFractionFieldAlgHom_apply (hR : η.R = ⊤) (p : MvPolynomial σ K) :
    coeFractionFieldAlgHom hR p = algebraMap (boundedAlgebraicSeriesAlgebra η σ) (FractionFieldBoundedSeries η σ) (coeBoundedAlgHom hR p) := rfl

theorem coeFractionFieldAlgHom_injective (hR : η.R = ⊤) : Function.Injective (coeFractionFieldAlgHom (σ := σ) hR) :=
  (IsFractionRing.injective (boundedAlgebraicSeriesAlgebra η σ) (FractionFieldBoundedSeries η σ)).comp (coeBoundedAlgHom_injective hR)

noncomputable def liftFractionField (hR : η.R = ⊤) : FractionFieldMvPolynomial K σ →ₐ[k] FractionFieldBoundedSeries η σ := IsFractionRing.liftAlgHom (coeFractionFieldAlgHom_injective hR)

theorem liftFractionField_algebraMap (hR : η.R = ⊤) (p : MvPolynomial σ K) :
    liftFractionField hR (algebraMap _ (FractionFieldMvPolynomial K σ) p) = coeFractionFieldAlgHom hR p := by
  rw [liftFractionField, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
