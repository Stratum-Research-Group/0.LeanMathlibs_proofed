import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.PairwiseCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalIsoOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.UnitBallsCorrespond
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CompletionSeparability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartMapProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ReducedCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTiltExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ}
  {s₀ : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (nc : NormalCompletion Λ)
include nc

include hB in
theorem reducedCompletion : ReducedCompletion Λ :=
  have := hB.noeth
  ReducedCompletion.reducedCompletion_of_finiteNormalization (TiltCorrespondence.TiltCorrespondence.finiteNormalization Λ hB) nc

theorem sncIffTiltSncOnChart_of_frobeniusLiftBase : SncIffTiltSncOnChartOfBoundedSeminorms V Λ κ hB :=
  sncIffTiltSncOnChart_of_forall_pairs V hB (LocalTiltPresentation.localTiltExists Λ) nc (reducedCompletion hB nc)
    fun hAC hF1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ so ss P =>
      isSncAtCenterOfCorresponding_of_frobeniusLiftBase hB hAC hF1 P fun e => by
        subst e
        exact CompletionSeparability.completionIsSeparable_of_exists_liesOnChart V fun _ sc => exists_liesOnChart_of_completionIdeal_le hB hAC hF1 sc _ sc.z sc.ccz

theorem existsSncCoordsSameNormsOnChart_of_frobeniusLiftBase : ExistsSncCoordsSameNormsOnChart V Λ κ hB :=
  existsSncCoordsSameNormsOnChart_of_forall_pairs V hB (LocalTiltPresentation.localTiltExists Λ) nc (reducedCompletion hB nc)
    fun hAC hF1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ so ss P =>
      existsSncCoordsWithEqualNorms_of_frobeniusLiftBase hB hAC hF1 P fun e => by
        subst e
        exact CompletionSeparability.completionIsSeparable_of_exists_liesOnChart V fun _ sc => exists_liesOnChart_of_completionIdeal_le hB hAC hF1 sc _ sc.z sc.ccz

theorem unitBallCorrespondenceInTiltPair_of_frobeniusLiftBase : UnitBallCorrespondenceInTiltPair V Λ κ hB :=
  unitBallCorrespondenceInTiltPair_of_forall_pairs V hB (LocalTiltPresentation.localTiltExists Λ) nc (reducedCompletion hB nc)
    fun hAC hF1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ so ss P =>
      unitBallsCorrespond_of_existsLocalIsoAtCenters hAC P (doubleChartSide_hasCenters V so) (doubleChartSide_hasCenters V ss) (fun _ sc => pointsCorrespond V sc hAC)
        (existsLocalIsoAtCenters_of_frobeniusLiftBase hB hAC hF1 P fun e => by
          subst e
          exact CompletionSeparability.completionIsSeparable_of_exists_liesOnChart V fun _ sc => exists_liesOnChart_of_completionIdeal_le hB hAC hF1 sc _ sc.z sc.ccz)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
