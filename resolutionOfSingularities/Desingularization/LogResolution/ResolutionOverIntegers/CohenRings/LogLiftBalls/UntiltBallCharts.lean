import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPointNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.AlgClosedPerfectValuationField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.MonomialDegreeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMapInjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceOnFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltSeminormRealization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartMapSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StratumMapInjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAwayCofactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ZariskiChartLogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FaithfulChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w w'

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]

theorem liftEquationIsDistinguished : LiftEquationIsDistinguished V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S
theorem formalExpansionEquationIsDistinguishedSeries : FormalExpansionEquationIsDistinguishedSeries V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S
theorem ballPointIsLiftWithDistEqRadius : BallPointIsLiftWithDistEqRadius V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S
theorem ballPointSurjective : BallPointSurjective V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective V n S
theorem existsUniqueFormalExpansionMap : ExistsUniqueFormalExpansionMap p O n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S
theorem untiltNormLeBoundaryValueMulDist : UntiltNormLeBoundaryValueMulDist V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltNormLeBoundaryValueMulDist_of_existsUniqueFormalExpansionMap V n S (existsUniqueFormalExpansionMap n S)
theorem distIndependentOfLift : DistIndependentOfLift V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.distIndependentOfLift_of_existsUniqueFormalExpansionMap V n S (existsUniqueFormalExpansionMap n S)
theorem ballPointIsNear : BallPointIsNear V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear V n S
theorem stratumMapInjective : StratumMapInjective V n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation.stratumMapInjective V n S

theorem localizationIsRegular (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{w} p) : LocalizationIsRegular p n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity hK
theorem cotangentLinearIndependentOfCoordsMem (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{w} p) : CotangentLinearIndependentOfCoordsMem p n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK
theorem gaussNormNeZeroOfLocal (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{w} p) : GaussNormNeZeroOfLocal V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormNeZeroOfLocal_of_localizationIsRegular V n S (localizationIsRegular n S hK) (cotangentLinearIndependentOfCoordsMem n S hK) (stratumMapInjective V n S)

variable (n' : ℕ) (S' : Type w') [CommRing S']

theorem logLiftFormalExpansionFunctorial : LogLiftFormalExpansionFunctorial V n n' S S' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial V n n' S S'
theorem jacobianDetIsIntrinsic : JacobianDetIsIntrinsic V n S S' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.jacobianDetIsIntrinsic V n S S'

end

section

theorem completeSeminormIsUntiltNorm {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ)
    {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : CompleteSeminormIsUntiltNorm V Λ κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.completeSeminormIsUntiltNorm V Λ κ red s t φ

theorem seminormsRealizedByUntilts {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormsRealizedByUntilts V κ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.seminormsRealizedByUntilts V κ

theorem existsLogLiftAtBoundaryPoint (Λ : Type u) [CommRing Λ] : ExistsLogLiftAtBoundaryPoint Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftCharts.existsLogLiftAtBoundaryPoint Λ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints
