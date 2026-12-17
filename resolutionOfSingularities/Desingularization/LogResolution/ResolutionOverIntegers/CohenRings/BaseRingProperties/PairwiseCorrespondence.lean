import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CorrespondencesForAllPairs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.WittVectorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UnitBallCorrespondenceOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.AdaptedProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartOfLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisSpreadsOut
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ}
  {s₀ : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ)

include hB in
theorem completionAndChartHypotheses_of_localTiltExists (hLocalTilt : CompletedCoordinateChart.LocalTiltExists Λ) (nc : NormalCompletion Λ) (rc : ReducedCompletion Λ) : CompletionAndChartHypotheses Λ κ :=
  ⟨TiltCorrespondence.TiltCorrespondence.finiteNormalization Λ hB, nc, rc,
    CompletedCoordinateChart.LogChart.existsZariskiChartWithRegularLogCoords_of_localTiltExists (fun p _ => FlatnessAndRegularity.flatPAdicLiftExists p) (fun _ => hLocalTilt) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p,
    CompletedCoordinateChart.LogChart.existsZariskiChartWithRegularLogCoords_of_localTiltExists (fun p _ => FlatnessAndRegularity.flatPAdicLiftExists p) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by
      have := h.dim
      rw [ringKrullDim_eq_zero_of_field] at this
      norm_cast at this) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p⟩

theorem centerLeIffTiltCenterLe_of_boundedSeminorms (hF1 : BoundedSeminormsArePullbacks V κ) : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB :=
  TiltCorrespondence.TiltCorrespondence.centerLeIffTiltCenterLe_of_integralClosureOfNormBound V Λ κ hB hF1 (reesPrimesConstantOnPolydisc_of_frobeniusLiftBase V Λ κ hB) (tiltIntegralClosureOfNormBound_of_frobeniusLiftBase V Λ κ hB) (untiltIntegralClosureOfNormBound_of_frobeniusLiftBase V Λ κ hB)
    (tiltReesPrimesEqOfMaxNormConstOnPolydisc_of_frobeniusLiftBase V Λ κ hB)

theorem pointsExistForAllSides : PointsExistForAllSides V κ := fun _ _ _ _ _ _ _ _ _ _ sd => doubleChartSide_hasCenters V sd

variable (hLocalTilt : CompletedCoordinateChart.LocalTiltExists Λ) (nc : NormalCompletion Λ) (rc : ReducedCompletion Λ)
include hLocalTilt nc rc

theorem sncIffTiltSncOnChart_of_forall_pairs (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → SncCorrespondsForAllPairs V κ) : SncIffTiltSncOnChartOfBoundedSeminorms V Λ κ hB := fun hF1 =>
  sncCorrespondence_of_points_and_snc V hB (completionAndChartHypotheses_of_localTiltExists hB hLocalTilt nc rc) (centerLeIffTiltCenterLe_of_boundedSeminorms V hB hF1) (fun _ _ => pointsExistForAllSides V) hG hF1

theorem existsSncCoordsSameNormsOnChart_of_forall_pairs (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → NormsCorrespondForAllPairs V κ) : ExistsSncCoordsSameNormsOnChart V Λ κ hB := fun hAC hF1 =>
  normCorrespondence_of_points_and_norms V hB (completionAndChartHypotheses_of_localTiltExists hB hLocalTilt nc rc) (centerLeIffTiltCenterLe_of_boundedSeminorms V hB hF1) (fun _ _ => pointsExistForAllSides V) hG hAC hF1

theorem unitBallCorrespondenceOnChart_of_forall_pairs (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → UnitBallsCorrespondForAllPairs V κ) : UnitBallCorrespondenceOnChart V Λ κ hB := fun hAC hF1 =>
  ballCorrespondence_of_points_and_balls V hB (completionAndChartHypotheses_of_localTiltExists hB hLocalTilt nc rc) (centerLeIffTiltCenterLe_of_boundedSeminorms V hB hF1) (fun _ _ => pointsExistForAllSides V) hG hAC hF1

theorem unitBallCorrespondenceInTiltPair_of_forall_pairs (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → UnitBallsCorrespondForAllPairs V κ) : UnitBallCorrespondenceInTiltPair V Λ κ hB :=
  have a := baseRingProperties_of_finiteNormalization hB (TiltCorrespondence.TiltCorrespondence.finiteNormalization Λ hB)
  have b := baseRingProperties_residueField hB
  unitBallCorrespondenceInTiltPair_of_onChart V Λ κ hB (unitBallCorrespondenceOnChart_of_forall_pairs V hB hLocalTilt nc rc hG) a.base a.var a.idls a.valuation_point a.normalizedBlowupProperties b.base b.var b.idls b.valuation_point b.normalizedBlowupProperties

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
