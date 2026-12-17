import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzRegularityCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedStrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BoundaryPointDelta
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartRank
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]

theorem localization_isRegular : LocalizationIsRegular p n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular

theorem cotangent_linearIndependent_of_coords_mem : CotangentLinearIndependentOfCoordsMem p n S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem

theorem gaussNorm_ne_zero_of_local : GaussNormNeZeroOfLocal V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormNeZeroOfLocal_of_localizationIsRegular V n S (localization_isRegular n S) (cotangent_linearIndependent_of_coords_mem n S) (stratumMapInjective V n S)

end

section

theorem logCoordIsUnitOrPrime (k : Type u) [CommRing k] : LogCoordIsUnitOrPrime k :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logCoordIsUnitOrPrime_of_kunzRegularity (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) k

theorem zariskiChartRankAtCenterPoints (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ChartDimAddPDegreeEqOnCenter Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DefiningEquationQuotient.zariskiChartRankAtCenterPoints Λ

theorem chartDimAddPDegreeEq (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ChartDimAddPDegreeEq Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DefiningEquationQuotient.zariskiChartRankAtCenterPoints Λ

theorem existsDeltaAtBoundaryPoints (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsDeltaAtBoundaryPoints p Λ κ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsDeltaAtBoundaryPoints p Λ κ

theorem existsStrictChartWithDimension_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisSpreadsOut.{u} p) :
    ExistsStrictChartWithDimension Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsStrictChartWithDimension_of_pBasisSpreadsOut hFL hLocalTilt hK2 hN

theorem existsGradedStrictChartWithDimension_of_homogeneousData {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.ExistsHomogeneousChartData Λ) :
    ExistsGradedStrictChartWithDimension Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.existsGradedStrictChartWithDimension_of_existsHomogeneousChartData hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian hD

theorem existsGradedStrictChartOfNatCastNeZero_of_homogeneousData {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.ExistsHomogeneousChartData Λ) :
    ExistsGradedStrictChartOfNatCastNeZero Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.existsGradedStrictChartOfNatCastNeZero_of_existsHomogeneousChartData hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian hD

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints
