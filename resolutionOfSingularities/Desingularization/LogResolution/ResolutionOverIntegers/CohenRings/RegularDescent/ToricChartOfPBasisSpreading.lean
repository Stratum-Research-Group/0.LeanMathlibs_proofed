import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ToricChartOfKunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.PolynomialMonomialDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts

theorem existsToricChartOfNormalizedBlowup_of_pBasisSpreadsOut (k : Type u) [CommRing k] [IsLocalRing k] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists k)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisOfRegularLocalRing.{u} p) (hPBasisOfNormalizedRegular : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisSpreadsOut.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k := by
  refine existsToricChartOfNormalizedBlowup_of_kunzRegularity k hFN hFL hLocalTilt hK2 hPBasisOfNormalizedRegular (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) ?_
  intro _
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.divisorOfMonomialEqUnitMulMonomial_of_isUnitOrPrime k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime k)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
