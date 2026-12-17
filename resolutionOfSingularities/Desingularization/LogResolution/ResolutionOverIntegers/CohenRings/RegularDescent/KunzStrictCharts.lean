import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictChartFromLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartFromDomination
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart

open IsLocalRing

theorem existsStrictChartWithDimension_of_pBasisSpreadsOut {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ :=
  existsStrictChartWithDimension_of_localTiltExists hFL hLocalTilt hK2 hN (fun p _ => FlatnessAndRegularity.kunzRegularity p)

theorem existsStrictChartOfNatCastNeZero_of_pBasisSpreadsOut {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ :=
  existsStrictChartOfNatCastNeZero_of_localTiltExists hFL hLocalTilt hK2 hN (fun p _ => FlatnessAndRegularity.kunzRegularity p)

theorem existsZariskiChartAt_of_pBasisSpreadsOut {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt Λ :=
  existsZariskiChartAt_of_localTiltExists hFL hLocalTilt hK2 hN (fun p _ => FlatnessAndRegularity.kunzRegularity p)

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
