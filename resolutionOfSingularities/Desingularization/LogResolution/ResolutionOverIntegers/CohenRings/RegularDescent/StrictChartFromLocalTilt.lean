import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartFromLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart

theorem existsStrictChartWithDimension_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ :=
  zariskiChartExistsOfFaithful_of_logChartExistsAtPrime hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian (logChartExistsAtPrime_of_localTiltExists hLocalTilt hK2 hN hReg)

theorem existsStrictChartOfNatCastNeZero_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R _ hW hU hR hsnc h1
  exact existsStrictChartWithDimension_of_localTiltExists hFL hLocalTilt hK2 hN hReg p κ red e m s t φ hB K j F W U R hW hU hR hsnc h1

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
