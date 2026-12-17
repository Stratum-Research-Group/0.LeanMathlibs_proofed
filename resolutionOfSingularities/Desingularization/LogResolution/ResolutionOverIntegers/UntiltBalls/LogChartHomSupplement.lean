import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHomSupplement
section

open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftFunctoriality (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] :
    Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j' : S' →+* WittVector p O)
    (τ' : Fin n' → O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C (j'.comp L.Φ) J →
    (∃ τ : Fin n → O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (j'.comp L.Φ) τ ∧
      V.v (∏ i, τ i ^ C.α i) = V.v (∏ l, τ' l ^ C'.α l)) ∧
    ∃ E : Fin n → MvPowerSeries (Fin n') (WittVector p O),
      (∀ i, MvPowerSeries.constantCoeff (E i) = 0) ∧
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) ∧
      ∀ s, MvPowerSeries.subst E (J s) = J' (L.Φ s)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHomSupplement
