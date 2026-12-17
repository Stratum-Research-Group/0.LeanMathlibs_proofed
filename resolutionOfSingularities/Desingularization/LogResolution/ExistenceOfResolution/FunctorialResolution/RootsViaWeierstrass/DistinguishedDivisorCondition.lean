import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
section

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (x w : WittVector p O) (ϖ : O) (d : ℕ), 0 < d → V.v ϖ < 1 →
    IsUnit w → x - (p : WittVector p O) ^ d * w ∈ Ideal.span {WittVector.teichmuller p ϖ} →
    ∃ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ ∧ ξ ∣ x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
