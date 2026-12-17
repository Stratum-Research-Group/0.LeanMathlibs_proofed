import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasisCondition
section
universe w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialsFormPBasis (p n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (s : ℕ) (c : S), ∃ x : (Fin n → Fin (p ^ s)) → S,
    c - ∑ a, x a ^ (p ^ s) * ∏ i, C.coord i ^ (a i : ℕ) ∈ Ideal.span {(p : S)}

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasisCondition
