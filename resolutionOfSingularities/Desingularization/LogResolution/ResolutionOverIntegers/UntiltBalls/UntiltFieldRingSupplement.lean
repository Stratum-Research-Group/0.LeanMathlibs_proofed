import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRingSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLiftOfUntiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ξ : WittVector p O) (η : S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → η (C.equation p) = 0 →
    (∀ i ∈ C.xs, η (C.coord i) ≠ 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, C.coord i ^ C.α i)) < 1 →
    ∃ (j : S →+* WittVector p O) (τ₀ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ ∧
      (∀ s, Ideal.Quotient.mk _ (j s) = η s) ∧ Ideal.span {j (C.equation p)} = Ideal.span {ξ}

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRingSupplement
