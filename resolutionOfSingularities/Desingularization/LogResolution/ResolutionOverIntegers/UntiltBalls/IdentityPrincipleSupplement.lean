import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleSupplement
section

open NNReal WittVector

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltRingNorm_mk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm
  apply (hN ξ hξ).2.2.2.2.2.2.1
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

end

section

open NNReal WittVector

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleSupplement
