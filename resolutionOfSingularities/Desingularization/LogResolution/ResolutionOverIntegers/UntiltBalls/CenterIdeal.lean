import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialExpansionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal

open IsLocalRing

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def centerIdeal (V : PerfectCompleteValuation p O) {S : Type w} [CommRing S] (j : S →+* WittVector p O) : Ideal S :=
  letI := UntiltLocalRing.isLocalRing V
  Ideal.comap ((WittVector.constantCoeff : WittVector p O →+* O).comp j) (maximalIdeal O)

instance instIsPrimeCenterIdeal (V : PerfectCompleteValuation p O) {S : Type w} [CommRing S] (j : S →+* WittVector p O) :
    (centerIdeal V j).IsPrime := by
  let _ := UntiltLocalRing.isLocalRing V
  unfold centerIdeal
  exact Ideal.comap_isPrime _ _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal
