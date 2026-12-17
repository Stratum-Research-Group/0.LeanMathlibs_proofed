import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w

theorem involutionOfAdditivity (p : ℕ) [Fact p.Prime] (n nB r' : ℕ) (S : Type w) [CommRing S] :
    InvolutionOfAdditivity p n nB r' S := by
  intro C τL hT hA
  exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.InvolutionOfAdditivity.exists_involution_neg_X_of_additive τL.h τL.h0 τL.tau hT hA

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
