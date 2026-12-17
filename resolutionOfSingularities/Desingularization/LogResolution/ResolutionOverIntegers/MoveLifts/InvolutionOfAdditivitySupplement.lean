import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMapsSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivitySupplement
section

universe w

section

open MvPolynomial

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.involutionOfAdditivity (p : ℕ) [Fact p.Prime] (n nB r' : ℕ) (S : Type w) [CommRing S] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.InvolutionOfAdditivity p n nB r' S := by
  intro C τL hT hA
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.InvolutionOfAdditivity.exists_involution_neg_X_of_additive τL.h τL.h0 τL.tau hT hA

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.InvolutionOfAdditivitySupplement
