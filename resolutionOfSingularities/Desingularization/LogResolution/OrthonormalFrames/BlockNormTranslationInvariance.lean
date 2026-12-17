import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BlockNormSmallResidueField
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem blockNormTranslationInvariant_of_relativePBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hVol : Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hFH : Desingularization.LogResolution.FiberSystems.FiberSystemHomogeneous k) : BlockNormTranslationInvariant k p := by
  intro K P _ _ _ _ _ v G η hvff _ _ hsm n t j hj S hP ht a g ha hg hga r c h
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M (fun m => S.base_mem m) ht S.pow_mem
  exact CoefficientComposition.blockNorm_eq_blockNorm_zero_of_cardLtResidueField hVC hVol hFH hj S hP y hy a g ha hg hga r c h hsm

end Desingularization.LogResolution.DeckTransformations
