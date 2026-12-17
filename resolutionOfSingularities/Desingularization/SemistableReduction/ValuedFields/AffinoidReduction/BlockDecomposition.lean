import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockDecompositionExistence
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem exists_blockDecomposition {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate k p) (hVC : Desingularization.SemistableReduction.RegularModels.HullDynamics.valuationCompatibleFiber k p) (hVol : Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberVolume k p)
    (hFH : Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberHom k) : IsBlockConjugate k p := by
  intro K P _ _ _ _ _ v η hvff _ _ n t j hj S hP ht a g ha hg hga r c h
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M (fun m => S.base_mem m) ht hvff.1 S.pow_mem
  exact WeightedBlocks.exists_block_decomposition hVC hVol hFH hj S hP y hy a g ha hg hga r c h

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
