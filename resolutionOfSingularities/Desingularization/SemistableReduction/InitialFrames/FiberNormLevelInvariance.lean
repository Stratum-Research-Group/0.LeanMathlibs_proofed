import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.FiberNormIsometry
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem fiberNormInvariantUnderLevelFieldIsometry {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : Desingularization.SemistableReduction.ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hVC : Desingularization.SemistableReduction.UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hVol : Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p)
    (hFH : Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) : FiberCombinationSupNormEqAtConjugatePoint k p := by
  intro K P _ _ _ _ _ v η hvff _ _ n t j hj S hP ht a g ha hg hga r c h
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M (fun m => S.base_mem m) ht hvff.1 S.pow_mem
  exact AppendedPoints.fiberNorm_eq_fiberNorm_zero_of_isometry hVC hVol hFH hj S hP y hy a g ha hg hga r c h

end Desingularization.SemistableReduction.AffinoidFrames
