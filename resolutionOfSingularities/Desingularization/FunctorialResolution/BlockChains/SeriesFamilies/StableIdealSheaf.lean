import Desingularization.SemistableReduction.SeriesFamilies.StableIdealSheaf
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableHull
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StrictStability
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.stableIdealSheafProperties_of_closureExtension (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k)
    (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k :=
  ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_iff k hT hIc,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_integralClosure_radical_of_isStable k hT hB hV hK hI hIc,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStable_and_isStrictlyStable_add_mul_pow k hK hI hIc,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStable_pull_of_liesOver k hB hV hK hI hIc,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_closeUp k hB hV hC hCG,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isMember_of_le k hB,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.exists_isStrictlyStable_hull k hB hV hI hA hC,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.isInvariantPoint_iff_isStrictlyStable_closureIdeal k hB hV hI hC,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.isInvariantPoint_of_radical_eq_nonunits k hB hV hI hIc hT hK hC,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.isStrictlyStable_complementIdeal k hB hV hI hT hK hC,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.one_mem_of_isGenericTranslate k hB hV hI hIc hT,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableHull.isPrincipalAt_of_isGenericTranslate k hV hI hK hC,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_of_isMonomial_pullback k hV hK hM hC⟩

end Desingularization.SemistableReduction.BallFamilies
