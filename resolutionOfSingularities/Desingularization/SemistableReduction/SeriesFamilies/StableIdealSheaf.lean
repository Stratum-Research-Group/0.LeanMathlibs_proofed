import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.StrictStability
import Desingularization.SemistableReduction.SeriesFamilies.StableHull
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem stableIdealSheafProperties_of_closureExtension (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k)
    (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k) : StableIdealSheafProperties k :=
  ⟨StrictStability.isStrictlyStable_iff k hT hIc,
    StrictStability.isStrictlyStable_integralClosure_radical_of_isStable k hT hB hV hK hI hIc,
    StrictStability.isStable_and_isStrictlyStable_add_mul_pow k hK hI hIc,
    StrictStability.isStable_pull_of_liesOver k hB hV hK hI hIc,
    StrictStability.isStrictlyStable_closeUp k hB hV hC hCG,
    StrictStability.isMember_of_le k hB,
    StableHull.exists_isStrictlyStable_hull k hB hV hI hA hC,
    StableHull.isInvariantPoint_iff_isStrictlyStable_closureIdeal k hB hV hI hC,
    StableHull.isInvariantPoint_of_radical_eq_nonunits k hB hV hI hIc hT hK hC,
    StableHull.isStrictlyStable_complementIdeal k hB hV hI hT hK hC,
    StableHull.one_mem_of_isGenericTranslate k hB hV hI hIc hT,
    StableHull.isPrincipalAt_of_isGenericTranslate k hV hI hK hC,
    StrictStability.isStrictlyStable_of_isMonomial_pullback k hV hK hM hC⟩

end Desingularization.SemistableReduction.BallFamilies
