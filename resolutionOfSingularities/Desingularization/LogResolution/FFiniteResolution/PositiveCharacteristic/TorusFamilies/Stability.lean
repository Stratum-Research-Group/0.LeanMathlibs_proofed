import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StrictStability
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StableHull
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem stabilityProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hM : ModelProperties k) (hCG : ClosureExtensionOfIdeal k) : StabilityProperties k :=
  ⟨StrictStability.isStrictlyStable_iff_isStable_and_strictlyStabilizesIdeal k hT hIc,
    StrictStability.isStrictlyStable_integralClosureIdeal_and_radicalIdeal k hT hB hV hK hI hIc,
    StrictStability.isStable_and_isStrictlyStable_add_mul_pow k hK hI hIc,
    StrictStability.isStable_and_isStrictlyStable_pullback k hB hV hK hI hIc,
    StrictStability.isStrictlyStable_extendFromOpen k hB hV hC hCG,
    StrictStability.isMember_of_le k hB,
    StableHull.exists_isStrictlyStable_hull k hB hV hI hA hC,
    StableHull.isInvariantPoint_iff_isStrictlyStable_closureIdeal k hB hV hI hC,
    StableHull.isInvariantPoint_of_radicalIn_eq_nonUnitsIn k hB hV hI hIc hT hK hC,
    StableHull.isStrictlyStable_complementIdeal k hB hV hI hT hK hC,
    StableHull.one_mem_of_isGenericTranslate k hB hV hI hIc hT,
    StableHull.isPrincipalAt_of_isGenericTranslate k hV hI hK hC,
    StrictStability.isStrictlyStable_of_isMonomialIdeal k hV hK hM hC⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
