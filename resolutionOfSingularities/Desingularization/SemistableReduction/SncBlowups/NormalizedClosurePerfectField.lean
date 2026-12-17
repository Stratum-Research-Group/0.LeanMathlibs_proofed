import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.PreimageIdealCoherence
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem normalizedClosureProperties_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hN : NormalizationFinite k) : NormalizedClosureProperties k := by
  intro K K' _ _ _ _ X ξ ρ hX hξX hρ
  refine ⟨isNormalVariety_restrictSpace hB hV hN hρ hX hξX,
    fun R' R₁ R₂ hR' h1 h2 => eq_of_liesOverPoint hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ,
    fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_spanIn hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdeal_preimageIdeal hB hV hI hN hρ hX hξX J' hJ,
      fun O hO hOX hOξ => isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := isAffineChart_normalization_residueImage hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => isGeneratedOn_restrictIdeal hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties

namespace Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem normalizedClosureProperties_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k)
    (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) : NormalizedClosureProperties k :=
  Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.normalizedClosureProperties_of_perfectBaseField hB hV hI hN

end Desingularization.SemistableReduction.SingularLocusIdeals
