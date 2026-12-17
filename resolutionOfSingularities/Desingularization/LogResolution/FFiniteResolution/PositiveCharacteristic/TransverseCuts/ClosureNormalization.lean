import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PreimageIdealCoherence
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hN : NormalizationFinite k) : ClosureNormalizationProperties k := by
  intro K K' _ _ _ _ X ξ ρ hX hξX hρ
  refine ⟨isNormalSeparatedVariety_restrictSpace hB hV hN hρ hX hξX,
    fun R' R₁ R₂ hR' h1 h2 => liesOverInClosure_unique hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ,
    fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_spanIn hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdeal_preimageIdeal hB hV hI hN hρ hX hξX J' hJ,
      fun O hO hOX hOξ => isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => isGeneratedOn_restrictIdeal hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem closureNormalizationProperties_of_normalizationFinite {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k)
    (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) :
    ClosureNormalizationProperties k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties.closureNormalizationProperties_of_normalizationFinite hB hV hI hN

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
