import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem blowupProperty_of_productVarietyProperty (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k)
    (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hCG : ToricExtensionGradingExists k) (hCV : ToricExtensionIsVariety k) (hTV : ProdAffineSpaceIsNormalVariety k) :
    CubeOpenInBlowupOfCubeIdeal k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' c₀ μ G'' M I₀ hc htr hadj _ hdeg hμ hI₀ hI₀i _ hopen hM _ hMe
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have : FaithfulSMul k K'' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨h1, h2⟩ := CubeBlowupPolynomialChart.isCoherentIdeal_and_isHomogeneousIdeal_cubeBlowupIdeal hB hV hG hI hTV F₀ l X' μ G'' M I₀ htr hadj hdeg hμ hI₀ hI₀i hM
  obtain ⟨G', hG'⟩ := hCG K' l X'.F.G K'' μ htr hadj
  have hcv := (hCV K' l X'.F c₀ hc K'' μ G' htr hadj hG').1
  refine ⟨h1, h2, CubeBlowupPolynomialChart.cube_subset_normalizedBlowup_cubeBlowupIdeal hB hV hIc hN hTV F₀ l X' c₀ μ M I₀ htr hadj hopen hMe h1 hcv,
    fun R hR => ?_⟩
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hcv hR
  exact ⟨A, hA, hRA, hAV⟩

theorem blowupProperty_of_chartAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k)
    (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hCG : ToricExtensionGradingExists k) (hCV : ToricExtensionIsVariety k) : CubeOpenInBlowupOfCubeIdeal k :=
  blowupProperty_of_productVarietyProperty k hB hV hG hI hIc hN hCG hCV (prodAffineSpaceIsNormalVariety_of_chartAxioms k hB hV)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
