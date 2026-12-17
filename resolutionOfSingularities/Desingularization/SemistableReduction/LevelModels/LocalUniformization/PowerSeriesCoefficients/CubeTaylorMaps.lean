import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubeTaylorMapsSubstitution_of_logSubmersiveTaylorSubstitution (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk)
    (hBallPresentationProperties : BallPresentationProperties vk) (hST : LogSubmersiveTaylorSubstitution vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) : CubeTaylorMapsSubstitution vk := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ' C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T
  obtain ⟨A₀, -, -, -, hR', -⟩ := CubeTaylorMapsSubstitution.exists_affineChart_mem_spec_normalization_adjoinCubeCoordinates hB hNF i v N R g hQ hR hg R' hR's hd
  refine ⟨?_, ?_⟩
  · exact CubeTaylorMapsSubstitution.exists_logTranslation_map_eq_subst_mapCoeffs hSA hPowerSeriesExtension hBallPresentationProperties i R π g R' π' hR hg hg0 hπ hR' hd hπ' C₀ C' τ τ'
      hτ0 hτT hτ'0 hτ'T
  · exact CubeTaylorMapsSubstitution.exists_mapCoeffs_logTranslation_eq_subst_of_mem_spec hB hNF hPowerSeriesExtension hK hBallPresentationProperties hST hTL i v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ'
      C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
