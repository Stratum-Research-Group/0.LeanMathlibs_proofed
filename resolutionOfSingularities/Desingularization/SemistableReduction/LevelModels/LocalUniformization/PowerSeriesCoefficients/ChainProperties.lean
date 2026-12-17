import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UniformizerPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem chainProperties_of_modelProperties (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hMod : ModelProperties vk)
    (hA : CoeffSpanProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) : ChainProperties vk where
  at_iff := by
    intro K _ _ V m R p hV hR
    exact mem_presentationsAt_iff hB hVar hV subset_rfl m hR
  at_ne := by
    intro K _ _ V m R _ hR
    exact exists_mem_presentationsAt m hR
  at_dom := by
    intro K _ _ V m R S hV hR hS hd
    exact presentationsAt_eq_of_dominates hVar hV subset_rfl m hR hS hd
  at_gen := by
    intro K _ _ V m R ξ hV hR hξ
    exact presentationsAt_subset_of_mem_spec hB hVar hV m hR hξ
  at_rep := by
    intro K _ _ V m R p p' hV hR hp hp'
    exact radius_eq_and_exists_changeOfParameters hB hVar hV m hR hp hp'
  T_eq := by
    intro K _ _ V m i l
    exact radius_eq_and_numVars_eq hB m i l
  mapsCoeffsInto_of_isMember := by
    intro K _ _ j F V c R p hV hInv hR hp
    exact mapsCoeffsInto_and_radius_mem_of_mem_chain hB hVar hK hT hV subset_rfl c hInv hR hp
  word_ex := by
    intro K _ _ j F V c R _ hR
    exact exists_wordAt_of_mem_space c hR
  word_ok := by
    intro K _ _ j F V c R l hR hl
    exact mem_and_pairwise_comm_of_wordAt c hR hl
  word_with := by
    intro K _ _ j F V c R p _ hR hp
    exact exists_wordAt_containing_of_mem_chain c hR hp
  wordAt_eq := by
    intro K _ _ j F V c R S l l' hV hR hRS hl hl' h1 h2 I
    exact Set.Subset.antisymm (subset_of_wordAt hB hVar hA hV c hR hRS hl' hl h2 h1 I)
      (subset_of_wordAt hB hVar hA hV c hR hRS hl hl' h1 h2 I)
  keeps_rep := by
    intro K _ _ V m R S p p' I hV hR hRS hp hp'
    exact mapsCoeffsInto_span_of_mem_presentationsAt hB hVar hA hV m hR hRS hp hp'
  pi := by
    intro K _ _ j F V W c hWm hVW hInv
    exact isStable_pullback_and_hasCoeffsIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  isEquivariant_and_isEquivariant_blowup := by
    intro K _ _ j F V c J hV hInv hI
    exact eqv_self_and_normalizedBlowup hB hVar hK hT hNormalizedBlowupProperties c hV hInv hI
  mono_eqv := by
    intro K _ _ j F V W c hWm hVW hInv
    exact hasCoeffsIn_radical_and_unitMultiple_of_isMember hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
