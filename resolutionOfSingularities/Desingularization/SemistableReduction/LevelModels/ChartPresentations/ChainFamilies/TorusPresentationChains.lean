import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentationChains
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChainPresentations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChainWords
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.EquivariantNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties hiding radius_eq_and_numVars_eq presentationsAt_eq_of_dominates presentationsAt_subset_of_mem_spec mem_presentationsAt_iff presentationsAt_nonempty exists_reparametrization_of_mem_presentationsAt coeffSpan_subset_of_mem_presentationsAt dominates_refl dominates_trans isEquivariant_normalizedBlowup_of_isStable forall₂_and_of_forall_mem exists_of_forall₂_of_mem_left exists_forall₂_of_forall_exists pairwise_of_forall₂ exists_of_forall₂_of_mem_right forall₂_exists_common_of_forall₂ isLocalSubalgebra_of_mem preservesCoeffs_of_mem_presentationsAt preservesCoeffs_span_congr_of_mem_presentationsAt preservesCoeffs_of_isMember hasCoeffsIn_radical_and_mapsToUnitMultiple_of_dominates isStable_pullback_and_mapsToUnitMultiple hasCoeffsIn_radical_and_mapsToUnitMultiple_of_isStable coeffSpan_composeList_subset exists_isPresentationWordAt isMember_and_pairwise_of_isPresentationWordAt exists_isPresentationWordAt_mem
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem chainFamilyProperties_of_hasTorusPresentations (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdeal : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hBlowupChart : NormalizedBlowupChartDescription k) (hMod : NormalizedBlowupModelProperties k)
    (hA : CoeffSpanProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) : ChainFamilyProperties k where
  at_iff := by
    intro K _ _ V m R p hV hR
    exact mem_presAt_iff hB hVar hV subset_rfl m hR
  at_ne := by
    intro K _ _ V m R _ hR
    exact exists_mem_presAt m hR
  at_dom := by
    intro K _ _ V m R S hV hR hS hd
    exact presAt_eq_of_dominates hVar hV subset_rfl m hR hS hd
  at_gen := by
    intro K _ _ V m R ξ hV hR hξ
    exact presAt_subset_of_mem_spec hB hVar hV m hR hξ
  at_rep := by
    intro K _ _ V m R p p' hV hR hvt hp hp'
    exact exists_isReparametrization_of_mem_presAt hB hVar hV m hR hvt hp hp'
  T_eq := by
    intro K _ _ V m i l
    exact Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.radius_eq_and_numVars_eq hB m i l
  mapsCoeffsInto_of_isMember := by
    intro K _ _ j F V c R p hV hInv hR hp
    exact preservesCoeffs_of_isChainPresentation_of_isCovered hB hVar hK hT hV subset_rfl c hInv hR hp
  word_ex := by
    intro K _ _ j F V c R _ hR
    exact exists_isWordAt c hR
  word_ok := by
    intro K _ _ j F V c R l hR hl
    exact isChainPresentation_and_pairwise_commutes_of_isWordAt c hR hl
  word_with := by
    intro K _ _ j F V c R p _ hR hp
    exact exists_isWordAt_mem c hR hp
  wordAt_eq := by
    intro K _ _ j F V c R S l l' hV hR hv hRS hl hl' h1 h2 I
    exact Set.Subset.antisymm (Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.coeffSpan_composeList_subset hB hVar hA hV c hR hv hRS hl' hl h2 h1 I)
      (Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.coeffSpan_composeList_subset hB hVar hA hV c hR hv hRS hl hl' h1 h2 I)
  keeps_rep := by
    intro K _ _ V m R S p p' I hV hR hvt hRS hp hp'
    exact preservesCoeffs_spanIn_of_mem_presAt hB hVar hA hV m hR hvt hRS hp hp'
  pi := by
    intro K _ _ j F V W c hWm hVW hInv
    exact isStable_pullback_and_hasCoeffsIn_radical hB hVar hK hT hIcl hCoherentIdeal hMod c hWm hVW hInv
  isEquivariant_and_blowup_of_isStable := by
    intro K _ _ j F V c J hV hInv hI
    exact Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.isEquivariant_normalizedBlowup_of_isStable hB hVar hK hT hBlowupChart c hV hInv hI
  mono_eqv := by
    intro K _ _ j F V W c hWm hVW hInv
    exact hasCoeffsIn_radical_pullback_of_dominates hB hVar hK hT hIcl hCoherentIdeal hMod c hWm hVW hInv

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
