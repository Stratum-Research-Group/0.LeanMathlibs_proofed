import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentationChains
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableNormalizedBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.presentationChainWordProperties_of_torusPresentations (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hNormalizedBlowupChartDescription : NormalizedBlowupChartDescription k) (hMod : NormalizedBlowupModelProperties k)
    (hA : CoeffSpanProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k where
  at_iff := by
    intro K _ _ V m R p hV hR
    exact mem_presentationsAt_iff hB hVar hV subset_rfl m hR
  at_ne := by
    intro K _ _ V m R _ hR
    exact presentationsAt_nonempty m hR
  at_dom := by
    intro K _ _ V m R S hV hR hS hd
    exact presentationsAt_eq_of_dominates hVar hV subset_rfl m hR hS hd
  at_gen := by
    intro K _ _ V m R ξ hV hR hξ
    exact presentationsAt_subset_of_mem_spec hB hVar hV m hR hξ
  at_rep := by
    intro K _ _ V m R p p' hV hR hp hp'
    exact exists_reparametrization_of_mem_presentationsAt hB hVar hV m hR hp hp'
  T_eq := by
    intro K _ _ V m i l
    exact radius_eq_and_numVars_eq hB m i l
  mapsCoeffsInto_of_isMember := by
    intro K _ _ j F V c R p hV hInv hR hp
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_isMember hB hVar hK hT hV subset_rfl c hInv hR hp
  word_ex := by
    intro K _ _ j F V c R _ hR
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.exists_isPresentationWordAt c hR
  word_ok := by
    intro K _ _ j F V c R l hR hl
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isMember_and_pairwise_of_isPresentationWordAt c hR hl
  word_with := by
    intro K _ _ j F V c R p _ hR hp
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.exists_isPresentationWordAt_mem c hR hp
  wordAt_eq := by
    intro K _ _ j F V c R S l l' hV hR hRS hl hl' h1 h2 I
    exact Set.Subset.antisymm (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.coeffSpan_composeList_subset hB hVar hA hV c hR hRS hl' hl h2 h1 I)
      (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.coeffSpan_composeList_subset hB hVar hA hV c hR hRS hl hl' h1 h2 I)
  keeps_rep := by
    intro K _ _ V m R S p p' I hV hR hRS hp hp'
    exact preservesCoeffs_span_congr_of_mem_presentationsAt hB hVar hA hV m hR hRS hp hp'
  pi := by
    intro K _ _ j F V W c hWm hVW hInv
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isStable_pullback_and_mapsToUnitMultiple hB hVar hK hT hIcl hCoherentIdealProperties hMod c hWm hVW hInv
  eqv_of_inv_blowup := by
    intro K _ _ j F V c J hV hInv hI
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isEquivariant_normalizedBlowup_of_isStable hB hVar hK hT hNormalizedBlowupChartDescription c hV hInv hI
  mono_eqv := by
    intro K _ _ j F V W c hWm hVW hInv
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.hasCoeffsIn_radical_and_mapsToUnitMultiple_of_dominates hB hVar hK hT hIcl hCoherentIdealProperties hMod c hWm hVW hInv

end Desingularization.SemistableReduction.BallFamilies
