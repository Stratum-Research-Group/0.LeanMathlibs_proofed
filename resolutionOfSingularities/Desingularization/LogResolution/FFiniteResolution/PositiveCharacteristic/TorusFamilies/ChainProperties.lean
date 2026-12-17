import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainStabilization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem chainProperties_of_preservationProperties (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hMod : ModelProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) : ChainProperties k where
  at_iff := by
    intro K _ _ V m R p hV hR
    exact mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR
  at_ne := by
    intro K _ _ V m R _ hR
    exact exists_mem_at m hR
  at_dom := by
    intro K _ _ V m R S hV hR hS hd
    exact at_eq_of_dominates_of_subset_variety hVar hV subset_rfl m hR hS hd
  at_gen := by
    intro K _ _ V m R ξ hV hR hξ
    exact at_subset_at_of_mem_spec hB hVar hV m hR hξ
  at_rep := by
    intro K _ _ V m R p p' hV hR hp hp'
    exact radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  T_eq := by
    intro K _ _ V m i l
    exact radius_eq_and_numVars_eq hB m i l
  mapsCoeffsInto_of_isMember := by
    intro K _ _ j F V c R p hV hInv hR hp
    exact preserves_and_radius_mem_of_mem hB hVar hK hT hV subset_rfl c hInv hR hp
  word_ex := by
    intro K _ _ j F V c R _ hR
    exact exists_wordAt_of_mem c hR
  word_ok := by
    intro K _ _ j F V c R l hR hl
    exact mem_and_wellFormed_of_wordAt c hR hl
  word_with := by
    intro K _ _ j F V c R p _ hR hp
    exact exists_wordAt_containing c hR hp
  wordAt_eq := by
    intro K _ _ j F V c R S l l' hV hR hRS hl hl' h1 h2 I
    exact Set.Subset.antisymm (coeffSpan_wordExpansion_subset_of_isPresentationWordAt hB hVar hA hV c hR hRS hl' hl h2 h1 I)
      (coeffSpan_wordExpansion_subset_of_isPresentationWordAt hB hVar hA hV c hR hRS hl hl' h1 h2 I)
  keeps_rep := by
    intro K _ _ V m R S p p' I hV hR hRS hp hp'
    exact preserves_and_coefIn_of_mem_at hB hVar hA hV m hR hRS hp hp'
  pi := by
    intro K _ _ j F V W c hWm hVW hInv
    exact inv_pullback_and_coefIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  isEquivariant_and_blowup_of_isStable := by
    intro K _ _ j F V c J hV hInv hI
    exact eqv_and_eqv_normalizedBlowup hB hVar hK hT hNormalizedBlowupProperties c hV hInv hI
  mono_eqv := by
    intro K _ _ j F V W c hWm hVW hInv
    exact hasCoeffsIn_radicalIn_and_isUnitMultiple_of_dominates hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
