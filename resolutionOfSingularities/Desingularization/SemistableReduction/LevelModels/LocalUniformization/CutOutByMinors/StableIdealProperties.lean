import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StrictlyStableIdealOperations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
universe u

theorem stableIdealProperties_of_torusPresentationProperties {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk)
    (hIc : IntegralClosureOfIdealProperties vk) (hM : ModelProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (hStableIdealBasicProperties : GlobalPrincipalization.StableIdealBasicProperties vk) : StrictlyStablePropertiesCoherentRadicalClosure vk := by
  intro A
  refine ⟨fun J hJ hc hs => isStableIdeal_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => isStrictlyStable_integralClosure_radical hB hV hI hIc hM hK hT hStableIdealBasicProperties A J h,
    fun J hJ => isStrictlyStable_of_isStableIdeal hT A hJ.1 fun R hR => (integralClosure_eq_of_principal hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => isStrictlyStable_mul_add_pow hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => mapsCoeffsInto_span hK p.τ (mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp)
      (mapsCoeffsInto_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ _ hπ => (hI.closure A.F.var hξ (by rintro rfl; exact hπ (one_mem_boundaryIdeal_top hV A))).1,
    fun J hJ hs => ⟨isHomogeneousIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => mem_radical_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP : IsCoherentIdealSheaf A.variety (idealPow A.F.π M) := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine isStableIdeal_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (isStrictlyStable_mul_add_pow hB hV hK hT A J _ hs ((isStrictlyStable_mul_add_pow hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
