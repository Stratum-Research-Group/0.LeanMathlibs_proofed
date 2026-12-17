import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.PreimageIdealCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem isCoherentIdealSheaf_closureIdeal {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hCl : IsCoherentClosureOfHorizontal vk)
    (hϖ : ∃ c : k, ((vk c : NNReal) : ℝ) = Real.exp (-1)) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {X : ModelSpace vk K} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) (hρ : IsResidueMap ξ ρ)
    (hne : ξ ≠ ⊤) : IsCoherentIdealSheaf X (closureIdeal ξ) := by
  obtain ⟨c, hc⟩ := hϖ
  have hc1 : c ∈ vk.integer := by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe, hc, NNReal.coe_one]
    exact (Real.exp_lt_one_iff.2 (by norm_num)).le
  have hc0 : (⟨c, hc1⟩ : vk.integer) ≠ 0 := by
    intro h
    have h0 : c = 0 := congrArg Subtype.val h
    rw [h0, map_zero, NNReal.coe_zero] at hc
    exact (Real.exp_pos _).ne hc
  exact hCl K X ξ hX hξX hne ⟨c, hc, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.isHorizontal_of_isResidueMap ξ ρ hρ ⟨c, hc1⟩ hc0⟩

theorem of_normalizationFinite {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hN : NormalizationFinite vk) (hCl : IsCoherentClosureOfHorizontal vk) (hϖ : ∃ c : k, ((vk c : NNReal) : ℝ) = Real.exp (-1)) : NormalizedClosureRestrictionProperties vk := by
  intro K K' _ _ _ _ X ξ ρ hX hξX hρ
  refine ⟨isSeparatedVariety_restrictedSpace hB hV hN hρ hX hξX, fun R' R₁ R₂ hR' h1 h2 => liesOver_unique hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ, fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_span_residueImageSet hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdealSheaf_preimageIdeal hB hV hI hN hρ hX hξX (isCoherentIdealSheaf_closureIdeal hCl hϖ hX hξX hρ) J' hJ,
      fun O hO hOX hOξ => isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := mem_spec_and_isAffineChart_normalization hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => isGeneratedOn_restrictIdeal hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
theorem normalizedClosureRestrictionProperties_of_normalizationFinite {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk) (hCl : IsCoherentClosureOfHorizontal vk)
    (hϖ : ∃ c : k, ((vk c : NNReal) : ℝ) = Real.exp (-1)) : NormalizedClosureRestrictionProperties vk :=
  NormalizedClosureRestrictionProperties.of_normalizationFinite hB hV hI hN hCl hϖ
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
