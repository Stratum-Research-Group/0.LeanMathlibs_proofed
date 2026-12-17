import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem closureIdeal_isGeneratedOn (hI : IdealSheafProperties vk) {W : ModelSpace vk K} {ξ : Subalgebra vk.integer K} (hid : IsCoherentIdealSheaf W (closureIdeal ξ))
    {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) (hOW : spec O ⊆ W) (hOξ : O ≤ ξ) (hξO : ξ ∈ spec O) :
    IsGeneratedOn O (closureIdeal ξ) (closureIdeal ξ O) := by
  obtain ⟨S, -, hSO, -, hgen⟩ := hid O hO hOW
  have h := (hI.sec_gen (J := closureIdeal ξ) (S := S) ⟨hSO, hgen⟩).2
  have e : sections O (closureIdeal ξ) = closureIdeal ξ O := by
    ext f; constructor
    · rintro ⟨hfO, hall⟩; exact ⟨hfO, fun _ => (hall ξ hξO).2 le_rfl⟩
    · rintro ⟨hfO, hf⟩; exact ⟨hfO, fun R hR => ⟨le_of_mem_spec hR hfO, fun _ => hf hOξ⟩⟩
  rw [← e]; exact h

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_normalization_residueImage {O ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {f : K} (hfO : f ∈ O) (hf : f ∈ ξ) :
    ρ ⟨f, hf⟩ ∈ GlobalPrincipalization.normalization (residueImage ρ O) :=
  le_normalization _ (Subalgebra.mem_map.2 ⟨⟨f, hf⟩, hfO, rfl⟩)

end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
