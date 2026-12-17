import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InfSubmoduleApproximation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem nonunitsIn_eq_span_closureIdeal (hB : SpecLocalizationProperties vk) {ξ R : Subalgebra vk.integer K} (hξl : IsLocalSubalgebra ξ) (hξR : ξ ∈ spec R) (hRξ : R ≤ ξ) :
    nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (closureIdeal ξ R) := by
  apply Set.eq_of_subset_of_subset
  · intro f hf
    obtain ⟨a, haR, s, hsR, hsU, rfl⟩ := (hB.spec_iff.1 hξR).2.2 f hf.1
    have ha : a ∈ closureIdeal ξ R := by
      refine (mem_closureIdeal_iff hRξ).2 ⟨haR, ?_⟩
      have e1 : a = s * (a / s) := by field_simp [hsU.2.1]
      rw [e1]; exact mul_mem_nonunitsIn (hRξ hsR) hf
    have := (Submodule.span ξ (closureIdeal ξ R)).smul_mem (⟨s⁻¹, hsU.2.2⟩ : ξ) (Submodule.subset_span ha)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rwa [div_eq_inv_mul]
  · exact fun f hf => mem_nonunitsIn_of_mem_span_nonunitsIn hξl f (Submodule.span_mono (fun z hz => ((mem_closureIdeal_iff hRξ).1 hz).2) hf)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
