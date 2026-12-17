import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.StableNearUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem eq_spanIn_one_of_one_mem_boundaryIdeal (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) {R} (hR : R ∈ A.variety) (h1 : (1 : A.K) ∈ A.boundaryIdeal R) :
    J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {1} := by
  obtain ⟨n, hn⟩ := (hJ.2.2 R hR h1).2
  rw [one_pow, span_apply_eq_of_isCoherentIdealSheaf A.F.inv hJ.1 hR] at hn
  rw [span_one]
  apply Set.Subset.antisymm (apply_subset_of_isCoherentIdealSheaf A.F.inv hJ.1 hR)
  intro x hx
  rw [← span_apply_eq_of_isCoherentIdealSheaf A.F.inv hJ.1 hR]
  have hmem : (⟨x, hx⟩ : R) • (1 : A.K) ∈ Submodule.span R (J R) := smul_mem _ _ (subset_span hn)
  simpa [Subalgebra.smul_def, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span] using hmem

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
