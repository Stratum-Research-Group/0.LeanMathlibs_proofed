import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoherenceOfTaylorCoefficientIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TransportOfTaylorMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinatesOnNormalizedBlowups
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem boundaryIdeal_subset_of_mem {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine span_subset_of_subset fun x hx => ?_
  exact Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (R : Subalgebra vk.integer K) : pullback F.X F.π R ⊆ R := by
  apply span_subset_of_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset_of_mem F hR₀ hf)

end TaylorCoefficientIdeals

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
