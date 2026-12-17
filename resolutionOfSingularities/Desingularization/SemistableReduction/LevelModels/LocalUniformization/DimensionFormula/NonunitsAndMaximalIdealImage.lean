import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem nonunitsIn_eq_image_maximalIdeal (R : Subalgebra vk.integer K) [IsLocalRing R] :
    nonunitsIn R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f; constructor
  · rintro ⟨hf, h⟩; exact ⟨⟨f, hf⟩, (mem_nonunitsIn_iff_mem_maximalIdeal R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (mem_nonunitsIn_iff_mem_maximalIdeal R x).2 hx

theorem span_image (R : Subalgebra vk.integer K) (T : Set R) :
    span R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold span
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
