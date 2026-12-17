import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LocalUniformization.ResolutionBasic
import Desingularization.StatementDefinitionsSupplement

open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LocalUniformization

theorem resolutionOfProjectiveVarieties_of_isoOverRegularLocus (k : Type u) [Field k] (n : ℕ) (h : ResolutionIsoOverRegularLocus k n) : ResolutionOfProjectiveVarieties k n := by
  intro X hX hd
  obtain ⟨W, π, U, h1, -⟩ := h X hX hd
  exact ⟨W, π, U, h1⟩

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

end

end Desingularization.LocalUniformization

