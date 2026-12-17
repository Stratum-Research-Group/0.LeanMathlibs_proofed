import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace AdjoinParams
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem essFiniteType_adjoinParams {F : IntermediateField k Ω} (hF : Algebra.EssFiniteType k F) {N : ℕ} (a : Fin N → Ω) :
    Algebra.EssFiniteType k (adjoinParams F a) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hF ⊢
  obtain ⟨t, ht⟩ := hF
  refine ⟨t ∪ Finset.univ.image a, ?_⟩
  rw [Finset.coe_union, IntermediateField.adjoin_union, ht]
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]

end AdjoinParams
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
