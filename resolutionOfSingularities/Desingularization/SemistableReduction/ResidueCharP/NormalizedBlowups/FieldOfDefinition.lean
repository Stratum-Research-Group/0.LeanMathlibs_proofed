import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormRange
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TrivialPresentationChain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem FieldOfDefinition.algebraMap_uniformizer_mem {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (A : Subalgebra g.vE.integer K) :
    algebraMap g.Eb K g.π ∈ A :=
  A.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)

theorem FieldOfDefinition.algebraMap_uniformizer_ne_zero {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] : algebraMap g.Eb K g.π ≠ 0 :=
  (map_ne_zero _).2 g.π_ne

theorem FieldOfDefinition.essFiniteType_of_isFunctionField {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (hF : IsFunctionField g K) :
    Algebra.EssFiniteType g.Eb K := by
  obtain ⟨s, hs⟩ := hF
  exact IntermediateField.fg_top_iff.1 ⟨s, hs⟩

end Desingularization.SemistableReduction.LevelIdeals
