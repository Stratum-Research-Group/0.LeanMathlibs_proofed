import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Toroidalization.GoodModelOfRelativeResolution
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormRange
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TrivialPresentationChain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem existsTrivialGradingFrameOfVariety : ExistsTrivialGradingFrameOfVariety.{u} := by
  intro p _ kk _ _ _ g K _ _ X _ hV hh
  obtain ⟨s, -, -, hch, hW⟩ := hV.1
  refine ⟨{ X := X, G := Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading, π := groundConstantIdealOnBase g K, var := hV, inv := ?_, idl := ?_,
            πinv := Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading_isHomogeneousIdeal_span X _ (FieldOfDefinition.algebraMap_uniformizer_mem g), reg := ?_, ϖ := g.π, nrm := g.nrm, const := fun _ _ => rfl },
    rfl, rfl, fun R _ => ⟨_, rfl⟩⟩
  · intro R hR
    have hR' : R ∈ ⋃ A ∈ s, spec A := hW ▸ hR
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    refine ⟨A, hch A hA, Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading_isHomogeneousSubalgebra A, hRA, ?_⟩
    rw [hW]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  · intro A _ _
    exact ⟨{algebraMap g.Eb K g.π}, Set.finite_singleton _, Set.singleton_subset_iff.2 (FieldOfDefinition.algebraMap_uniformizer_mem g A),
      ⟨_, rfl, FieldOfDefinition.algebraMap_uniformizer_ne_zero g⟩, fun _ _ => rfl⟩
  · intro R hR h1
    refine hh R hR fun hv => hv.2 ⟨FieldOfDefinition.algebraMap_uniformizer_mem g R, FieldOfDefinition.algebraMap_uniformizer_ne_zero g, ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : (a : K) * algebraMap g.Eb K g.π = 1 := ha
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact a.2

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
