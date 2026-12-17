import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GoodModelsOfTrivialFrame
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TrivialPresentationChain
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FiniteSubfieldCorrespondence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem algebraMap_uniformizer_mem_subalgebra {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (A : Subalgebra g.vE.integer K) :
    algebraMap g.Eb K g.π ∈ A :=
  A.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)

theorem uniformizer_ne_zero {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] : algebraMap g.Eb K g.π ≠ 0 :=
  (map_ne_zero _).2 g.π_ne

theorem existsTrivialFrameOfVariety : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsTrivialFrameOfVariety.{u} := by
  intro p _ kk _ _ _ g K _ _ X _ hV hh
  obtain ⟨s, -, -, hch, hW⟩ := hV.1
  refine ⟨{ X := X, G := Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading, π := Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K, var := hV, inv := ?_, idl := ?_,
            πinv := Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading_isHomogeneousIdeal_span X _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem_subalgebra g), reg := ?_, ϖ := g.π, nrm := g.nrm, const := fun _ _ => rfl },
    rfl, rfl, fun R _ => ⟨_, rfl⟩⟩
  · intro R hR
    have hR' : R ∈ ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := hW ▸ hR
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    refine ⟨A, hch A hA, Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialTorusGrading_isHomogeneousSubalgebra A, hRA, ?_⟩
    rw [hW]
    exact Set.subset_biUnion_of_mem (u := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec) hA
  · intro A _ _
    exact ⟨{algebraMap g.Eb K g.π}, Set.finite_singleton _, Set.singleton_subset_iff.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem_subalgebra g A),
      ⟨_, rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_ne_zero g⟩, fun _ _ => rfl⟩
  · intro R hR h1
    refine hh R hR fun hv => hv.2 ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem_subalgebra g R, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_ne_zero g, ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : (a : K) * algebraMap g.Eb K g.π = 1 := ha
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact a.2

theorem exists_isFieldOfDefinition {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) :
    ∃ K₀ : Subfield K, Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE K₀ := by
  obtain ⟨s, hs⟩ := hF
  have h1 : Algebra.EssFiniteType g.Eb K := IntermediateField.fg_top_iff.1 ⟨s, hs⟩
  obtain ⟨L⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K h1
  exact ⟨_, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm Desingularization.SemistableReduction.LevelSubrings.existsForm) kk g K).1 L⟩

theorem existsEmptyPresentationChain : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsEmptyPresentationChain.{u} := by
  intro p _ kk _ _ _ g K _ _ hF F
  exact ⟨Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialPresentationChain F (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isFieldOfDefinition g K hF), rfl⟩

theorem existsLogCoordinateBlowup_of_existsIdealWithLogCoordinates (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIdealWithLogCoordinatesOfExtension.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogCoordinateBlowupOfExtensionProperty.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodModelsExist_of_frameOfVariety Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsTrivialFrameOfVariety Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsEmptyPresentationChain h3

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
