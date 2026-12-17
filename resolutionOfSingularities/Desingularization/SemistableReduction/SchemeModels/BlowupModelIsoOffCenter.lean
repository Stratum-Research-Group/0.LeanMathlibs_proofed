import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.AgreementWithBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

theorem existsBlowupModelIsoOffCenter (k : Type u) [Field k] (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k := by
  intro K _ _ S _ M I hI
  have : LocallyOfFiniteType M.s := M.ft
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  obtain ⟨S', f, hf⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf S I
  have hsupp : (I.support : Set S) ≠ Set.univ := fun h => by
    have hg : genericPoint S ∈ (I.support : Set S) := h ▸ Set.mem_univ _
    exact ModelsOfBirational.genericPoint_not_mem_support hI hg
  obtain ⟨hS', U, hU, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict S S' f I hf hsupp
  have := hS'
  have := hiso
  have : IsProper f := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hdom := ModelsOfBirational.dominates_modelOfBirational M f U hU
  refine ⟨S', hS', ModelsOfBirational.modelOfBirational M f U hU, f, inferInstance,
    ModelsOfBirational.compat_modelOfBirational M f U hU,
    Set.Subset.antisymm
      (ModelsOfBirational.space_modelOfBirational_subset_blowup M f U hU hDU hPL I hf)
      (ModelsOfBirational.blowup_subset_space_modelOfBirational M f U hU hDU hPL I hf),
    hdom, fun x' => ?_,
    fun x' h1 => ModelsOfBirational.stalkSubalgebra_modelOfBirational_eq_of_one_mem M f U hU hDU hPL I hf x' h1,
    fun V hV => ModelsOfBirational.isIso_restrict_of_one_mem M f hDU hPL I hf V hV⟩
  obtain ⟨t, -, -, hsp⟩ := ModelsOfBirational.exists_generator_modelOfBirational M f U hU hDU hPL I hf x'
  refine ⟨t, ?_⟩
  rw [Domination.pullback_eq_spanIn_of_dominates M hDU (hPL K S' _ x') (hdom x')]
  exact hsp

end Desingularization.SemistableReduction.SchemeModels
