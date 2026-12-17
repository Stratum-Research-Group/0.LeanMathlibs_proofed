import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels
universe u

theorem exists_mul_eq_of_specializes {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
    {w' w : S} (h : w' ⤳ w) {r : K} (hr : r ∈ M.stalkSubalgebra w') :
    ∃ a ∈ M.stalkSubalgebra w, ∃ t ∈ M.stalkSubalgebra w, _root_.Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra w') t ∧ r * t = a := by
  obtain ⟨b, rfl⟩ := (AffineCharts.mem_stalkSubalgebra M).1 hr
  obtain ⟨U, hU, hwU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show w ∈ (⊤ : S.Opens) from trivial)
  have hw'U : w' ∈ U := h.mem_open U.isOpen hwU
  have key : ∀ x : Γ(S, U), AffineCharts.stalkToField M w (S.presheaf.germ U w hwU x) =
      AffineCharts.stalkToField M w' (S.presheaf.germ U w' hw'U x) := by
    intro x
    rw [AffineCharts.stalkToField_germ, AffineCharts.stalkToField_germ]
  obtain ⟨c, t, ht, hct⟩ := Normalization.exists_mul_germ_eq_germ hU hw'U b
  refine ⟨AffineCharts.stalkToField M w (S.presheaf.germ U w hwU c),
    ModelsOfBirational.stalkToField_mem_stalkSubalgebra M w _,
    AffineCharts.stalkToField M w (S.presheaf.germ U w hwU t),
    ModelsOfBirational.stalkToField_mem_stalkSubalgebra M w _, ?_, ?_⟩
  · rw [key]
    exact (StalkSpecialization.isUnit_iff_isUnit_stalkToField M w' _).1 ht
  · rw [key, key, ← map_mul, hct]

end Desingularization.LogResolution.RegularSystemMonomials
