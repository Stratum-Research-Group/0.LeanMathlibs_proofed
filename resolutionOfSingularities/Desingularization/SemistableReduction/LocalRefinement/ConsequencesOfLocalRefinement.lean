import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.ResolutionFromLocalRefinement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
namespace Desingularization.SemistableReduction.LocalRefinement
universe u

theorem strongProjectiveResolutionOfValuedFunctionFields_of_localRefinement
    (hII : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
      Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], Desingularization.SemistableReduction.BallPresentations.ToricResolution k) : Desingularization.SemistableReduction.StrongProjectiveResolutionOfValuedFunctionFields.{u} := by
  unfold Desingularization.SemistableReduction.StrongProjectiveResolutionOfValuedFunctionFields
  intro k _ _ p _ _ n hE
  exact Desingularization.SemistableReduction.SchemeModels.resolutionIsoOverRegularLocus_of_localRefinement
    k n (hII k p n hE) (hTR k)

theorem monomialUniformization_and_sncResolution_of_localRefinement
    (hII : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
      Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → Desingularization.SemistableReduction.SchemeModels.LogResolutionIsoOverRegularLocus k n := by
  intro k _ _ p _ _ n hE
  exact Desingularization.SemistableReduction.SchemeModels.logResolutionIsoOverRegularLocus_of_localRefinement k n (hII k p n hE) (hTR k)

theorem monomialUniformization_and_separatedResolution_of_localRefinement
    (hII : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
      Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n)
    (hTR : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n → Desingularization.SemistableReduction.SchemeModels.LogResolutionOfSeparatedFiniteTypeSchemes k n := by
  intro k _ _ p _ _ n hE
  exact Desingularization.SemistableReduction.SchemeModels.logResolutionOfSeparatedFiniteTypeSchemes_of_localRefinement k n (hII k p n hE) (hTR k)

end Desingularization.SemistableReduction.LocalRefinement
