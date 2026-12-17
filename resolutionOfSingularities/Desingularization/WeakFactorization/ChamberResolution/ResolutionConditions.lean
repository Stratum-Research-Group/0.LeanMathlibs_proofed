import Desingularization.WeakFactorization.ChamberResolution.ChamberSpaceAsBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations

universe u

def ResolutionIsBlowupAwayFromDivisor : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  WallDivisorIdealIsIdeal.{u} → NormalizedChartsExist.{u} → ChamberChartExists.{u} →
  ∀ (F : GradedExtension k K L) (C : Chamber F) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I),
  (Wd.minus = C ∨ Wd.plus = C) → ∀ (V : _root_.Desingularization.LogRegularModels.Model k K) (m : _root_.Desingularization.LogRegularModels.IdealSheaf k K), IsResolution F C V m →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space J ∧ V = _root_.Desingularization.LogRegularModels.normalizedBlowup C.space J ∧
    ∀ R0 ∈ C.space, (∀ A ∈ C.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R → (1 : L) ∈ C.boundary R) → (1 : K) ∈ J R0

def ResolutionTrivialOfDegreeOneUnit : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  WallDivisorIdealIsIdeal.{u} → NormalizedChartsExist.{u} → ChamberChartExists.{u} →
  ∀ (F : GradedExtension k K L) (C : Chamber F) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I),
  (Wd.minus = C ∨ Wd.plus = C) → ∀ (V : _root_.Desingularization.LogRegularModels.Model k K) (m : _root_.Desingularization.LogRegularModels.IdealSheaf k K), IsResolution F C V m →
  (∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) → V = C.space

end Desingularization.WeakFactorization.ChamberResolution
