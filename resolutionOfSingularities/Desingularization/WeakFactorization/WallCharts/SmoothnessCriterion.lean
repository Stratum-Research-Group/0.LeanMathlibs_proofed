import Desingularization.WeakFactorization.WallCharts.BaseFieldCase
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
universe u

def SmoothnessCriterion (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] (C : ToricChart k K) (R0 A0 : Subalgebra k K) (c' : ℕ) (v' : Fin c' → K),
    Desingularization.LogRegularModels.IsAffineChart A0 → R0 ∈ Desingularization.LogRegularModels.spec A0 →
    (∀ m ∈ C.exponentCone, C.weight m = 0 → C.monomial m ∈ R0) → (∀ j, v' j ∈ R0) →
    _root_.Desingularization.LogRegularModels.nonUnits R0 = _root_.Desingularization.LogRegularModels.spanIn R0 ({f | ∃ m ∈ C.exponentCone, C.weight m = 0 ∧ m ≠ 0 ∧ f = C.monomial m} ∪ Set.range v') →
    (∃ a ∈ C.exponentCone, C.weight a = 0 ∧ ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 < a i) →
    (∃ m, C.weight m = 1) →
    (∀ (d : ℕ) (W : Fin d → K), _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W → Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.IsResidueSeparating R0 W →
      Algebra.trdeg k K = ((C.dim - 1 + c' + d : ℕ) : Cardinal)) →
    C.IsSmoothAt R0

end Desingularization.WeakFactorization.WallCharts
