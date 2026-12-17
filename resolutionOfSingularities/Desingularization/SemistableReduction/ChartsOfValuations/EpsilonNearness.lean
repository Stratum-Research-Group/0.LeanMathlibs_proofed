import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExpNegEpsMonotoneTendstoOne : Prop :=
  ∀ (K : IntermediateField k Ω), HasLocalMonomialization w K → ∀ C : MonomialChart w K, C.infLogJacobianValuation ≤ 1 ∧
    (∀ C', C.IsDominatedBy C' → C.infLogJacobianValuation ≤ C'.infLogJacobianValuation) ∧ (IsFullValuation w K → 0 < C.infLogJacobianValuation) ∧
    (IsFullValuation w K → ∀ θ : ℝ≥0, θ < 1 → ∃ C', C.IsDominatedBy C' ∧ θ < C'.infLogJacobianValuation)

end Desingularization.SemistableReduction.Charts
