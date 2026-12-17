import Desingularization.LogResolution.ValuationCharts.ProductCharts
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExpNegEpsProperties : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), HasLocalMonomialization κ w K → ∀ C : ValuationChart w K, C.IsCenterOfFiniteType κ →
  C.infLogJacobianNorm ≤ 1 ∧ (∀ C', C.IsDominatedBy C' → C.infLogJacobianNorm ≤ C'.infLogJacobianNorm) ∧ (IsFull w K → 0 < C.infLogJacobianNorm) ∧
  (IsFull w K → ∀ θ : ℝ≥0, θ < 1 → ∃ C', C.IsDominatedBy C' ∧ θ < C'.infLogJacobianNorm)

end Desingularization.LogResolution.LocalUniformizationCharts
