import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def ExistsRefinedSecondChart : Prop := ∀ (Z : GaussExtension Y), IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  IsGaussTuple (normValuation Ω) K.val (allGaussVars Z) (Fin.cons Y.ru Z.r) → ∀ A₂ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ →
  ∀ Ψ : Finset ((Fin X.C₂.r → ℤ) × (Fin (Z.m + 1) → ℤ)),
  ∃ (C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω), Specialization.IsProductChart Z A₂ C₂' A₂' ∧
    (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) ∧
    ∀ q ∈ Ψ, C₂'.IsAdaptedMonomial ((∏ j, X.C₂.x j ^ q.1 j) * ∏ l, allGaussVars Z l ^ q.2 l)

end ChartDynamics
end Desingularization.LogResolution.PushedBall
