import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SpecializationChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def ExistsProductChartOfMonomials : Prop := ∀ (Z : LaterGaussExtension Y), LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  IsGaussTuple (normValuation Ω) K.val (parameterAndGaussVariables Z) (Fin.cons Y.ru Z.r) → ∀ A₂ : Subalgebra k Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ →
  ∀ Ψ : Finset ((Fin X.C₂.r → ℤ) × (Fin (Z.m + 1) → ℤ)),
  ∃ (C₂' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω), Specialization.IsProductChart Z A₂ C₂' A₂' ∧
    (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (parameterAndGaussVariables Z) ∪ Set.range C₂'.x ∪ Z₁))) ∧
    ∀ q ∈ Ψ, C₂'.IsAdaptedMonomial ((∏ j, X.C₂.x j ^ q.1 j) * ∏ l, parameterAndGaussVariables Z l ^ q.2 l)

end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
