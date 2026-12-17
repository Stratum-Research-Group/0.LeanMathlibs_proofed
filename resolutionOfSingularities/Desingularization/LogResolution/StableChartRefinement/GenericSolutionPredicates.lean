import Desingularization.LogResolution.StableChartRefinement.GaussNormPreservationStatements
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def ExistsBoundedSolution (Y : PushedValuation X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, additiveSystemValue p (X.ψ t l) id s (normalizedParameter Y) = 0) ∧
  ∀ i, ‖s i‖₊ ≤ Y.ru⁻¹

def ExistsBoundedInverseSolution (Y : PushedValuation X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) ∧ ∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹

def SolutionIsGeneric (Y : PushedValuation X) : Prop := ∀ t (s : Fin X.e → Ω), (∀ l, additiveSystemValue p (X.ψ t l) id s (normalizedParameter Y) = 0) →
  (∀ i, ‖s i‖₊ ≤ Y.ru⁻¹) → IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)

def InverseSolutionIsGeneric (Y : PushedValuation X) : Prop := ∀ t (σ : Fin X.e → Ω),
  (∀ l, additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) → (∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹) →
  IsGaussTuple (normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) σ (fun _ => Y.ru⁻¹)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
