import Desingularization.SemistableReduction.StableCharts.CloseExtensionProperty
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

def ExistsSmallSolution (Y : PushedEmbedding X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, evalAdditiveSystem p (X.ψ t l) id s (normalizedParameter Y) = 0) ∧
  ∀ i, ‖s i‖₊ ≤ Y.ru⁻¹

def ExistsSmallSolutionSymm (Y : PushedEmbedding X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, evalAdditiveSystem p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) ∧ ∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹

def SolutionsGaussOverImage (Y : PushedEmbedding X) : Prop := ∀ t (s : Fin X.e → Ω), (∀ l, evalAdditiveSystem p (X.ψ t l) id s (normalizedParameter Y) = 0) →
  (∀ i, ‖s i‖₊ ≤ Y.ru⁻¹) → IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)

def SolutionsGaussOverSymmImage (Y : PushedEmbedding X) : Prop := ∀ t (σ : Fin X.e → Ω),
  (∀ l, evalAdditiveSystem p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) → (∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹) →
  IsGaussTuple (normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) σ (fun _ => Y.ru⁻¹)

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
