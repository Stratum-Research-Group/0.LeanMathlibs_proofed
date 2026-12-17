import Desingularization.SemistableReduction.StableCharts.ChartAdjoin
import Desingularization.SemistableReduction.StableCharts.SecondChartRingHom
import Desingularization.SemistableReduction.StableCharts.ExtensionMapsUnderIsometry
import Desingularization.SemistableReduction.StableCharts.GaussTuplePermutation
import Desingularization.SemistableReduction.StableCharts.OverValuationNorms
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

def IsIsometricOnAdjoinAndInverse (Y : PushedEmbedding X) : Prop := ∀ (t : Fin n) (b : Bool) (S : Subalgebra k Ω),
  (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) → ∀ π, IsPointOfHenselization Y S π → ∀ (q : MvPolynomial (Fin N) K),
    (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) (eval₂ (K.val : K →+* Ω) a q) →
    ‖π f'‖ = ‖eval₂ (restrictQ Y : K →+* Ω) a q‖

theorem isIsometricOnAdjoin_of_isIsometricOnAdjoinAndInverse {Y : PushedEmbedding X} (h : IsIsometricOnAdjoinAndInverse Y) : IsIsometricOnAdjoin Y :=
  fun t S hS π hπ q hq f' hf => h t true S hS π hπ q hq f' (by simpa using hf)

namespace GaussSolutions

noncomputable def normalizedParameter (Y : PushedEmbedding X) : Fin X.e → Ω := fun i => Y.s' i / Y.u

theorem productChartRing_firstChart_le_adjoinTuple (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ (adjoinTuple K a).toSubalgebra :=
  TowerExtensions.GenericShiftDynamics.productChartRing_firstChart_le_secondChart.trans (productChartRing_le_adjoinTuple X)

def TransportAgreesAtBase (Y : PushedEmbedding X) : Prop := ∀ (b : chartSubring X.C₁) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
  X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * normalizedParameter Y i) b = Y.Q f

def CloseExtensionProperty (X : ChartTowerData p K a FF ℓA) : Prop := ∀ P : adjoinTuple K a →ₐ[k] Ω, (∀ x, ‖P x‖ = ‖(x : Ω)‖) →
  ∀ W : productChartRing X.C₁ a →ₐ[k] Ω, X.Close (P.comp (Subalgebra.inclusion (productChartRing_firstChart_le_adjoinTuple X))) W →
  ∃ P₁ : adjoinTuple K a →ₐ[k] Ω, (∀ f : productChartRing X.C₁ a, P₁ ⟨f, productChartRing_firstChart_le_adjoinTuple X f.2⟩ = W f) ∧
    ∀ x : adjoinTuple K a, x ≠ 0 → ‖P₁ x - P x‖ < ‖P x‖

def ExistsGenericSolution (Y : PushedEmbedding X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, evalAdditiveSystem p (X.ψ t l) id s (normalizedParameter Y) = 0) ∧
  (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)

def ExistsGenericSolutionInverse (Y : PushedEmbedding X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, evalAdditiveSystem p (X.ψ t l) (fun z => (FF t).g.symm z) (normalizedParameter Y) σ = 0) ∧ (∀ i, ‖σ i‖₊ ≤ X.ρ) ∧
  IsGaussTuple (normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) σ (fun _ => Y.ru⁻¹)

end GaussSolutions
end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
