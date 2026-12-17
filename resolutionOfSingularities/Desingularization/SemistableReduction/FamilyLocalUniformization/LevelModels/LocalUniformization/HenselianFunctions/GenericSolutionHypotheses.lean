import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartRingAdjoin
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTwoRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionCompIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTuplePermutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationPreservingExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

def FamilyAndInversePreserveGaussNorm (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ (t : Fin n) (b : Bool) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω),
  (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) → ∀ π, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π → ∀ (q : MvPolynomial (Fin N) K),
    (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) (eval₂ (K.val : K →+* Ω) a q) →
    ‖π f'‖ = ‖eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q‖

theorem familyPreservesGaussNorm_of_familyAndInverse {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyAndInversePreserveGaussNorm Y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y :=
  fun t S hS π hπ q hq f' hf => h t true S hS π hπ q hq f' (by simpa using hf)

namespace GenericSolutions

noncomputable def normalizedParameter (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Fin X.e → Ω := fun i => Y.s' i / Y.u

theorem productChartRing_firstChart_le_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X)

def PointEqTransitionAtBase (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
  X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i) b = Y.Q f

def ExtendsCloseToIsometric (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : Prop := ∀ P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω, (∀ x, ‖P x‖ = ‖(x : Ω)‖) →
  ∀ W : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, X.Close ((P.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_adjoinParams X))) W →
  ∃ P₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω, (∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, P₁ ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_adjoinParams X f.2⟩ = W f) ∧
    ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a, x ≠ 0 → ‖P₁ x - P x‖ < ‖P x‖

def ExistsGenericSolution (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) id s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) = 0) ∧
  (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val) s (fun _ => Y.ru⁻¹)

def ExistsGenericInverseSolution (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ = 0) ∧ (∀ i, ‖σ i‖₊ ≤ X.ρ) ∧
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val) σ (fun _ => Y.ru⁻¹)

end GenericSolutions
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
