import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionHypotheses
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

def ExistsBoundedSolution (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t, ∃ s : Fin X.e → Ω, (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) id s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) = 0) ∧
  ∀ i, ‖s i‖₊ ≤ Y.ru⁻¹

def ExistsBoundedInverseSolution (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t, ∃ σ : Fin X.e → Ω,
  (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ = 0) ∧ ∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹

def SolutionsGeneric (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t (s : Fin X.e → Ω), (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) id s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) = 0) →
  (∀ i, ‖s i‖₊ ≤ Y.ru⁻¹) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val) s (fun _ => Y.ru⁻¹)

def InverseSolutionsGeneric (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ t (σ : Fin X.e → Ω),
  (∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) (fun z => (FF t).g.symm z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ = 0) → (∀ i, ‖σ i‖₊ ≤ Y.ru⁻¹) →
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (((FF t).g.symm : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val) σ (fun _ => Y.ru⁻¹)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
