import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExpansionCoeffUniqueOnAdjoin : Prop := ∀ (L G F₁ F₂ : IntermediateField k Ω) (m : ℕ) (b : Fin m → Ω), G = adjoinParams L b →
  ∀ (h₁ : G ≤ F₁) (h₂ : G ≤ F₂) (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂),
  (∀ (f : G) (e : ℕ), (f : Ω) ∈ L → A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)) →
  (∀ (f : G), (f : Ω) ∈ Set.range b → A₁.τ (inclusion h₁ f) = PowerSeries.C (inclusion h₁ f) ∧
    A₂.τ (inclusion h₂ f) = PowerSeries.C (inclusion h₂ f)) →
  ∀ (f : G) (e : ℕ), A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)

def CenterSubalgebraSupAdjoinEq : Prop := ∀ (Sg B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (Sg : Set Ω) = localizationAtCenter (normValuation Ω) B → ∀ S : Set Ω,
  (localizationAtCenterSubalgebra (normValuation Ω) (Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S) : Set Ω) = localizationAtCenter (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S)

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
