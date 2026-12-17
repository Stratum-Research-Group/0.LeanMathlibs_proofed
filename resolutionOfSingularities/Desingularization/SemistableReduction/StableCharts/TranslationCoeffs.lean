import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def TranslationCoeffsDeterminedByAdjoin : Prop := ∀ (L G F₁ F₂ : IntermediateField k Ω) (m : ℕ) (b : Fin m → Ω), G = adjoinTuple L b →
  ∀ (h₁ : G ≤ F₁) (h₂ : G ≤ F₂) (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂),
  (∀ (f : G) (e : ℕ), (f : Ω) ∈ L → A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)) →
  (∀ (f : G), (f : Ω) ∈ Set.range b → A₁.τ (inclusion h₁ f) = PowerSeries.C (inclusion h₁ f) ∧
    A₂.τ (inclusion h₂ f) = PowerSeries.C (inclusion h₂ f)) →
  ∀ (f : G) (e : ℕ), A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)

def LocalizationAtCenterSupAdjoinEq : Prop := ∀ (Sg B : Subalgebra k Ω), (Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B → ∀ S : Set Ω,
  (localizationAtCenterSubalgebra (normValuation Ω) (Sg ⊔ Algebra.adjoin k S) : Set Ω) = localizationSetAtCenter (normValuation Ω) (B ⊔ Algebra.adjoin k S)

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
