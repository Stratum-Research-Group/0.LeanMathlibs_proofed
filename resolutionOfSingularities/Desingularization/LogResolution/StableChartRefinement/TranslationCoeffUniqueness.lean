import Desingularization.LogResolution.StableChartRefinement.FlowExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def TranslationCoeffsUniqueOnAdjoin : Prop := ∀ (L G F₁ F₂ : IntermediateField k Ω) (m : ℕ) (b : Fin m → Ω), G = adjoinTuple L b →
  ∀ (h₁ : G ≤ F₁) (h₂ : G ≤ F₂) (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂),
  (∀ (f : G) (e : ℕ), (f : Ω) ∈ L → A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)) →
  (∀ (f : G), (f : Ω) ∈ Set.range b → A₁.τ (inclusion h₁ f) = PowerSeries.C (inclusion h₁ f) ∧
    A₂.τ (inclusion h₂ f) = PowerSeries.C (inclusion h₂ f)) →
  ∀ (f : G) (e : ℕ), A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f)

def CenterSupAdjoinEqCenter : Prop := ∀ (Sg B : Subalgebra k Ω), (Sg : Set Ω) = centerLocalization (normValuation Ω) B → ∀ S : Set Ω,
  (centerSubalgebra (normValuation Ω) (Sg ⊔ Algebra.adjoin k S) : Set Ω) = centerLocalization (normValuation Ω) (B ⊔ Algebra.adjoin k S)

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
