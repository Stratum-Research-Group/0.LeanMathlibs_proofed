import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def HenselizationHasPrimitiveHenselRoot : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (s : Finset Ω), (↑s : Set Ω) ⊆ localHenselization w C.R →
  ∃ (G : Polynomial Ω) (θ₀ θ : Ω), IsHenselRoot w C.R G θ₀ θ ∧ K ⊔ adjoin k (↑s : Set Ω) = K ⊔ k⟮θ⟯ ∧
    G.natDegree ≤ (minpoly K θ).natDegree ∧
    ∀ f ∈ K ⊔ k⟮θ⟯, f ∈ localHenselization w C.R → f ∈ localizationAtCenter w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ})

def ChartHenselizationIsLocalIdempotent : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
  (∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω, (S : Set Ω) = localHenselization w C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, w f ≤ 1) ∧ ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S) ∧
  ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω, (B : Set Ω) ⊆ localHenselization w C.R → localHenselization w B ⊆ localHenselization w C.R

def ChartDescendsAlongEmbedding : Prop := ∀ (K : IntermediateField k Ω) (A₁ A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (C₂ : ValuationChart w K) (ϑ : K →ₐ[k] Ω)
  (C' : ValuationChart w ϑ.fieldRange), IsAffineModel w K A₁ → IsAffineModel w K A₂ → (C₂.R : Set Ω) = localizationAtCenter w A₂ →
  (∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization w C₂.R) →
  (∀ f ∈ A₂, f ∈ localHenselization w C'.R) → ((∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization w C'.R, C₂.x0 = algebraMap k Ω ϖ * g) ∧
    (∀ i, ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization w C'.R, C₂.x i = algebraMap k Ω ϖ * g) ∧
    (∀ j, ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization w C'.R, C₂.y j = algebraMap k Ω ϖ * g)) →
  C'.HasMonomialDenominatorsOver ((A₁.comap (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) ϑ)) →
  (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ a : Fin C'.r → ℤ, C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l) ∈ localHenselization w C'.R ∧
    w (C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l)) = 1) →
  ∃ C₀ : ValuationChart w K, C₀.HasMonomialDenominatorsOver A₂ ∧ C₂.IsRefinedBy C₀ ∧ localHenselization w C₀.R = localHenselization w C'.R ∧
    ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization w C₀.R ∧ w (C'.x i / C₀.x (Fin.cast hr i)) = 1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
