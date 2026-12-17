import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsToricRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.IsMonomial ψ) → ∀ δ : ℝ≥0, δ < 1 →
    ∃ C' : ValuationChart w K, C.IsRefinedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧
      (∃ (e : Fin C.r ≃ Fin C'.r) (γ : Fin C.r → k) (γ₀ : k),
        (∀ i, γ i ≠ 0 ∧ w (algebraMap k Ω (γ i)) ≤ 1 ∧ C.x i = algebraMap k Ω (γ i) * C'.x (e i)) ∧
        γ₀ ≠ 0 ∧ w (algebraMap k Ω γ₀) ≤ 1 ∧ C.x0 = algebraMap k Ω γ₀ * C'.x0) ∧
      (∀ i, δ ≤ w (C'.x i)) ∧ δ ≤ w C'.x0 ∧ C'.HasParameters C'.x C.y ∧ C'.HasResidueCoordinates C.W ∧
      C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert C'.x0 (Set.range C'.x)))

def ChartExtendsAlongHenselRoot : Prop :=
  ∀ (K K' : IntermediateField k Ω) (C : ValuationChart w K) (G : Polynomial Ω) (θ₀ θ : Ω), K' = K ⊔ k⟮θ⟯ →
    IsHenselRoot w C.R G θ₀ θ →
    ∃ C' : ValuationChart w K', C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) ∧ C'.HasParameters C.x C.y ∧ C'.HasResidueCoordinates C.W ∧
      C'.HasPiAndComplementaryParameter C.π C.x0 ∧ (∀ f ∈ K, f ∈ C'.R ↔ f ∈ C.R) ∧ (∀ f, C.IsMonomial f → C'.IsMonomial f) ∧
      (∀ f, C.IsGroundMaximalIdealMultiple f → C'.IsGroundMaximalIdealMultiple f) ∧ ∀ A, C.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})

def DescentChartOfMinDegree : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω), K ≤ K' →
    (∀ f ∈ A, f ∈ K) → IsBetweenFGAndLocalizationAtCenter w A → IsHenselRoot w A G θ₀ θ → G.natDegree ≤ (minpoly K θ).natDegree →
    ∀ C' : ValuationChart w K', C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) → C'.IsGroundMaximalIdealMultiple (G.eval θ₀) →
    ∃ C : ValuationChart w K, C.IsDescentOf C' A θ

def AscendsAlongHenselRootAdjoin : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
    Algebra.EssFiniteType k K → (∀ f ∈ A, f ∈ K) → (∀ f ∈ A, w f ≤ 1) → IsHenselRoot w A G θ₀ θ →
    HasMonomialLocalUniformization w K → HasMonomialLocalUniformization w (K ⊔ k⟮θ⟯)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
