import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ChartHenselizationClosed : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg →
  (∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg w C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, w f ≤ 1) ∧ ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S) ∧
  (∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κg w C.R → localHenselization κg w B ⊆ localHenselization κg w C.R) ∧
  ∀ (lam : κg →+* Ω), (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κg, ‖lam c - c‖ ≤ ρ) → (∀ c, lam c ∈ localHenselization κg w C.R) →
    ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κg w C.R → localHenselization lam.fieldRange w B ⊆ localHenselization κg w C.R

def ChartDescendsAlongEmbedding : Prop := ∀ κg : Subfield Ω, ∀ (K : IntermediateField k Ω) (A₁ A₂ : Subalgebra k Ω) (C₂ : ValuationChart w K) (ϑ : K →ₐ[k] Ω)
  (C' : ValuationChart w ϑ.fieldRange),
  (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : K, (c : Ω) ∈ κg → ‖ϑ c - c‖ ≤ ρ) → IsFull w K → IsFull w ϑ.fieldRange → 0 < C'.r → C'.IsCenterOfFiniteType (movedGround κg ϑ) →
  IsAffineModel κg w K A₁ → IsAffineModel κg w K A₂ → (C₂.R : Set Ω) = centerLocalization w A₂ →
  (∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization κg w C₂.R) →
  (∀ f ∈ A₂, f ∈ localHenselization (movedGround κg ϑ) w C'.R) → (∀ f ∈ C₂.R, w f < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) w C'.R) →
  C'.HasMonomialDenominators ((A₁.comap K.val).map ϑ) →
  (∀ i, ∃ a : Fin C'.r → ℤ, C₂.x i / ∏ l, C'.x l ^ a l ∈ localHenselization (movedGround κg ϑ) w C'.R ∧ w (C₂.x i / ∏ l, C'.x l ^ a l) = 1) →
  ∃ C₀ : ValuationChart w K, C₀.IsCenterOfFiniteType κg ∧ C₀.HasMonomialDenominators A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization κg w C₀.R = localHenselization (movedGround κg ϑ) w C'.R ∧
    ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κg w C₀.R ∧ w (C'.x i / C₀.x (Fin.cast hr i)) = 1

end Desingularization.LogResolution.PushedBall
