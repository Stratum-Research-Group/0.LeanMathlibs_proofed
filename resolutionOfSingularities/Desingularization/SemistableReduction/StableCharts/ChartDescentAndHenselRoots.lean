import Desingularization.SemistableReduction.StableCharts.StableCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def PrimitiveHenselRootExists : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (s : Finset Ω), (↑s : Set Ω) ⊆ localHenselization w C.R →
  ∃ (G : Polynomial Ω) (θ₀ θ : Ω), IsHenselianRoot w C.R G θ₀ θ ∧ K ⊔ adjoin k (↑s : Set Ω) = K ⊔ k⟮θ⟯ ∧
    G.natDegree ≤ (minpoly K θ).natDegree ∧
    ∀ f ∈ K ⊔ k⟮θ⟯, f ∈ localHenselization w C.R → f ∈ localizationSetAtCenter w (C.R ⊔ Algebra.adjoin k {θ})

def ChartHenselizationClosed : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart w K),
  (∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization w C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, w f ≤ 1) ∧ ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S) ∧
  ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization w C.R → localHenselization w B ⊆ localHenselization w C.R

def ExistsChartDescent : Prop := ∀ (K : IntermediateField k Ω) (A₁ A₂ : Subalgebra k Ω) (C₂ : MonomialChart w K) (ϑ : K →ₐ[k] Ω)
  (C' : MonomialChart w ϑ.fieldRange), IsAffineModel w K A₁ → IsAffineModel w K A₂ → (C₂.R : Set Ω) = localizationSetAtCenter w A₂ →
  (∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization w C₂.R) →
  (∀ f ∈ A₂, f ∈ localHenselization w C'.R) → (∀ f ∈ C₂.R, w f < 1 → f / ∏ i, C'.x i ∈ localHenselization w C'.R) →
  C'.HasMonomialDenominatorsOver ((A₁.comap K.val).map ϑ) →
  (∀ i, ∃ a : Fin C'.r → ℤ, C₂.x i / ∏ l, C'.x l ^ a l ∈ localHenselization w C'.R ∧ w (C₂.x i / ∏ l, C'.x l ^ a l) = 1) →
  ∃ C₀ : MonomialChart w K, C₀.HasMonomialDenominatorsOver A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization w C₀.R = localHenselization w C'.R ∧
    ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization w C₀.R ∧ w (C'.x i / C₀.x (Fin.cast hr i)) = 1

end Desingularization.SemistableReduction.FormalFlows
