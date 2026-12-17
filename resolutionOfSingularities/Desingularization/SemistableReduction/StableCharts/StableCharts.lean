import Desingularization.SemistableReduction.LocalMonomialization.MonomialCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def localHenselization (B : Subalgebra k Ω) : Set Ω :=
  {g | ∃ (G : Polynomial Ω) (θ₀ θ : Ω), G.Monic ∧ (∀ i, G.coeff i ∈ localizationSetAtCenter w B) ∧ θ₀ ∈ localizationSetAtCenter w B ∧
    G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧ w (θ - θ₀) < 1 ∧ g ∈ localizationSetAtCenter w (B ⊔ Algebra.adjoin k {θ})}

def IsGaussTuple {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N : ℕ} (a : Fin N → Ω) (r : Fin N → ℝ≥0) : Prop :=
  (∀ i, w (a i) = r i) ∧ ∀ (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    w (Q (p.coeff d)) * ∏ i, r i ^ d i ≤ w (MvPolynomial.eval₂ (Q : K →+* Ω) a p)

def IsOverValuation {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) : Prop := ∀ f : K, w (Q f) = w (f : Ω)

structure Family (K : IntermediateField k Ω) where
  N : ℕ
  φ : (K →ₐ[k] Ω) → (Fin N → Ω) → (K →ₐ[k] Ω)
  φi : (K →ₐ[k] Ω) → (Fin N → Ω) → (K →ₐ[k] Ω)
  pts : ∀ Q a, IsOverValuation w Q → IsGaussTuple w Q a 1 → IsOverValuation w (φ Q a) ∧ IsGaussTuple w (φ Q a) a 1 ∧
    IsOverValuation w (φi Q a) ∧ IsGaussTuple w (φi Q a) a 1 ∧ φi (φ Q a) a = Q ∧ φ (φi Q a) a = Q
  alg : ∀ Q a, IsOverValuation w Q → IsGaussTuple w Q a 1 → ∀ f,
    φ Q a f ∈ Desingularization.henselization w (Q.fieldRange ⊔ adjoin k (Set.range a)) ∧ φi Q a f ∈ Desingularization.henselization w (Q.fieldRange ⊔ adjoin k (Set.range a))
  equi : ∀ (g : Ω ≃ₐ[k] Ω), (∀ z, w (g z) = w z) → ∀ Q a, IsOverValuation w Q → IsGaussTuple w Q a 1 →
    φ ((g : Ω →ₐ[k] Ω).comp Q) (fun i => g (a i)) = (g : Ω →ₐ[k] Ω).comp (φ Q a) ∧
    φi ((g : Ω →ₐ[k] Ω).comp Q) (fun i => g (a i)) = (g : Ω →ₐ[k] Ω).comp (φi Q a)

def HasLocalMonomializationAtAllEmbeddings (K₀ : IntermediateField k Ω) : Prop := ∀ Q : K₀ →ₐ[k] Ω, HasLocalMonomialization w Q.fieldRange

end Desingularization.SemistableReduction.FormalFlows
