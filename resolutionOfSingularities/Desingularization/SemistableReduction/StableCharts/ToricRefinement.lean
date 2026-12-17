import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def InUnitBall (w : Valuation Ω ℝ≥0) (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : S →ₐ[k] Ω) : Prop :=
  (∀ f : S, w (π f - f) < 1) ∧ ∀ i (f : S), (f : Ω) = x i → w (π f - f) < w (x i)

def IsToricRefinement (C C' : MonomialChart w K) : Prop :=
  C.IsDominatedBy C' ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParameters C'.x C.y ∧ C'.HasResidueCoords C.W ∧
    C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))

def StableAt (C : MonomialChart w K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselization w (C.R ⊔ Algebra.adjoin k (Set.range a)) = localHenselization w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization w (C.R ⊔ Algebra.adjoin k (Set.range a))
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsToricRefinementMonomial : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (s₁ : Finset C.R)
  (s₂ : Finset (C.R × (Fin C.r → ℤ))),
  (∀ g ∈ s₁, (g : Ω) ≠ 0 ∧ ∀ π, InUnitBall w C.R C.x π → w (π g) = w (g : Ω)) →
  (∀ p ∈ s₂, ∀ π, InUnitBall w C.R C.x π → w (π p.1) ≤ w (laurentMonomial C.x p.2)) →
  ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ (∀ g ∈ s₁, C'.IsAdaptedMonomial (g : Ω)) ∧ ∀ p ∈ s₂, (p.1 : Ω) / laurentMonomial C.x p.2 ∈ C'.R

def ExistsStableToricRefinementOfBallBound : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (A : Subalgebra k Ω) (N : ℕ) (a : Fin N → Ω)
  (S : Subalgebra k Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω), IsGaussTuple w K.val a 1 → C.HasMonomialDenominatorsOver A →
  (S : Set Ω) = localHenselization w (C.R ⊔ Algebra.adjoin k (Set.range a)) →
  (∀ t, (∀ z, w (g t z) = w z) ∧ ∀ i, g t (a i) = a i) →
  (∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
    ∀ π, InUnitBall w S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
      (m' : Ω) = h m → (μ' : Ω) = h μ → w (π μ') = w μ ∧ w (π m') ≤ w μ) →
  ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ ∀ C'' : MonomialChart w K, (C'' = C' ∨ IsToricRefinement C' C'') → ∀ t, StableAt C'' a (g t)

def ExistsStableToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (N : ℕ) (a : Fin N → Ω) (n : ℕ)
  (g : Fin n → Ω ≃ₐ[k] Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ (∀ f ∈ K, w (g t f) = w f) ∧
    g t '' Desingularization.henselization w (K ⊔ adjoin k (Set.range a)) = Desingularization.henselization w (K ⊔ adjoin k (Set.range a))) →
  ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ ∀ t, StableAt C' a (g t)

end Desingularization.SemistableReduction.FormalFlows
