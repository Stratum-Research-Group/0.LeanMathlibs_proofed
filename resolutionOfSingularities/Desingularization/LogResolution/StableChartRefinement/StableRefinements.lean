import Desingularization.LogResolution.StableChartRefinement.ChartHenselizationDescent
import Desingularization.LogResolution.ValuationCharts.ProductCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsInUnitBall (w : Valuation Ω ℝ≥0) (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : S →ₐ[k] Ω) : Prop :=
  (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : S, w (π f - f) ≤ θ) ∧ ∀ i (f : S), (f : Ω) = x i → w (π f - f) < w (x i)

def IsToricRefinement (C C' : ValuationChart w K) : Prop :=
  C.IsDominatedBy C' ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧
    C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))

end
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsStableAt (κg : Subfield Ω) (C : ValuationChart w K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) = localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a))
end

variable (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsStableRefinementOfFull : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg → IsFull w K → ∀ (A : Subalgebra k Ω) (N : ℕ) (a : Fin N → Ω)
  (S : Subalgebra k Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω), IsGaussTuple w K.val a 1 → C.HasMonomialDenominators A →
  (S : Set Ω) = localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearId κg (g t)) →
  (∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
    ∀ π, IsInUnitBall w S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
      (m' : Ω) = h m → (μ' : Ω) = h μ → w (π μ') = w μ ∧ w (π m') ≤ w μ) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ C'' : ValuationChart w K, (C'' = C' ∨ IsToricRefinement C' C'') → ∀ t, IsStableAt κg C'' a (g t)

def ExistsStableRefinementOfCorankZero : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg → (∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) → ∀ (N : ℕ) (a : Fin N → Ω) (n : ℕ)
  (g : Fin n → Ω ≃ₐ[k] Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearId κg (g t) ∧
    g t '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg w (K ⊔ adjoin k (Set.range a)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg w (K ⊔ adjoin k (Set.range a))) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ t, IsStableAt κg C' a (g t)

end Desingularization.LogResolution.PushedBall
