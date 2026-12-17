import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def laurentExtension (φ : K →ₐ[k] K') (θ : Fin j → K') (A : Subalgebra k K) : Subalgebra k K' :=
  Algebra.adjoin k ((φ '' (A : Set K)) ∪ Set.range θ ∪ Set.range (fun i => (θ i)⁻¹))

def IsRationalFunctionExtension (φ : K →ₐ[k] K') (θ : Fin j → K') : Prop :=
  (∀ i, θ i ≠ 0) ∧ (∀ q : MvPolynomial (Fin j) K, q.eval₂ (φ : K →+* K') θ = 0 → q = 0) ∧
  ∀ x : K', ∃ a b : MvPolynomial (Fin j) K, b.eval₂ (φ : K →+* K') θ ≠ 0 ∧
    x = a.eval₂ (φ : K →+* K') θ / b.eval₂ (φ : K →+* K') θ

def IsLocalOver (φ : K →ₐ[k] K') (R' : Subalgebra k K') (R : Subalgebra k K) : Prop :=
  (∀ x ∈ R, φ x ∈ R') ∧ ∀ x ∈ nonUnitsIn R, φ x ∈ nonUnitsIn R'

def extendBoundary (φ : K →ₐ[k] K') (S : Set K) : IdealSheaf k K' := fun R' => spanIn R' (φ '' S)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
