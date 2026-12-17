import Mathlib

universe u

namespace Foliation.Curves.GaloisCharts

def ValuationSubringsConjugateUnderGalois : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (V₁ V₂ : ValuationSubring L),
    (∀ a : K, algebraMap K L a ∈ V₁ ↔ algebraMap K L a ∈ V₂) →
    ∃ σ : L ≃ₐ[K] L, ∀ x : L, σ x ∈ V₂ ↔ x ∈ V₁

end Foliation.Curves.GaloisCharts
