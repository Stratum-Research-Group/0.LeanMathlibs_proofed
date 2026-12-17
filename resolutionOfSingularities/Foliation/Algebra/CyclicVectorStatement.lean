import Mathlib

universe u v

namespace Foliation.Algebra

def CyclicVectorExists : Prop :=
  ∀ (F : Type u) (M : Type v) [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (δ : Derivation ℤ F F) (nabla : M →+ M),
    δ ≠ 0 →
    (∀ (g : F) (m : M), nabla (g • m) = δ g • m + g • nabla m) →
    ∃ (m : M) (b : Module.Basis (Fin (Module.finrank F M)) F M),
      ∀ i : Fin (Module.finrank F M), b i = (⇑nabla)^[(i : ℕ)] m

end Foliation.Algebra
