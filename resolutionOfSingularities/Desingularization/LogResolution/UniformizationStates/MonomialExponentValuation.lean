import Mathlib
import Desingularization.LogResolution.AbhyankarInequality.IndependentValuesResidues
namespace Desingularization.LogResolution.AlgClosedValuedFields.SumMonomialValuation

variable {r s : ℕ}

noncomputable def leftExponent (e : Fin r ⊕ Fin s →₀ ℕ) : Fin r →₀ ℕ :=
  e.comapDomain Sum.inl Sum.inl_injective.injOn

noncomputable def rightExponent (e : Fin r ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ :=
  e.comapDomain Sum.inr Sum.inr_injective.injOn

theorem leftExponent_apply (e : Fin r ⊕ Fin s →₀ ℕ) (i) : leftExponent e i = e (Sum.inl i) := rfl

theorem rightExponent_apply (e : Fin r ⊕ Fin s →₀ ℕ) (i) : rightExponent e i = e (Sum.inr i) := rfl

end Desingularization.LogResolution.AlgClosedValuedFields.SumMonomialValuation
