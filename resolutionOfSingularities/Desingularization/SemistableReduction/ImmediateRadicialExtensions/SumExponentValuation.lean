import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ApproxSpanningTrivialValuation
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarIndependence

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {r s : ℕ}

noncomputable def exponentInl (e : Fin r ⊕ Fin s →₀ ℕ) : Fin r →₀ ℕ :=
  e.comapDomain Sum.inl Sum.inl_injective.injOn

noncomputable def exponentInr (e : Fin r ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ :=
  e.comapDomain Sum.inr Sum.inr_injective.injOn

theorem exponentInl_apply (e : Fin r ⊕ Fin s →₀ ℕ) (i) : exponentInl e i = e (Sum.inl i) := rfl

theorem exponentInr_apply (e : Fin r ⊕ Fin s →₀ ℕ) (i) : exponentInr e i = e (Sum.inr i) := rfl

end Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions
