import Desingularization.LogResolution.LocalPrincipalization.MonomialSubmodules

namespace Desingularization.LogResolution.Patching.ResolutionConditions
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  rw [Desingularization.LogRegularModels.spanIn.eq_1]
  ext x
  constructor
  · intro h
    have h' : x ∈ Submodule.span R ({1} : Set K) := h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h'
    show (a : K) * 1 ∈ (R : Set K)
    rw [mul_one]
    exact a.2
  · intro h
    exact Submodule.mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩

end Desingularization.LogResolution.Patching.ResolutionConditions
