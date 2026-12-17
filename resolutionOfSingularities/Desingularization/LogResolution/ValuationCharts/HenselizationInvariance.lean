import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
open IntermediateField

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts

namespace HenselizationInvariance
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem essFiniteType_sup {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (θ : Ω) :
    Algebra.EssFiniteType k (K ⊔ k⟮θ⟯ : IntermediateField k Ω) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨insert θ t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, ht, sup_comm]

end HenselizationInvariance

end Desingularization.LogResolution.LocalUniformizationCharts
