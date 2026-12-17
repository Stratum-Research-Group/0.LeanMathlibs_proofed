import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientPrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace WeightIdealNorm
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    IsUnitIn R (a / b) := by
  have key : ∀ x y : K, x ∈ spanIn R {y} → ∃ c ∈ R, x = c * y := by
    intro x y hx
    change x ∈ Submodule.span R {y} at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨c, c.2, by rw [← hc]; rfl⟩
  have self_mem : ∀ y : K, y ∈ spanIn R {y} := by
    intro y
    change y ∈ Submodule.span R {y}
    exact Submodule.subset_span (Set.mem_singleton y)
  have hb : b ≠ 0 := by
    rintro rfl
    have ha' : a ∈ spanIn R {(0 : K)} := by
      have := self_mem a
      rwa [h] at this
    obtain ⟨c, -, hc⟩ := key _ _ ha'
    exact ha (by rw [hc, mul_zero])
  have ha' : a ∈ spanIn R {b} := by
    have := self_mem a
    rwa [h] at this
  have hb' : b ∈ spanIn R {a} := by
    have := self_mem b
    rwa [← h] at this
  obtain ⟨c, hc, hac⟩ := key _ _ ha'
  obtain ⟨c', hc', hbc⟩ := key _ _ hb'
  have e1 : a / b = c := by rw [hac, mul_div_assoc, div_self hb, mul_one]
  have e2 : (a / b)⁻¹ = c' := by rw [inv_div, hbc, mul_div_assoc, div_self ha, mul_one]
  exact ⟨e1 ▸ hc, div_ne_zero ha hb, e2 ▸ hc'⟩

end
end WeightIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
