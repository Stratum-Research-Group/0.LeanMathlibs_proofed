import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace WeightIdealGenerators
section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem spanIn_singleton_one_eq_unitIdeal : (fun R : Subalgebra k K'' => spanIn R {(1 : K'')}) = unitIdeal := by
  funext R
  ext x
  change x ∈ spanIn R {1} ↔ x ∈ R
  rw [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa using hc
  · intro hx
    exact ⟨x, hx, (mul_one x).symm⟩

end
end WeightIdealGenerators

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
