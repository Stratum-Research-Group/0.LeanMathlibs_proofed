import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularSpecialFiberFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace BoundaryIdealRadical
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hy

theorem boundaryIdeal_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ (R : Set K) := by
  obtain ⟨S, hS, e⟩ := LogCoordinates.exists_subset_eq_spanIn_of_isCoherentIdeal F.var F.idl hR
  rw [e]
  exact spanIn_subset_of_subset hS

theorem mem_radicalIn_of_mem {R : Subalgebra k K} {J : Set K} {f : K} (h0 : f ∈ R) (h1 : f ∈ J) : f ∈ radicalIn R J :=
  ⟨h0, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
end
end BoundaryIdealRadical

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
