import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace SpanContainment
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem r.2 hy

theorem subset_spanIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h : (1 : K) ∈ spanIn R S) : (R : Set K) ⊆ spanIn R S := by
  intro x hx
  have h2 := (Submodule.span R S).smul_mem (⟨x, hx⟩ : R) h
  have e : ((⟨x, hx⟩ : R) • (1 : K)) = x := by
    rw [Subalgebra.smul_def]
    exact mul_one x
  rw [e] at h2
  exact h2

end SpanContainment

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
