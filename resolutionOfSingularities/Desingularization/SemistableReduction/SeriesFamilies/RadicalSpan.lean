import Desingularization.SemistableReduction.SeriesFamilies.PresentationsAt
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem span_subset_span_of_le {R S : Subalgebra k K} (h : R ≤ S) {I : Set K} : Desingularization.LogRegularModels.spanIn R I ⊆ Desingularization.LogRegularModels.spanIn S I := by
  intro x hx
  change x ∈ Submodule.span R I at hx
  change x ∈ Submodule.span S I
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S I).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S I).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [e]
    exact (Submodule.span S I).smul_mem _ hx

theorem span_subset_of_subset {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : Desingularization.LogRegularModels.spanIn S I ⊆ S := by
  intro x hx
  change x ∈ Submodule.span S I at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact S.mul_mem r.2 hx

theorem mem_radical_iff_mem_ideal_radical {S : Subalgebra k K} {I : Set K} (z : K) (hz : z ∈ S) :
    z ∈ Desingularization.LogRegularModels.radical S I ↔ (⟨z, hz⟩ : S) ∈ Ideal.radical ((Submodule.span S I).comap (Algebra.linearMap S K) : Ideal S) := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, Submodule.mem_comap.mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hz, n, Submodule.mem_comap.mp hn⟩

theorem span_radical_subset_radical {S : Subalgebra k K} {I : Set K} : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.radical S I) ⊆ Desingularization.LogRegularModels.radical S I := by
  intro x hx
  change x ∈ Submodule.span S (Desingularization.LogRegularModels.radical S I) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (mem_radical_iff_mem_ideal_radical 0 S.zero_mem).mpr (Ideal.radical _).zero_mem
  | add x y _ _ hx hy =>
    exact (mem_radical_iff_mem_ideal_radical (x + y) (S.add_mem hx.1 hy.1)).mpr
      ((Ideal.radical _).add_mem ((mem_radical_iff_mem_ideal_radical x hx.1).mp hx) ((mem_radical_iff_mem_ideal_radical y hy.1).mp hy))
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact (mem_radical_iff_mem_ideal_radical _ (S.mul_mem r.2 hx.1)).mpr
      ((Ideal.radical _).mul_mem_left r ((mem_radical_iff_mem_ideal_radical x hx.1).mp hx))

theorem subset_radical {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : I ⊆ Desingularization.LogRegularModels.radical S I := fun x hx =>
  ⟨h hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩

theorem radical_subset_radical_of_le {R S : Subalgebra k K} (h : R ≤ S) {I I' : Set K} (hI : Desingularization.LogRegularModels.spanIn S I ⊆ Desingularization.LogRegularModels.spanIn S I') :
    Desingularization.LogRegularModels.radical R I ⊆ Desingularization.LogRegularModels.radical S I' := by
  rintro x ⟨hx, n, hn⟩
  exact ⟨h hx, n, hI (span_subset_span_of_le h hn)⟩

end
end Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
