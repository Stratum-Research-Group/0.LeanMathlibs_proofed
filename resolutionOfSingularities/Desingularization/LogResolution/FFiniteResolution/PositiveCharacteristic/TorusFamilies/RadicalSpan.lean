import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainRelations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) {I : Set K} : spanIn R I ⊆ spanIn S I := by
  intro x hx
  change x ∈ Submodule.span R I at hx
  change x ∈ Submodule.span S I
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S I).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S I).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [e]; exact (Submodule.span S I).smul_mem _ hx

theorem spanIn_subset {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : spanIn S I ⊆ S := by
  intro x hx
  change x ∈ Submodule.span S I at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]; exact S.mul_mem r.2 hx

theorem mem_radical_iff {S : Subalgebra k K} {I : Set K} (z : K) (hz : z ∈ S) :
    z ∈ radicalIn S I ↔ (⟨z, hz⟩ : S) ∈ Ideal.radical ((Submodule.span S I).comap (Algebra.linearMap S K) : Ideal S) := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, Submodule.mem_comap.mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hz, n, Submodule.mem_comap.mp hn⟩

theorem spanIn_radical_subset {S : Subalgebra k K} {I : Set K} : spanIn S (radicalIn S I) ⊆ radicalIn S I := by
  intro x hx
  change x ∈ Submodule.span S (radicalIn S I) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (mem_radical_iff 0 S.zero_mem).mpr (Ideal.radical _).zero_mem
  | add x y _ _ hx hy =>
    exact (mem_radical_iff (x + y) (S.add_mem hx.1 hy.1)).mpr
      ((Ideal.radical _).add_mem ((mem_radical_iff x hx.1).mp hx) ((mem_radical_iff y hy.1).mp hy))
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact (mem_radical_iff _ (S.mul_mem r.2 hx.1)).mpr ((Ideal.radical _).mul_mem_left r ((mem_radical_iff x hx.1).mp hx))

theorem subset_radical {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : I ⊆ radicalIn S I := fun x hx =>
  ⟨h hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩

theorem radical_mono {R S : Subalgebra k K} (h : R ≤ S) {I I' : Set K} (hI : spanIn S I ⊆ spanIn S I') :
    radicalIn R I ⊆ radicalIn S I' := by
  rintro x ⟨hx, n, hn⟩
  exact ⟨h hx, n, hI (spanIn_mono h hn)⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
