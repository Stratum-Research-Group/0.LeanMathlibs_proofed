import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.KernelUnits
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_unit_mul_mem_of_finset {R : Subalgebra k K} {S : Type u} [CommRing S] (σ : S →+* K) (J : Ideal S)
    (hker : ∀ x : S, σ x = 0 → ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ t) ∧ t * x ∈ J) (s : Finset S) (hs : ∀ g ∈ s, σ g = 0) :
    ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ t) ∧ ∀ g ∈ s, t * g ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, by simp⟩
    rw [map_one]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    obtain ⟨t, htR, ht⟩ := ih (fun g hg => hs g (Finset.mem_insert_of_mem hg))
    obtain ⟨t', ht'R, ht'⟩ := hker a (hs a (Finset.mem_insert_self a s))
    refine ⟨t * t', by rw [map_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul htR ht'R, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · rw [mul_assoc]
      exact J.mul_mem_left _ ht'
    · rw [mul_comm t t', mul_assoc]
      exact J.mul_mem_left _ (ht g hg)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_unit_mul_mem_of_ker {R : Subalgebra k K} {S : Type u} [CommRing S] [IsNoetherianRing S] (σ : S →+* K) (J : Ideal S)
    (hker : ∀ x : S, σ x = 0 → ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ t) ∧ t * x ∈ J) :
    ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ t) ∧ ∀ x : S, σ x = 0 → t * x ∈ J := by
  classical
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (RingHom.ker σ) : (RingHom.ker σ).FG)
  have hs : ∀ g ∈ gens, σ g = 0 := fun g hg => by
    have hmem : g ∈ RingHom.ker σ := hgens ▸ Submodule.subset_span (Finset.mem_coe.2 hg)
    exact hmem
  obtain ⟨t, htR, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_unit_mul_mem_of_finset σ J hker gens hs
  refine ⟨t, htR, fun x hx => ?_⟩
  have hxk : x ∈ RingHom.ker σ := hx
  rw [← hgens] at hxk
  have hle : Submodule.span S (gens : Set S) ≤ Submodule.comap (LinearMap.mulLeft S t) J :=
    Submodule.span_le.2 fun g hg => by simpa using ht g hg
  simpa using hle hxk

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.KernelUnits
