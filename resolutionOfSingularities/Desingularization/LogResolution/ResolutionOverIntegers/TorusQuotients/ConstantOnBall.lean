import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_finset_subset_inter_spanIn_eq {R : Subalgebra k K} {I S G' : Set K} (hSf : S.Finite) (hS : I = spanIn R S)
    (hG : I = spanIn R (I ∩ G')) : ∃ T : Finset K, (↑T : Set K) ⊆ I ∩ G' ∧ I = spanIn R ↑T := by
  classical
  have hs : ∀ s ∈ S, ∃ T : Finset K, (↑T : Set K) ⊆ I ∩ G' ∧ s ∈ Submodule.span R (↑T : Set K) := by
    intro s hs
    have h0 : s ∈ Submodule.span R S := Submodule.subset_span hs
    have h1 : s ∈ I := by rw [hS]; exact h0
    have h2 : s ∈ spanIn R (I ∩ G') := by rw [← hG]; exact h1
    exact Submodule.mem_span_finite_of_mem_span h2
  choose! Tf hTf using hs
  have hsub : (↑(hSf.toFinset.biUnion Tf) : Set K) ⊆ I ∩ G' := by
    intro t ht
    simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion] at ht
    obtain ⟨s, hs, ht⟩ := ht
    exact (hTf s hs).1 ht
  refine ⟨hSf.toFinset.biUnion Tf, hsub, Set.Subset.antisymm ?_ ?_⟩
  · rw [hS]
    intro x hx
    have hx' : x ∈ Submodule.span R S := hx
    have h : S ⊆ (Submodule.span R (↑(hSf.toFinset.biUnion Tf) : Set K) : Set K) := by
      intro s hs
      have hm : s ∈ Submodule.span R (↑(hSf.toFinset.biUnion Tf) : Set K) := by
        refine Submodule.span_mono ?_ (hTf s hs).2
        intro t ht
        simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion]
        exact ⟨s, hs, ht⟩
      exact hm
    have hy : x ∈ Submodule.span R (↑(hSf.toFinset.biUnion Tf) : Set K) :=
      (Submodule.span_le.2 h) hx'
    exact hy
  · intro x hx
    have hx' : x ∈ Submodule.span R (↑(hSf.toFinset.biUnion Tf) : Set K) := hx
    have h2 : x ∈ Submodule.span R (I ∩ G') := Submodule.span_mono hsub hx'
    rw [hG]
    exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
