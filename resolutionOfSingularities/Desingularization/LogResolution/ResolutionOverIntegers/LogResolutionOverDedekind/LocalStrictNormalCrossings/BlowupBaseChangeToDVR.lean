import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.SpecIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace ClosurePreimage

theorem exists_specializes_of_mem_closure_diff {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {w : X} (hw : w ∈ closure (A \ B)) : ∃ η ∈ A \ B, η ⤳ w := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := A \ B))
  set T : Set (Set X) := {t | t ∈ S ∧ (Bᶜ ∩ t).Nonempty} with hT
  have hTf : T.Finite := hSf.subset (fun t ht => ht.1)
  have hTc : IsClosed (⋃₀ T) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion hTf (fun t ht => hSc t ht.1)
  have hsub : A \ B ⊆ ⋃₀ T := by
    intro x hx
    have hx' : x ∈ ⋃₀ S := by
      rw [← hS]
      exact subset_closure hx
    obtain ⟨t, ht, hxt⟩ := hx'
    exact ⟨t, ⟨ht, x, hx.2, hxt⟩, hxt⟩
  obtain ⟨t, ⟨htS, hne⟩, hwt⟩ := closure_minimal hsub hTc hw
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t htS) (hSc t htS)
  have hηB : η ∈ Bᶜ :=
    (hη.mem_open_set_iff hB.isOpen_compl).mpr (by rwa [Set.inter_comm] at hne)
  have htcl : t ⊆ closure (A \ B) := by
    rw [hS]
    exact Set.subset_sUnion_of_mem htS
  have hηA : η ∈ A := (closure_minimal Set.sdiff_subset hA) (htcl hη.mem)
  exact ⟨η, ⟨hηA, hηB⟩, hη.specializes hwt⟩

theorem preimage_closure_diff_eq_closure_preimage {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] (p : X' → X) (hp : Continuous p)
    (hgen : GeneralizingMap p) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    p ⁻¹' closure (A \ B) = closure (p ⁻¹' (A \ B)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨η, hηAB, hηx⟩ := exists_specializes_of_mem_closure_diff hA hB hx
    obtain ⟨x', hx'x, hx'η⟩ := hgen hηx
    have h1 : x ∈ closure {x'} := specializes_iff_mem_closure.mp hx'x
    refine closure_mono ?_ h1
    rw [Set.singleton_subset_iff]
    show p x' ∈ A \ B
    rw [hx'η]
    exact hηAB
  · exact closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage hp)

end ClosurePreimage

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
