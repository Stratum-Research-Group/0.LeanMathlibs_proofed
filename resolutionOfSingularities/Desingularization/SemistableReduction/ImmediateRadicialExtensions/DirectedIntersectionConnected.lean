import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumTransitivity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Nonempty ι]

theorem isConnected_iInter_of_directed_of_isCompact {K : ι → Set X} (hd : Directed (· ⊇ ·) K)
    (hc : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) : IsConnected (⋂ i, K i) := by
  have hcl : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hc i).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
    (fun i => (hconn i).nonempty) hc (fun i => (hc i).isClosed), ?_⟩
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov ⟨a, haI, haA⟩ ⟨b, hbI, hbB⟩
  by_contra hne
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hIc : IsCompact (⋂ i, K i) := (hc i₀).of_isClosed_subset hcl (Set.iInter_subset _ i₀)
  have hP := hIc.inter_right hA
  have hQ := hIc.inter_right hB
  have hPQ : Disjoint ((⋂ i, K i) ∩ A) ((⋂ i, K i) ∩ B) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact hne ⟨p, hp.1, hp.2, hq.2⟩
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hP hQ hPQ
  have hex : ∃ i, K i ⊆ U ∪ V := by
    by_contra hno
    push Not at hno
    have hL : (⋂ i, K i ∩ (U ∪ V)ᶜ).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
        (fun i => (hc i).inter_right (hU.union hV).isClosed_compl)
        (fun i => (hc i).isClosed.inter (hU.union hV).isClosed_compl)
      · intro i j
        obtain ⟨k, hki, hkj⟩ := hd i j
        exact ⟨k, Set.inter_subset_inter_left _ hki, Set.inter_subset_inter_left _ hkj⟩
      · intro i
        obtain ⟨q, hq, hq'⟩ := Set.not_subset.1 (hno i)
        exact ⟨q, hq, hq'⟩
    obtain ⟨q, hq⟩ := hL
    rw [Set.mem_iInter] at hq
    have hqI : q ∈ ⋂ i, K i := Set.mem_iInter.2 fun i => (hq i).1
    rcases hcov hqI with h | h
    · exact (hq i₀).2 (Or.inl (hPU ⟨hqI, h⟩))
    · exact (hq i₀).2 (Or.inr (hQV ⟨hqI, h⟩))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨q, -, hqU, hqV⟩ := (hconn i).isPreconnected U V hU hV hi
    ⟨a, Set.mem_iInter.1 haI i, hPU ⟨haI, haA⟩⟩ ⟨b, Set.mem_iInter.1 hbI i, hQV ⟨hbI, hbB⟩⟩
  exact Set.disjoint_left.1 hUV hqU hqV

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
