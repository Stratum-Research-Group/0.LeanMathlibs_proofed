import Desingularization.FunctorialResolution.RegularityAlongSmooth.AscentAndDescent
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.ClosureDifferences
open Topology TopologicalSpace

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.exists_specializes_of_mem_closure_sdiff {α : Type*} [TopologicalSpace α] [NoetherianSpace α] [QuasiSober α]
    {F C : Set α} (hF : IsClosed F) (hC : IsClosed C) {p : α} (hp : p ∈ closure (F \ C)) :
    ∃ s ∈ F \ C, s ⤳ p := by
  obtain ⟨S, hSf, hScl, hSirr, hU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := F \ C))
  have hsub : F \ C ⊆ ⋃₀ {t ∈ S | ¬ t ⊆ C} := by
    intro x hx
    have hx' : x ∈ ⋃₀ S := hU ▸ subset_closure hx
    obtain ⟨t, ht, hxt⟩ := hx'
    exact ⟨t, ⟨ht, fun h => hx.2 (h hxt)⟩, hxt⟩
  have hTcl : IsClosed (⋃₀ {t ∈ S | ¬ t ⊆ C}) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion (hSf.subset (Set.sep_subset _ _)) (fun t ht => hScl t ht.1)
  obtain ⟨t, ⟨htS, htC⟩, hpt⟩ := closure_minimal hsub hTcl hp
  have hη := (hSirr t htS).closure_genericPoint (hScl t htS)
  set η := (hSirr t htS).genericPoint
  have hηt : η ∈ t := hη ▸ subset_closure (Set.mem_singleton η)
  have htF : t ⊆ F := by
    intro x hx
    have : x ∈ closure (F \ C) := hU ▸ ⟨t, htS, hx⟩
    exact closure_minimal Set.sdiff_subset hF this
  refine ⟨η, ⟨htF hηt, fun hηC => htC ?_⟩, ?_⟩
  · rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr hηC) hC
  · rw [specializes_iff_mem_closure, hη]
    exact hpt

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.preimage_closure_sdiff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NoetherianSpace Y]
    [QuasiSober Y] (L : X → Y) (hc : Continuous L) (hg : GeneralizingMap L) {F C : Set Y} (hF : IsClosed F)
    (hC : IsClosed C) : L ⁻¹' closure (F \ C) = closure (L ⁻¹' F \ L ⁻¹' C) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, hsp⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.exists_specializes_of_mem_closure_sdiff hF hC hx
    obtain ⟨x', hx'x, hx's⟩ := hg hsp
    have hmem : x' ∈ L ⁻¹' F \ L ⁻¹' C := by
      show L x' ∈ F ∧ L x' ∉ C
      rw [hx's]; exact hs
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) (specializes_iff_mem_closure.mp hx'x)
  · exact closure_minimal (fun x hx => subset_closure hx) (isClosed_closure.preimage hc)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.GeneralizingPreimageClosure.ClosureDifferences
