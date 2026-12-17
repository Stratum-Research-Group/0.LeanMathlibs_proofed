import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Generizations
open TopologicalSpace

section

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_inter_subset_of_generizations {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    {Z C : Set Y} (hZ : IsClosed Z) (hC : IsClosed C) {y₀ : Y}
    (h : ∀ y, y ⤳ y₀ → y ∈ Z → y ∈ C) : ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ Z ∩ W ⊆ C := by
  classical
  obtain ⟨S, hS, hSeq⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨closure (Z \ C), isClosed_closure⟩ : Closeds Y)
  have hcl : closure (Z \ C) = ⋃ (K : Closeds Y) (_ : K ∈ S), (K : Set Y) := by
    have := congrArg (fun K : Closeds Y => (K : Set Y)) hSeq
    simp only [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Function.comp_apply, id] at this
    exact this
  let S' : Finset (Closeds Y) := S.filter (fun K : Closeds Y => ¬ (K : Set Y) ⊆ C)
  refine ⟨(⋃ (K : Closeds Y) (_ : K ∈ S'), (K : Set Y))ᶜ, ?_, ?_, ?_⟩
  · exact (isClosed_biUnion_finset fun K _ => K.isClosed).isOpen_compl
  · intro hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨K, hK, hyK⟩ := hy
    rw [Finset.mem_filter] at hK
    obtain ⟨η, hη⟩ := QuasiSober.sober (hS ⟨K, hK.1⟩) K.isClosed
    have hηK : η ∈ (K : Set Y) := hη.mem
    have hle : (K : Set Y) ⊆ closure (Z \ C) := by
      rw [hcl]
      exact Set.subset_biUnion_of_mem (u := fun K : Closeds Y => (K : Set Y)) hK.1
    have hηZ : η ∈ Z := closure_minimal Set.sdiff_subset hZ (hle hηK)
    have hηC : η ∉ C := by
      intro hc
      apply hK.2
      rw [← isGenericPoint_def.mp hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hc) hC
    exact hηC (h η (hη.specializes hyK) hηZ)
  · rintro y ⟨hyZ, hyW⟩
    by_contra hyC
    apply hyW
    have hy : y ∈ closure (Z \ C) := subset_closure ⟨hyZ, hyC⟩
    rw [hcl] at hy
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨K, hK, hyK⟩ := hy
    exact ⟨K, Finset.mem_filter.mpr ⟨hK, fun hKC => hyC (hKC hyK)⟩, hyK⟩

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_mem_iff_of_generizations {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    {Z C : Set Y} (hZ : IsClosed Z) (hC : IsClosed C) {y₀ : Y}
    (h : ∀ y, y ⤳ y₀ → (y ∈ Z ↔ y ∈ C)) : ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W, (y ∈ Z ↔ y ∈ C) := by
  obtain ⟨W1, h1o, h1, h1s⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_inter_subset_of_generizations hZ hC (fun y hy hz => (h y hy).1 hz)
  obtain ⟨W2, h2o, h2, h2s⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_inter_subset_of_generizations hC hZ (fun y hy hz => (h y hy).2 hz)
  exact ⟨W1 ∩ W2, h1o.inter h2o, ⟨h1, h2⟩,
    fun y hy => ⟨fun hz => h1s ⟨hz, hy.1⟩, fun hc => h2s ⟨hc, hy.2⟩⟩⟩

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Generizations
