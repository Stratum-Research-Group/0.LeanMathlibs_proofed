import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.OpenFibres
open TopologicalSpace Topology

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_isOpen_fiber_specializes {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [NoetherianSpace Y]
    [QuasiSober Y] [T0Space V] (a : Y → V) (ha : Continuous a) (ξ : V) (y : Y) (hy : a y = ξ)
    (hmax : ∀ z, a z = ξ → z ⤳ y → z = y) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∀ z ∈ W, a z = ξ → y ⤳ z := by
  set F := a ⁻¹' {ξ}
  have hfin : (irreducibleComponents F).Finite := NoetherianSpace.finite_irreducibleComponents
  set bad := {Z ∈ irreducibleComponents F | y ∉ closure (Subtype.val '' Z)}
  refine ⟨(⋃ Z ∈ bad, closure (Subtype.val '' Z))ᶜ, ?_, ?_, ?_⟩
  · exact isOpen_compl_iff.2
      ((hfin.subset (Set.sep_subset _ _)).isClosed_biUnion fun _ _ => isClosed_closure)
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro Z hZ hyZ
    exact hZ.2 hyZ
  · intro z hz hzξ
    let c : F := ⟨z, hzξ⟩
    set Z := irreducibleComponent c
    have hZ : Z ∈ irreducibleComponents F := irreducibleComponent_mem_irreducibleComponents c
    have hzZ : z ∈ closure (Subtype.val '' Z) := subset_closure ⟨c, mem_irreducibleComponent, rfl⟩
    have hyZ : y ∈ closure (Subtype.val '' Z) := by
      by_contra h
      exact hz (Set.mem_iUnion₂.2 ⟨Z, ⟨hZ, h⟩, hzZ⟩)
    have hT : IsIrreducible (closure (Subtype.val '' Z)) :=
      (isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn).closure
    obtain ⟨y', hy'⟩ := QuasiSober.sober hT isClosed_closure
    have h1 : y' ⤳ y := hy'.specializes hyZ
    have h2 : a y' ⤳ ξ := hy ▸ h1.map ha
    have hsub : closure (Subtype.val '' Z) ⊆ a ⁻¹' closure {ξ} := by
      refine closure_minimal ?_ (isClosed_closure.preimage ha)
      rintro _ ⟨x, -, rfl⟩
      exact subset_closure x.2
    have h3 : ξ ⤳ a y' := specializes_iff_mem_closure.2 (hsub hy'.mem)
    have h4 : y' = y := hmax y' (h2.antisymm h3).eq h1
    exact h4 ▸ hy'.specializes hzZ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_minimal_generalization_mem {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] [T0Space Y] (C : Set Y)
    (hC : IsClosed C) (t0 : Y) (ht0 : t0 ∈ C) : ∃ t ∈ C, t ⤳ t0 ∧ ∀ z ∈ C, z ⤳ t → z = t := by
  let c0 : C := ⟨t0, ht0⟩
  set Z := irreducibleComponent c0
  have hT : IsIrreducible (closure (Subtype.val '' Z)) :=
    (isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn).closure
  have hTC : closure (Subtype.val '' Z) ⊆ C := by
    refine closure_minimal ?_ hC
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨t, ht⟩ := QuasiSober.sober hT isClosed_closure
  have htt0 : t ⤳ t0 := ht.specializes (subset_closure ⟨c0, mem_irreducibleComponent, rfl⟩)
  refine ⟨t, hTC ht.mem, htt0, fun z hz hzt => ?_⟩
  let cz : C := ⟨z, hz⟩
  have hS : IsPreirreducible (closure {cz}) := isIrreducible_singleton.closure.isPreirreducible
  have hZS : Z ⊆ closure {cz} := by
    intro x hx
    have htx : t ⤳ x.1 := ht.specializes (subset_closure ⟨x, hx, rfl⟩)
    exact specializes_iff_mem_closure.1 ((IsInducing.subtypeVal.specializes_iff).1 (hzt.trans htx))
  have hzZ : cz ∈ Z := by
    have e := eq_irreducibleComponent hS hZS
    have h0 : cz ∈ closure {cz} := subset_closure rfl
    rw [e] at h0
    exact h0
  have htz : t ⤳ z := ht.specializes (subset_closure ⟨cz, hzZ, rfl⟩)
  exact (hzt.antisymm htz).eq

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.OpenFibres
