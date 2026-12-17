import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.PrincipalizationInputs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.component_preimage_generic_point {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [QuasiSober Y]
    {f : X → Y} (hc : Continuous f) (hg : GeneralizingMap f) {S : Set Y} (hS : IsClosed S) {Z : Set X}
    (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (f ⁻¹' S)) {η : X} (hη : closure {η} = Z) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf (closure {f η}) S := by
  have hηZ : η ∈ Z := hη ▸ subset_closure rfl
  refine ⟨closure_minimal (by simpa using hZ.1 hηZ) hS, isIrreducible_singleton.closure, ?_⟩
  intro W hW hsub hWS
  have hW' : IsIrreducible (closure W) := hW.closure
  have hWS' : closure W ⊆ S := closure_minimal hWS hS
  have hζ := hW'.isGenericPoint_genericPoint_closure
  rw [closure_closure] at hζ
  set ζ := hW'.genericPoint
  have hfη : f η ∈ closure {ζ} := by
    rw [hζ.def]
    exact subset_closure (hsub (subset_closure rfl))
  obtain ⟨η', hη'η, hfη'⟩ := hg (specializes_iff_mem_closure.mpr hfη)
  have hcl : closure {η'} = Z := by
    refine hZ.2.2 _ isIrreducible_singleton.closure ?_ ?_
    · rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hη'η)) isClosed_closure
    · refine closure_minimal ?_ (hS.preimage hc)
      rw [Set.singleton_subset_iff, Set.mem_preimage, hfη']
      exact hWS' (hζ.def ▸ subset_closure rfl)
  have hsp : η ⤳ η' := by
    rw [specializes_iff_mem_closure, hη, ← hcl]
    exact subset_closure rfl
  have heq : η' = η := (hη'η.antisymm hsp).eq
  rw [heq] at hfη'
  have h1 : closure W = closure {f η} := by
    rw [← hζ.def, hfη']
  apply le_antisymm
  · rw [← h1]
    exact subset_closure
  · exact hsub

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.principalization_input_comap_smooth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.PrincipalizationInputComapSmooth.{u} := by
  intro X Y f hf ι B I ⟨h1, h2, h3, h4⟩
  have hg : GeneralizingMap f := Flat.generalizingMap f
  have ho : IsOpenMap f := isOpenMap_of_generalizingMap f hg
  refine ⟨fun n => ⟨(h1 n).1.preimage f.continuous,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap f.continuous ho (h1 n).1 (h1 n).2⟩, h2.subset (fun n hn => ?_),
    fun n m hnm Z hZn hZm => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hn
    exact ⟨f x, hx⟩
  · have hZc : IsClosed Z := by
      have := hZn.2.2 (closure Z) hZn.2.1.closure subset_closure
        (closure_minimal hZn.1 (((h1 n).1).preimage f.continuous))
      rw [← this]
      exact isClosed_closure
    have hgen := hZn.2.1.isGenericPoint_genericPoint_closure
    rw [hZc.closure_eq] at hgen
    exact h3 n m hnm _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.component_preimage_generic_point f.continuous hg (h1 n).1 hZn hgen.def)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.component_preimage_generic_point f.continuous hg (h1 m).1 hZm hgen.def)
  · have : ((I.comap f).support : Set Y) = f ⁻¹' (I.support : Set X) := by
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap f.continuous ho I.support.isClosed h4

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.PrincipalizationInputs
