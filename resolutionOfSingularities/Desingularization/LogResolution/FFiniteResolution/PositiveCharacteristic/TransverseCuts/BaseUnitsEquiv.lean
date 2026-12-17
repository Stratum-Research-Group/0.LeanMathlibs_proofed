import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StrataFiniteness
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem exists_equiv_baseUnits_of_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C2 : LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSimpleNormalCrossings C2) (hc2 : C2.c = 0) (hRξ : R ≤ ξ) (s : Finset (Fin C.r))
    (hs : ∀ i, i ∈ s ↔ (C.e i : A.K) ∈ nonUnitsIn ξ) :
    ∃ f : Fin C2.r ≃ {i // i ∈ s},
      (∀ j, spanIn ξ {(C2.e j : A.K)} = spanIn ξ {(C.e (f j).1 : A.K)}) ∧
      closureIdeal ξ R = spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))) := by
  classical
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hR).2 ⟨hξX, hRξ⟩
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξR).1
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hgn : ∀ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ nonUnitsIn ξ := fun i => (hs i.1).1 i.2
  obtain ⟨Z, hc1, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C hRE hsnc hB hξR (fun i : {i // i ∈ s} => i.1) Subtype.val_injective hgn
  obtain ⟨Z2, hc2', -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : A.K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : A.K) ∈ R := baseUnits_mem hS C hRE hsnc
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hξR C hsnc hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX (hB.self hξl) C2 hsnc2 hζ hξζ]
  have h1 : ∀ j, ∃ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ nonUnitsIn (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnitsIn (fun j' => (C2.e j' : A.K)) (fun j' => hc2'.le j (he2 j')) j (hc2'.non j)
    have hp1 := (hbnd _ (hc2'.loc j) (hc2'.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun i => hc2'.le j (hRξ (he i))) hp1
    exact ⟨⟨i, (hs i).2 (mem_nonUnitsIn_of_le (hc2'.le j) (hRξ (he i)) hi)⟩, hi⟩
  have h2 : ∀ i : {i // i ∈ s}, ∃ j, (C2.e j : A.K) ∈ nonUnitsIn (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnitsIn (fun i' => (C.e i' : A.K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnitsIn_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, hf⟩ := exists_equiv_spanIn_singleton_eq hB hc1 hc2' h1 h2
  refine ⟨f, hf, ?_⟩
  obtain ⟨ξs, hξs, hcls, -, -⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hRE hsnc s
  have hRs : R ≤ ξs := (hB.spec_iff.1 hξs).2.1
  have hsl : IsLocalSubalgebra ξs := (hB.spec_iff.1 hξs).1
  have hle : ξ ≤ ξs := le_of_forall_mem_nonUnitsIn hB hξR hξs fun x hx hn => by
    have : x ∈ closureIdeal ξs R := (mem_closureIdeal_iff hRs).2 ⟨hx, hn⟩
    rw [hcls] at this
    refine spanIn_subset_nonUnitsIn hB hξl ?_ (spanIn_mono hRξ this)
    rintro _ ⟨i, hi, rfl⟩; exact (hs i).1 hi
  have hes : ∀ i ∈ s, (C.e i : A.K) ∈ nonUnitsIn ξs := fun i hi => by
    have : (C.e i : A.K) ∈ closureIdeal ξs R := by rw [hcls]; exact mem_spanIn_of_mem ⟨i, hi, rfl⟩
    exact ((mem_closureIdeal_iff hRs).1 this).2
  have hdom : Dominates ξs ξ := by
    refine ⟨hle, ?_⟩
    rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C2 hξE hsnc2 hc2]
    refine (spanIn_subset_nonUnitsIn_iff hB hsl hle).2 ?_
    rintro _ ⟨j, rfl⟩
    have : (C2.e j : A.K) ∈ spanIn ξ {(C.e (f j).1 : A.K)} := by rw [← hf j]; exact mem_spanIn_of_mem rfl
    exact mem_nonUnitsIn_of_mem_spanIn hB hsl hle this (hes _ (f j).2)
  have := eq_of_mem_spec_of_dominates hB hξl (hB.mid hξs hRξ hle) hdom
  rw [← this]; exact hcls
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
