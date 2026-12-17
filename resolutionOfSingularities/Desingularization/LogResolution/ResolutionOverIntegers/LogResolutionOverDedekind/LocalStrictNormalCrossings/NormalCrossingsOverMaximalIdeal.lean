import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MaximalIrreducibleSubsets

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem exists_isRegularParameterSystem (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ∃ (n : ℕ) (r : Fin n → A), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n r := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : A), ?_, ?_⟩
  · have hr : Set.range (fun i => (s.equivFin.symm i : A)) = (s : Set A) := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro ha
        exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩
    rw [hr]
    exact hspan
  · rw [hs]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal

theorem isStrictNormalCrossingsFamilyAt_of_forall_not_mem {X : Scheme.{u}} {q : ℕ} (L : Fin q → TopologicalSpace.Closeds X) (x : X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) (hno : ∀ i, x ∉ L i) : IsStrictNormalCrossingsFamilyAt X L x := by
  have := hreg
  obtain ⟨n, r, hr⟩ := exists_isRegularParameterSystem (X.presheaf.stalk x)
  exact ⟨hreg, n, r, ⟨fun i => (hno i.1 i.2).elim, fun a _ _ => (hno a.1 a.2).elim⟩, hr,
    fun i => (hno i.1 i.2).elim⟩

theorem interior_preimage_eq_empty {X Y : Scheme.{u}} [IsNoetherian X] (g : Y ⟶ X)
    (hg : GeneralizingMap g.base) (B : Set X) (hB : IsClosed B) (hint : interior B = ∅) :
    interior (g.base ⁻¹' B) = ∅ := by
  by_contra hne
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨C, hC, hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible ({g.base u} : Set X) isIrreducible_singleton
  have hCc : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hCi : IsIrreducible C := hC.prop
  have hgen : IsGenericPoint hCi.genericPoint C := by
    have := hCi.isGenericPoint_genericPoint_closure
    rwa [hCc.closure_eq] at this
  set ξ := hCi.genericPoint
  have hsp : ξ ⤳ g.base u := hgen.specializes (hsub rfl)
  obtain ⟨u', hu'u, hu'ξ⟩ := hg hsp
  have hu' : u' ∈ interior (g.base ⁻¹' B) := hu'u.mem_open isOpen_interior hu
  have hξB : ξ ∈ B := by
    have := interior_subset hu'
    rw [Set.mem_preimage, hu'ξ] at this
    exact this
  have hCB : C ⊆ B := by
    rw [← hgen.def]
    exact hB.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξB)
  set O : Set X := (⋃₀ (irreducibleComponents X \ {C}))ᶜ with hO
  have hOo : IsOpen O := by
    rw [hO, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have hξO : ξ ∈ O := by
    rw [hO, Set.mem_compl_iff, Set.mem_sUnion]
    rintro ⟨C', ⟨hC', hne'⟩, hξC'⟩
    have hCC' : C ⊆ C' := by
      rw [← hgen.def]
      exact (isClosed_of_mem_irreducibleComponents C' hC').closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hξC')
    exact hne' (Set.mem_singleton_iff.mpr ((hC.eq_of_le hC'.prop hCC').symm))
  have hOC : O ⊆ C := by
    intro x hx
    obtain ⟨C'', hC'', hxC''⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible ({x} : Set X) isIrreducible_singleton
    by_cases heq : C'' = C
    · rw [← heq]
      exact hxC'' rfl
    · exact (hx (Set.mem_sUnion.mpr ⟨C'', ⟨hC'', heq⟩, hxC'' rfl⟩)).elim
  have : ξ ∈ interior B := interior_maximal (hOC.trans hCB) hOo hξO
  rw [hint] at this
  exact this

def IsMaximalIrreducibleSubset {X : Type u} [TopologicalSpace X] (B C : Set X) : Prop :=
  Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ B) C

theorem exists_subset_of_isIrreducible_subset_sup {X : Type u} [TopologicalSpace X] (S : Finset (TopologicalSpace.Closeds X))
    (C : Set X) (hC : IsIrreducible C) (hCS : C ⊆ ((S.sup id : TopologicalSpace.Closeds X) : Set X)) :
    ∃ k ∈ S, C ⊆ (k : Set X) := by
  rw [TopologicalSpace.Closeds.coe_finset_sup] at hCS
  have hU : C ⊆ ⋃₀ ((S.image (fun k : TopologicalSpace.Closeds X => (k : Set X)) : Finset (Set X)) :
      Set (Set X)) := by
    intro x hx
    have hx' := hCS hx
    simp only [Finset.sup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion, Function.comp_apply, id] at hx'
    obtain ⟨k, hk, hxk⟩ := hx'
    exact Set.mem_sUnion.mpr ⟨k, by simp only [Finset.coe_image]; exact ⟨k, hk, rfl⟩, hxk⟩
  obtain ⟨z, hz, hCz⟩ := isIrreducible_iff_sUnion_isClosed.mp hC _ (by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact k.2) hU
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨k, hk, hCz⟩

theorem finite_setOf_isMaximalIrreducibleSubset {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    (B : TopologicalSpace.Closeds X) : {C : Set X | IsMaximalIrreducibleSubset (B : Set X) C}.Finite := by
  obtain ⟨S, hSirr, hSeq⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible B
  refine ((S.image (fun k : TopologicalSpace.Closeds X => (k : Set X))).finite_toSet).subset ?_
  intro C hC0
  have hC : IsMaximalIrreducibleSubset (B : Set X) C := hC0
  obtain ⟨k, hk, hCk⟩ := exists_subset_of_isIrreducible_subset_sup S C hC.prop.1 (hSeq ▸ hC.prop.2)
  have hkB : (k : Set X) ⊆ B := by
    rw [hSeq]
    exact Finset.le_sup (f := id) hk
  have := hC.2 ⟨hSirr ⟨k, hk⟩, hkB⟩ hCk
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨k, hk, le_antisymm this hCk⟩

theorem exists_isMaximalIrreducibleSubset_mem {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    (B : TopologicalSpace.Closeds X) (x : X) (hx : x ∈ B) : ∃ C, IsMaximalIrreducibleSubset (B : Set X) C ∧ x ∈ C := by
  obtain ⟨S, hSirr, hSeq⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible B
  set T : Set (Set X) := ↑(S.image (fun k : TopologicalSpace.Closeds X => (k : Set X)))
  have hTfin : T.Finite := Finset.finite_toSet _
  have hTprop : ∀ t ∈ T, IsIrreducible t ∧ t ⊆ B := by
    intro t ht
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    exact ⟨hSirr ⟨k, hk⟩, by rw [hSeq]; exact Finset.le_sup (f := id) hk⟩
  obtain ⟨k₀, hk₀, hxk₀⟩ := exists_subset_of_isIrreducible_subset_sup S {x} isIrreducible_singleton
    (by rw [← hSeq]; exact Set.singleton_subset_iff.mpr hx)
  have hk₀T : (k₀ : Set X) ∈ T := by
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨k₀, hk₀, rfl⟩
  obtain ⟨b, hkb, hbmax⟩ := hTfin.exists_le_maximal hk₀T
  refine ⟨b, ⟨hTprop b hbmax.1, ?_⟩, hkb (hxk₀ rfl)⟩
  intro C' hC' hbC'
  obtain ⟨k', hk', hC'k'⟩ := exists_subset_of_isIrreducible_subset_sup S C' hC'.1 (hSeq ▸ hC'.2)
  have hk'T : (k' : Set X) ∈ T := by
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨k', hk', rfl⟩
  exact hC'k'.trans (hbmax.2 hk'T (hbC'.trans hC'k'))

theorem isClosed_of_isMaximalIrreducibleSubset {X : Type u} [TopologicalSpace X] {B C : Set X} (hB : IsClosed B) (hC : IsMaximalIrreducibleSubset B C) :
    IsClosed C := by
  have h1 : closure C ⊆ B := closure_minimal hC.prop.2 hB
  exact closure_subset_iff_isClosed.mp (hC.2 ⟨hC.prop.1.closure, h1⟩ subset_closure)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MaximalIrreducibleSubsets
