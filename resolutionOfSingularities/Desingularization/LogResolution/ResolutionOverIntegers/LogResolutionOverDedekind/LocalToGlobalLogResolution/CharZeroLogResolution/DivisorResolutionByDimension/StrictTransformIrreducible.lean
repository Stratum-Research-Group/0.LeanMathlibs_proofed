import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace LevelReachability

theorem isIrreducible_preimage_inter_of_isIso {W X : Scheme.{u}} (π : W ⟶ X) (V : X.Opens) [IsIso (π ∣_ V)] (A : Set X) (hA : IsIrreducible A)
    (hne : (A ∩ V).Nonempty) : IsIrreducible (π.base ⁻¹' (A ∩ V)) := by
  set g : V.toScheme ⟶ W := inv (π ∣_ V) ≫ (π ⁻¹ᵁ V).ι with hg
  have hgπ : g ≫ π = V.ι := by
    rw [hg, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hirr : IsIrreducible (V.ι.base ⁻¹' A) := by
    refine ⟨?_, hA.2.preimage V.ι.isOpenEmbedding⟩
    obtain ⟨x, hxA, hxV⟩ := hne
    exact ⟨⟨x, hxV⟩, hxA⟩
  have himg : π.base ⁻¹' (A ∩ V) = g.base '' (V.ι.base ⁻¹' A) := by
    ext w
    constructor
    · rintro ⟨hwA, hwV⟩
      have e1 : V.ι.base ((π ∣_ V).base ⟨w, hwV⟩) = π.base w := by
        have := congrArg (fun h => h.base ⟨w, hwV⟩) (morphismRestrict_ι π V)
        exact this
      have e2 : (inv (π ∣_ V)).base ((π ∣_ V).base ⟨w, hwV⟩) = ⟨w, hwV⟩ := by
        have := congrArg (fun h => h.base ⟨w, hwV⟩) (IsIso.hom_inv_id (π ∣_ V))
        exact this
      refine ⟨(π ∣_ V).base ⟨w, hwV⟩, ?_, ?_⟩
      · show V.ι.base _ ∈ A
        rw [e1]
        exact hwA
      · show (π ⁻¹ᵁ V).ι.base ((inv (π ∣_ V)).base _) = w
        rw [e2]
        rfl
    · rintro ⟨v, hv, rfl⟩
      have e : π.base (g.base v) = V.ι.base v := congrArg (fun h => h.base v) hgπ
      show π.base (g.base v) ∈ A ∩ V
      rw [e]
      exact ⟨hv, v.2⟩
  rw [himg]
  exact hirr.image _ g.base.hom.2.continuousOn

theorem exists_eq_closure_of_subset_union_of_isClosed {W : Type*} [TopologicalSpace W] {q : ℕ} (V : Fin q → TopologicalSpace.Closeds W) (S T0 B : Set W)
    (hirr : ∀ j, IsIrreducible (V j : Set W)) (hU : (⋃ j, (V j : Set W)) = S) (hT : IsIrreducible T0) (hTS : T0 ⊆ S)
    (hB : IsClosed B) (hS : S ⊆ T0 ∪ B) (hd : Disjoint T0 B) : ∃ j, (V j : Set W) = closure T0 := by
  have hScl : IsClosed S := hU ▸ isClosed_iUnion_of_finite fun j => (V j).isClosed
  have hcS : closure T0 ⊆ S := closure_minimal hTS hScl
  obtain ⟨z, hz, hsub⟩ := (isIrreducible_iff_sUnion_isClosed.1 hT.closure)
    (Finset.univ.image fun j => (V j : Set W)) (by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact (V j).isClosed) (by
      intro x hx
      have hx' := hcS hx
      rw [← hU] at hx'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx'
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), hj⟩)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨j, subset_antisymm ?_ hsub⟩
  have hVj : (V j : Set W) ⊆ closure T0 ∪ B := by
    intro x hx
    have : x ∈ S := hU ▸ Set.mem_iUnion.2 ⟨j, hx⟩
    exact (hS this).imp (fun h => subset_closure h) id
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 (hirr j).2) _ _ isClosed_closure hB hVj with h | h
  · exact h
  · obtain ⟨x, hx⟩ := hT.1
    exact absurd (h (hsub (subset_closure hx))) (Set.disjoint_left.1 hd hx)

open Classical in
theorem isSimpleNormalCrossingsBoundaryAt_strictTransformReduced {W X : Scheme.{u}} [IsNoetherian W] (π : W ⟶ X) (Z : Set X) (hZ : IsClosed Z)
    (hiso : IsIso (π ∣_ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens))) (P : X.IdealSheafData) (hP : IsIrreducible (P.support : Set X))
    (hpair : ∀ w, IsSimpleNormalCrossingsAt W (π.base ⁻¹' (P.support : Set X)) w) (w : W) :
    IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => strictTransformReduced π Z P) [] w := by
  have hcl : IsClosed (π.base ⁻¹' (P.support : Set X)) := P.support.isClosed.preimage π.base.hom.2
  obtain ⟨q, V, hV⟩ := existsIrreducibleComponentList W (π.base ⁻¹' (P.support : Set X)) hcl
  have hb : IsSimpleNormalCrossingsBoundaryAt (fun j => Scheme.IdealSheafData.vanishingIdeal (V j)) [] w := sncComponentsOfSimpleNormalCrossingsAt W _ q V hV w (hpair w)
  by_cases hsub : (P.support : Set X) ⊆ Z
  · have htop : strictTransformReduced π Z P = ⊤ := by
      unfold strictTransformReduced
      rw [← Scheme.IdealSheafData.vanishingIdeal_bot]
      congr 1
      ext x
      simp [Set.sdiff_eq_empty.2 hsub]
    refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := Fin q ⊕ Fin ([] : List W.IdealSheafData).length) (fun _ => none) ?_ ?_ ?_ hb
    · intro j j' i h
      simp at h
    · rintro (j | j) -
      · show stalkIdeal (strictTransformReduced π Z P) w = ⊤
        rw [htop, PrincipalizationInvariant.stalkIdeal_top]
      · exact absurd j.2 (by simp)
    · intro j i h
      simp at h
  · have hne : ((P.support : Set X) ∩ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens)).Nonempty := by
      obtain ⟨x, hx, hxZ⟩ := Set.not_subset.1 hsub
      exact ⟨x, hx, hxZ⟩
    have hT : IsIrreducible (π.base ⁻¹' ((P.support : Set X) \ Z)) :=
      isIrreducible_preimage_inter_of_isIso π (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens) _ hP hne
    obtain ⟨j, hj⟩ := exists_eq_closure_of_subset_union_of_isClosed V _ (π.base ⁻¹' ((P.support : Set X) \ Z)) (π.base ⁻¹' Z) hV.1 hV.2.1 hT
      (Set.preimage_mono Set.sdiff_subset) (hZ.preimage π.base.hom.2) (by
        intro x hx
        by_cases hxZ : π.base x ∈ Z
        · exact Or.inr hxZ
        · exact Or.inl ⟨hx, hxZ⟩) (by
        rw [Set.disjoint_left]
        intro x hx hx'
        exact hx.2 hx')
    have hst : strictTransformReduced π Z P = Scheme.IdealSheafData.vanishingIdeal (V j) := by
      unfold strictTransformReduced
      congr 1
      exact TopologicalSpace.Closeds.ext hj.symm
    refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := Fin q ⊕ Fin ([] : List W.IdealSheafData).length)
      (fun c => match c with
        | Sum.inl _ => some (Sum.inl j)
        | Sum.inr _ => none) ?_ ?_ ?_ hb
    · rintro (c | c) (c' | c') i h h'
      · rfl
      · exact absurd c'.2 (by simp)
      · exact absurd c.2 (by simp)
      · exact absurd c.2 (by simp)
    · rintro (c | c) h
      · simp at h
      · exact absurd c.2 (by simp)
    · rintro (c | c) i h
      · simp only [Option.some.injEq] at h
        subst h
        show stalkIdeal (strictTransformReduced π Z P) w = stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (V j)) w
        rw [hst]
      · exact absurd c.2 (by simp)

theorem exists_forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} (l : List α) (h : ∀ a ∈ l, ∃ b, R a b) : ∃ l', List.Forall₂ R l l' := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

end LevelReachability

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
