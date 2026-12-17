import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrongResolution.PrincipalizationWithRadicalCenters
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace PrincipalizationInvariant

def PrincipalizationInvariantAt {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {ι κ : Type} {n : ℕ}
    (e : ι ≃ Fin n) (E : ι → X.IdealSheafData) (F : κ → X.IdealSheafData) {L : List X.IdealSheafData}
    (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I L) (i : ℕ) : Prop :=
  ∃ (Em : ι → (s.toSequenceOfBlowups.schemeAt i).IdealSheafData) (Fm : κ → (s.toSequenceOfBlowups.schemeAt i).IdealSheafData)
    (Exc : List (s.toSequenceOfBlowups.schemeAt i).IdealSheafData),
    IsReachableByAdmissibleBlowups p (I.support : Set X) (BlowupSequenceState.initial (Sum.elim E F) [])
      (⟨s.toSequenceOfBlowups.schemeAt i, s.toSequenceOfBlowups.projectionToBase i, Sum.elim Em Fm, ⊤ :: Exc⟩ : BlowupSequenceState X (ι ⊕ κ)) ∧
    s.boundary i = List.ofFn (fun a => Em (e.symm a)) ++ Exc ∧
    (∀ j, F j ≠ I → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Fm j)) ∧ (∀ j, F j = I → Fm j = s.ideal i) ∧
    (∀ D ∈ Exc, ∀ w ∈ D.support, (s.toSequenceOfBlowups.projectionToBase i).base w ∈ I.support) ∧
    (∀ w ∈ (s.ideal i).support, (s.toSequenceOfBlowups.projectionToBase i).base w ∈ I.support) ∧
    ∀ w, ∃ m ∈ stalkMonomialSubmonoid Exc w, stalkIdeal (I.comap (s.toSequenceOfBlowups.projectionToBase i)) w = stalkIdeal (s.ideal i) w * m

theorem isEmpty_top_subscheme (X : Scheme.{u}) : IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  refine ⟨fun x => ?_⟩
  have h : (⊤ : X.IdealSheafData).subschemeι x ∈ ((⊤ : X.IdealSheafData).support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  rw [Scheme.IdealSheafData.support_top] at h
  exact h

theorem principalizationInvariantAt_zero {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    {ι κ : Type} {n : ℕ} (e : ι ≃ Fin n) (E : ι → X.IdealSheafData) (F : κ → X.IdealSheafData)
    (hF : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F j))
    (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I (List.ofFn (fun a => E (e.symm a)))) : PrincipalizationInvariantAt p I e E F s 0 := by
  have hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.toSequenceOfBlowups.projectionToBase 0) (⊤ : X.IdealSheafData) := by
    rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase_zero]
    exact Desingularization.Blowup.isBlowupAlongIdealSheaf_iso_hom_top _
  have := isEmpty_top_subscheme X
  refine ⟨fun a => (E a).comap (s.toSequenceOfBlowups.projectionToBase 0), fun j => (F j).comap (s.toSequenceOfBlowups.projectionToBase 0), [], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine Relation.ReflTransGen.single ⟨⊤, s.toSequenceOfBlowups.projectionToBase 0, hf, Desingularization.Blowup.smooth_of_isEmpty _, ?_,
      (Category.comp_id _).symm, ?_, [], List.Forall₂.nil, ?_⟩
    · intro x hx
      exact False.elim hx
    · rintro (a | j)
      · exact isPrincipalTransform_comap_of_center_top _ _
      · exact isPrincipalTransform_comap_of_center_top _ _
    · exact congrArg (fun D => [D]) (Scheme.IdealSheafData.comap_top (s.toSequenceOfBlowups.projectionToBase 0)).symm
  · rw [s.boundary_zero, List.map_ofFn, List.append_nil]
    rfl
  · intro j _
    rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase_zero]
    exact (hF j).comap_iso _
  · intro j hj
    show (F j).comap _ = _
    rw [s.ideal_zero, hj]
  · intro D hD
    exact absurd hD (by simp)
  · intro w hw
    rw [s.ideal_zero, Scheme.IdealSheafData.support_comap] at hw
    exact hw
  · intro w
    exact ⟨1, one_mem _, by rw [s.ideal_zero, mul_one]⟩

theorem principalizationInvariantAt_succ (hSt : StrictTransformIsPrincipalTransform.{u}) (hE : ExistsPrincipalTransform.{u}) (hS : AdmissibleSequenceSmooth.{u})
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (I : X.IdealSheafData)
    {ι κ : Type} {n : ℕ} (e : ι ≃ Fin n) (E : ι → X.IdealSheafData) (F : κ → X.IdealSheafData)
    {L : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I L) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length)
    (hsnc : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition (s.toSequenceOfBlowups.projectionToBase i ≫ p) (s.boundary i))
    (h : PrincipalizationInvariantAt p I e E F s i) : PrincipalizationInvariantAt p I e E F s (i + 1) := by
  obtain ⟨Em, Fm, Exc, hR, hB, hFc, hFI, hExS, hIdS, hM⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hS k X p _ _ _ _ _ hR
  have h1' : Smooth (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h1
  have h2' : LocallyOfFiniteType (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h2
  have h3' : QuasiCompact (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h3
  set f := s.toSequenceOfBlowups.transitionMapSucc i with hfdef
  set C := s.toSequenceOfBlowups.center i with hCdef
  have hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C := s.toSequenceOfBlowups.isBlowup i hi
  have hCs : Smooth (C.subschemeι ≫ s.toSequenceOfBlowups.projectionToBase i ≫ p) := s.center_smooth i hi
  have hπ : s.toSequenceOfBlowups.projectionToBase (i + 1) = f ≫ s.toSequenceOfBlowups.projectionToBase i :=
    (s.toSequenceOfBlowups.transitionMap_comp_projectionToBase (Nat.le_succ i)).symm
  have hsucc : C.comap f * s.ideal (i + 1) = (s.ideal i).comap f := s.ideal_succ i hi
  have hle : s.ideal i ≤ C := s.ideal_vanishes i hi
  have hst : ∀ H ∈ s.boundary i, IsPrincipalTransform f C H (Desingularization.Blowup.strictTransform f C H) := fun H hH =>
    hSt k _ (s.toSequenceOfBlowups.projectionToBase i ≫ p) _ f C hf hCs (s.boundary i) (s.center_snc i hi) H hH (hsnc.1 H hH)
  have hCsupp : ∀ w ∈ C.support, (s.toSequenceOfBlowups.projectionToBase i).base w ∈ I.support := fun w hw =>
    hIdS w (Scheme.IdealSheafData.support_antitone hle hw)
  have key : ∀ j, ∃ H' : (s.toSequenceOfBlowups.schemeAt (i + 1)).IdealSheafData, IsPrincipalTransform f C (Fm j) H' ∧
      (F j ≠ I → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H') ∧ (F j = I → H' = s.ideal (i + 1)) := by
    intro j
    by_cases hj : F j = I
    · exact ⟨s.ideal (i + 1), by rw [hFI j hj]; exact isPrincipalTransform_of_comap_mul_eq f C _ _ hsucc hle, fun h => absurd hj h, fun _ => rfl⟩
    · obtain ⟨H', hH1, hH2⟩ := hE k _ (s.toSequenceOfBlowups.projectionToBase i ≫ p) _ f C hf hCs (Fm j) (hFc j hj)
      exact ⟨H', hH1, fun _ => hH2, fun h => absurd h hj⟩
  choose Fm' hF1 hF2 hF3 using key
  have hEmB : ∀ a, Em a ∈ s.boundary i := by
    intro a
    rw [hB]
    refine List.mem_append_left _ ?_
    rw [List.mem_ofFn]
    exact ⟨e a, by simp⟩
  have hExB : ∀ D ∈ Exc, D ∈ s.boundary i := fun D hD => by
    rw [hB]
    exact List.mem_append_right _ hD
  refine ⟨fun a => Desingularization.Blowup.strictTransform f C (Em a), Fm', Exc.map (Desingularization.Blowup.strictTransform f C) ++ [C.comap f],
    ?_, ?_, hF2, hF3, ?_, ?_, ?_⟩
  · refine hR.tail ⟨C, f, hf, hCs, hCsupp, hπ, ?_, ⊤ :: Exc.map (Desingularization.Blowup.strictTransform f C), ?_, rfl⟩
    · rintro (a | j)
      · exact hst _ (hEmB a)
      · exact hF1 j
    · refine List.Forall₂.cons (isPrincipalTransform_top f C) ?_
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact fun D hD => hst D (hExB D hD)
  · rw [s.boundary_succ i hi, hB, List.map_append, List.map_ofFn, List.append_assoc]
    rfl
  · intro D hD w hw
    rw [hπ]
    rcases List.mem_append.1 hD with hD | hD
    · obtain ⟨D0, hD0, rfl⟩ := List.mem_map.1 hD
      exact hExS D0 hD0 _ (mem_support_of_isPrincipalTransform (hst D0 (hExB D0 hD0)) w hw)
    · rw [List.mem_singleton] at hD
      subst hD
      rw [Scheme.IdealSheafData.support_comap] at hw
      exact hCsupp _ hw
  · intro w hw
    rw [hπ]
    exact hIdS _ (mem_support_of_isPrincipalTransform (isPrincipalTransform_of_comap_mul_eq f C _ _ hsucc hle) w hw)
  · intro w
    obtain ⟨m, hm, hmeq⟩ := hM (f.base w)
    refine ⟨stalkIdeal (C.comap f) w * Ideal.map (f.stalkMap w).hom m,
      mul_mem (Submonoid.subset_closure ⟨_, by simp, rfl⟩) (map_mem_stalkMonomialSubmonoid f C Exc _ (by simp) ?_ w m hm), ?_⟩
    · intro D hD
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hD), hst D (hExB D hD)⟩
    · rw [hπ, Scheme.IdealSheafData.comap_comp, stalkIdeal_comap, hmeq, Ideal.map_mul, ← stalkIdeal_comap, ← hsucc, stalkIdeal_mul]
      ac_rfl

end PrincipalizationInvariant

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalizationInvariant in
theorem principalizationWithSncBoundary_of_principalTransform (hTo : SncOfIsSimpleNormalCrossingsPosition.{u}) (hOf : IsSimpleNormalCrossingsPositionOfSnc.{u}) (hSt : StrictTransformIsPrincipalTransform.{u}) (hE : ExistsPrincipalTransform.{u}) (hU : PrincipalTransformUnique.{u})
    (hS : AdmissibleSequenceSmooth.{u}) : PrincipalizationWithSncBoundary.{u} := by
  have _ := hU
  intro k _ _ X p _ _ _ I hI ι _ E hEc hEs κ _ F hFc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  have hL : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p (List.ofFn (fun a => E (e.symm a))) := by
    refine hOf k X p _ ?_ (fun x => isSimpleNormalCrossingsBoundaryAt_ofFn e E x (hEs x))
    intro D hD
    rw [List.mem_ofFn] at hD
    obtain ⟨a, rfl⟩ := hD
    exact hEc _
  have hN := nonzeroOnComponents_of_interior_support_eq_empty I hI
  obtain ⟨s, hs⟩ : ∃ s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I (List.ofFn (fun a => E (e.symm a))), s.lastIdeal = ⊤ :=
    ⟨Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters.{u} k X p I hN _ hL,
      Desingularization.LogResolution.CharZeroEmbeddedResolution.isFunctorialPrincipalization_principalizationWithRadicalCenters.lastIdeal_eq_top k X p I hN _ hL⟩
  have hsnc := s.inStrictNormalCrossingPosition_boundary_of_isNoetherian hL
  have hinv : ∀ i, i ≤ s.toSequenceOfBlowups.length → PrincipalizationInvariantAt p I e E F s i := by
    intro i
    induction i with
    | zero => exact fun _ => principalizationInvariantAt_zero p I e E F hFc s
    | succ i ih => exact fun hi => principalizationInvariantAt_succ hSt hE hS p I e E F s i hi (hsnc i (Nat.le_of_succ_le hi)) (ih (Nat.le_of_succ_le hi))
  obtain ⟨Em, Fm, Exc, hR, hB, -, hFI, hExS, -, hM⟩ := hinv _ le_rfl
  have hs' : s.ideal s.toSequenceOfBlowups.length = ⊤ := hs
  obtain ⟨h1, h2, h3, -⟩ := hS k X p _ _ _ _ _ hR
  have h1' : Smooth (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h1
  have h2' : LocallyOfFiniteType (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h2
  have h3' : QuasiCompact (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h3
  have hgood := hTo k _ (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) _ (hsnc _ le_rfl)
  have hM' : ∀ w, ∃ m ∈ stalkMonomialSubmonoid Exc w, stalkIdeal (I.comap (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length)) w = m := by
    intro w
    obtain ⟨m, hm, h⟩ := hM w
    rw [hs', stalkIdeal_top, Ideal.top_mul] at h
    exact ⟨m, hm, h⟩
  refine ⟨⟨_, _, Sum.elim Em Fm, ⊤ :: Exc⟩, hR, fun w => isSimpleNormalCrossingsBoundaryAt_of_list e Em Exc _ hB w (hgood w), ?_, ?_, ?_⟩
  · intro w
    obtain ⟨m, hm, h⟩ := hM' w
    show Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsInvertibleIdeal _ _
    rw [h]
    refine isInvertibleIdeal_of_mem_stalkMonomialSubmonoid Exc w ?_ m hm
    intro D hD
    have hD' : D ∈ s.boundary s.toSequenceOfBlowups.length := by
      rw [hB]
      exact List.mem_append_right _ hD
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hD'
    exact Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SupportComplement.isInvertibleAt_of_isSncAt _ w (hgood w) (Sum.inl j)
  · ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · intro hw
      have hw' : w ∈ (I.comap (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length)).support := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hw
      rw [mem_support_iff_stalkIdeal_ne_top] at hw'
      obtain ⟨m, hm, h⟩ := hM' w
      by_contra hcon
      refine hw' (h.trans (eq_top_of_mem_stalkMonomialSubmonoid Exc w ?_ m hm))
      intro D hD
      by_contra hne
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem ⊤ hD)
      exact hcon ⟨j, by rw [hj]; exact (mem_support_iff_stalkIdeal_ne_top D w).2 hne⟩
    · rintro ⟨j, hj⟩
      rcases List.mem_cons.1 (List.get_mem (⊤ :: Exc) j) with h | h
      · rw [h] at hj
        exact absurd (stalkIdeal_top w) ((mem_support_iff_stalkIdeal_ne_top _ w).1 hj)
      · exact hExS _ h w hj
  · intro j hj
    exact (hFI j hj).trans hs'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
