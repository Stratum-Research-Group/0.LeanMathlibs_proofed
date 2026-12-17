import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SameMemberPairs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.MemberTransformProduct Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.SameMemberPairs in
theorem separatePrimesOfSameMember_of_admissibleSequence (hMul : AdmissibleSequenceTransformMul.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hBun : AdmissibleSequenceBundleExceptional.{u}) (hProj : AdmissibleSequenceReindex.{u})
    (hSub : SncBoundaryOfDivisorsOfMembers.{u}) : SeparatePrimesOfSameMember.{u} := by
  intro k _ _ X p _ _ _ Z hZ N P ι _ σ M X' Ex hP hPZ hsnc hEx hExZ hX' hX'S hM hPP
  have hPc : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P j) := fun j => (hP j).1
  have hMc : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i) := fun i => by
    rw [hM i]
    exact isLocallyGeneratedByNonZeroDivisor_mul (isLocallyGeneratedByNonZeroDivisor_prod _ _ fun j _ => hPc j) (hX' i)
  obtain ⟨E, hEdef⟩ : ∃ E : Fin N ⊕ Fin Ex.length → X.IdealSheafData, E = Sum.elim P (fun e => Ex.get e) := ⟨_, rfl⟩
  have hE : ∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (E c) := by
    rw [hEdef]
    rintro (j | e)
    · exact hPc j
    · exact hEx _ (List.get_mem _ _)
  have hEs : ∀ x, IsSimpleNormalCrossingsBoundaryAt E [] x := fun x =>
    hSub X (Fin N) (Fin N ⊕ Fin Ex.length) P Ex E id Function.injective_id hE (by rw [hEdef]; exact fun _ => le_rfl) x (hsnc x)
  obtain ⟨F, hFdef⟩ : ∃ F : ι ⊕ ι → X.IdealSheafData, F = Sum.elim M X' := ⟨_, rfl⟩
  have hF : ∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F c) := by
    rw [hFdef]
    rintro (i | i)
    · exact hMc i
    · exact hX' i
  have hJZ : ((prodSupSameMemberPairs P σ).support : Set X) ⊆ Z := support_prodSupSameMemberPairs_subset P σ Z hPP
  obtain ⟨t₀, hr₀, hb₀, hinv₀, hs₀, -⟩ := principalizationWithSncBoundary_of_principalTransform snc_of_isSimpleNormalCrossingsPosition isSimpleNormalCrossingsPositionOfSnc strictTransform_isPrincipalTransform existsPrincipalTransform principalTransformUnique admissibleSequenceSmooth k X p (prodSupSameMemberPairs P σ)
    (interior_support_prodSupSameMemberPairs_eq_empty P σ hPc) (Fin N ⊕ Fin Ex.length) E hE hEs (ι ⊕ ι) F hF
  have hr : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (Sum.elim E F) []) t₀ := isReachableByAdmissibleBlowups_mono p hJZ hr₀
  have hall : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim E F i) := by
    rintro (j | j)
    · exact hE j
    · exact hF j
  have hnil : ∀ D ∈ ([] : List X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D := by simp
  obtain ⟨hM₀, hEx₀⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p Z _ _ _ t₀ hr hall hnil
  have eP : ∀ j, Sum.elim E F (Sum.inl (Sum.inl j)) = P j := fun j => by rw [hEdef]; rfl
  have eE : ∀ e, Sum.elim E F (Sum.inl (Sum.inr e)) = Ex.get e := fun e => by rw [hEdef]; rfl
  have eX : ∀ i, Sum.elim E F (Sum.inr (Sum.inr i)) = X' i := fun i => by rw [hFdef]; rfl
  have hdom : ∀ w : t₀.W, IsDomain (t₀.W.presheaf.stalk w) := fun w =>
    Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_isDomain_stalk (t₀.π ≫ p) (admissibleSequenceSmooth k X p Z _ _ _ t₀ hr).1 w
  have hG : ∀ i, ∃ G : t₀.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t₀.W) ⊆ supportUnion t₀.Ex ∧
      t₀.M (Sum.inr (Sum.inl i)) =
        (∏ j ∈ Finset.univ.filter (fun j => σ j = i), t₀.M (Sum.inl (Sum.inl j))) * t₀.M (Sum.inr (Sum.inr i)) * G :=
    fun i => exists_memberTransforms_eq_prod_mul_mul_of_eq_prod_mul hMul _ k X p Z _ _ _ t₀ hr hall hnil (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i))
      (fun j => Sum.inl (Sum.inl j)) (by rw [hEdef, hFdef]; exact hM i)
  choose G hGc hGs hGe using hG
  have hS : ∀ j, IsReducedPrimeDivisor (strictTransformReduced t₀.π Z (P j)) ∧ ¬ ((strictTransformReduced t₀.π Z (P j)).support : Set t₀.W) ⊆ t₀.π.base ⁻¹' Z ∧
      ∃ G' : t₀.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G' ∧
        (G'.support : Set t₀.W) ⊆ supportUnion t₀.Ex ∧ t₀.M (Sum.inl (Sum.inl j)) = strictTransformReduced t₀.π Z (P j) * G' := fun j => by
    have h1 := hPr k X p Z hZ _ _ _ t₀ hr (Sum.inl (Sum.inl j)) ((eP j).symm ▸ hP j) ((eP j).symm ▸ hPZ j)
    rw [eP j] at h1
    exact h1
  choose hSp hSn G' hG'c hG's hG'e using hS
  have hfin : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) (⟨t₀.W, t₀.π, fun i => t₀.M (Sum.inr (Sum.inl i)),
      List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inl (Sum.inr e))) ++ t₀.Ex⟩ : BlowupSequenceState X ι) := by
    have h1 := hProj k X p Z _ (ι ⊕ Fin Ex.length) (Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun e => Sum.inl (Sum.inr e)))
      (Sum.elim E F) [] t₀ hr
    have e2 : (Sum.elim E F) ∘ (Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun e => Sum.inl (Sum.inr e))) =
        Sum.elim M (fun e => Ex.get e) := by
      rw [hEdef, hFdef]
      funext c
      rcases c with i | e <;> rfl
    rw [e2] at h1
    exact hBun k X p Z ι M Ex _ h1
  have hsub : supportUnion t₀.Ex ⊆ supportUnion (List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inl (Sum.inr e))) ++ t₀.Ex) := by
    intro w hw
    rw [mem_supportUnion] at hw ⊢
    obtain ⟨D, hD, hw⟩ := hw
    exact ⟨D, List.mem_append_right _ hD, hw⟩
  have hXs : ∀ i, ((t₀.M (Sum.inr (Sum.inr i))).support : Set t₀.W) ⊆
      supportUnion (List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inl (Sum.inr e))) ++ t₀.Ex) := by
    intro i w hw
    have h1 := toBase_mem_support_of_mem_support_memberTransforms p Z _ _ t₀ hr (Sum.inr (Sum.inr i)) w hw
    rw [eX i] at h1
    obtain ⟨D, hD, hDw⟩ := (mem_supportUnion Ex _).1 (hX'S i h1)
    obtain ⟨e, rfl⟩ := List.get_of_mem hD
    have h2 := preimage_subset_support_union_of_isReachable p Z ((Sum.elim E F (Sum.inl (Sum.inr e))).support : Set X) (Sum.inl (Sum.inr e))
      (BlowupSequenceState.initial (Sum.elim E F) []) t₀ hr (fun x hx => Or.inl hx)
    rcases h2 (show t₀.π.base w ∈ ((Sum.elim E F (Sum.inl (Sum.inr e))).support : Set X) by rw [eE e]; exact hDw) with h3 | h3
    · rw [mem_supportUnion]
      exact ⟨_, List.mem_append_left _ ((List.mem_ofFn).2 ⟨e, rfl⟩), h3⟩
    · exact hsub h3
  refine ⟨⟨t₀.W, t₀.π, fun i => t₀.M (Sum.inr (Sum.inl i)),
      List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inl (Sum.inr e))) ++ t₀.Ex⟩,
    fun i => (∏ j ∈ Finset.univ.filter (fun j => σ j = i), G' j) * (t₀.M (Sum.inr (Sum.inr i)) * G i), hfin,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    refine isSimpleNormalCrossingsBoundaryAt_ofFn_append_of_sumElim _ _ _ w ?_
    refine hSub t₀.W (Fin N ⊕ Fin Ex.length) ((Fin N ⊕ Fin Ex.length) ⊕ Fin t₀.Ex.length) (fun i => t₀.M (Sum.inl i)) t₀.Ex _ id
      Function.injective_id ?_ ?_ w (hb₀ w)
    · rintro ((j | e) | e)
      · exact (hSp j).1
      · exact hM₀ _
      · exact hEx₀ _ (List.get_mem _ _)
    · rintro ((j | e) | e)
      · simp only [id, Sum.elim_inl]
        rw [hG'e j]
        exact mul_le_left _ _
      · exact le_rfl
      · exact le_rfl
  · intro D hD
    rcases List.mem_append.1 hD with h | h
    · obtain ⟨e, rfl⟩ := (List.mem_ofFn).1 h
      exact hM₀ _
    · exact hEx₀ D h
  · intro D hD
    rcases List.mem_append.1 hD with h | h
    · obtain ⟨e, rfl⟩ := (List.mem_ofFn).1 h
      intro w hw
      have h1 := toBase_mem_support_of_mem_support_memberTransforms p Z _ _ t₀ hr (Sum.inl (Sum.inr e)) w hw
      rw [eE e] at h1
      exact hExZ _ (List.get_mem _ _) h1
    · intro w hw
      have h1 : w ∈ t₀.π.base ⁻¹' ((prodSupSameMemberPairs P σ).support : Set X) := by
        rw [hs₀]
        exact (mem_supportUnion t₀.Ex w).2 ⟨D, h, hw⟩
      exact hJZ h1
  · exact fun i => isLocallyGeneratedByNonZeroDivisor_mul (isLocallyGeneratedByNonZeroDivisor_prod _ _ fun j _ => hG'c j) (isLocallyGeneratedByNonZeroDivisor_mul (hM₀ _) (hGc i))
  · exact fun i => support_mul_subset ((support_prod_subset _ _ _ fun j _ => hG's j).trans hsub) (support_mul_subset (hXs i) ((hGs i).trans hsub))
  · intro i
    change t₀.M (Sum.inr (Sum.inl i)) = _
    rw [hGe i, Finset.prod_congr rfl (fun j _ => hG'e j), Finset.prod_mul_distrib]
    simp only [mul_assoc]
  · intro a b hab hσ
    exact strictTransformReduced_sup_eq_top t₀.π Z (P a) (P b) hdom (hPc a) (hPc b) (hSp a) (hSp b) (hSn a) (hSn b) (hPP a b hab hσ) fun w =>
      have := hdom w
      isInvertibleIdeal_stalkIdeal_sup_of_isInvertibleAt t₀.π P σ w (hinv₀ w) a b hab hσ

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
