import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.PushForwardRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.ClosedSubschemeStrictTransform in
theorem pushForwardAdmissibleSequence : PushForwardAdmissibleSequence.{u} := by
  intro k _ _ X p _ _ _ P hP hreg κ C hC _ Zt Z hZ hZt hPZ tt htt
  have hsm : Smooth (P.subschemeι ≫ p) := smoothOfRegularOfCharZero k _ _ (isRegularLocalRing_stalk_of_isSimpleNormalCrossingsBoundaryAt P hreg)
  have key : ∃ (t : BlowupSequenceState X κ) (j : tt.W ⟶ t.W), IsReachableByAdmissibleBlowups p (P.subschemeι.base '' Zt) (BlowupSequenceState.initial C []) t ∧
      IsClosedImmersion j ∧ j ≫ t.π = tt.π ≫ P.subschemeι ∧ (∀ c, (t.M c).comap j = tt.M c) ∧
      t.Ex.map (fun D => D.comap j) = tt.Ex := by
    induction htt with
    | refl =>
      exact ⟨BlowupSequenceState.initial C [], P.subschemeι, Relation.ReflTransGen.refl,
        inferInstanceAs (IsClosedImmersion P.subschemeι),
        (Category.comp_id _).trans (Category.id_comp _).symm, fun c => rfl, rfl⟩
    | @tail ss tt hss hst ih =>
      obtain ⟨s, j, hs, hj, hsq, hM, hEx⟩ := ih
      obtain ⟨htS, -, -, -⟩ := admissibleSequenceSmooth k P.subscheme (P.subschemeι ≫ p) Zt κ _ [] tt (hss.tail hst)
      obtain ⟨Ct, ft, hft, hCs, hCZ, hπ, hTM, Ext', hTE, hE⟩ := hst
      obtain ⟨hsS, hsF, hsQ, -⟩ := admissibleSequenceSmooth k X p _ κ C [] s hs
      have : IsLocallyNoetherian s.W := LocallyOfFiniteType.isLocallyNoetherian (s.π ≫ p)
      obtain ⟨hcM, hcE⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p _ κ C [] s hs hC (by simp)
      obtain ⟨W', f, j', hf, hj', hsq'⟩ := exists_isBlowupAlongIdealSheaf_closedImmersion_comm j Ct ft hft
      have hCsm : Smooth ((Ct.subschemeι ≫ j).ker.subschemeι ≫ s.π ≫ p) := by
        refine smooth_ker_subschemeι_comp j Ct (s.π ≫ p) ?_
        rw [← Category.assoc j, hsq, Category.assoc]
        exact hCs
      choose M' hM' _ using fun c => existsPrincipalTransform k s.W (s.π ≫ p) W' f _ hf hCsm (s.M c) (hcM c)
      obtain ⟨Ex', hEx'⟩ := exists_forall₂_of_forall_exists (R := IsPrincipalTransform f (Ct.subschemeι ≫ j).ker) s.Ex fun D hD =>
        (existsPrincipalTransform k s.W (s.π ≫ p) W' f _ hf hCsm D (hcE D hD)).imp fun _ h => h.1
      have hdom : ∀ x' : tt.W, IsDomain (tt.W.presheaf.stalk x') := fun x' =>
        Desingularization.LogResolution.CharZeroEmbeddedResolution.isDomain_stalk_of_smooth (tt.π ≫ P.subschemeι ≫ p) x'
      have huniq := principalTransformUnique tt.W ss.W ft Ct hft hdom
      have hres : ∀ (H : s.W.IdealSheafData) (H' : W'.IdealSheafData), IsPrincipalTransform f (Ct.subschemeι ≫ j).ker H H' →
          IsPrincipalTransform ft Ct (H.comap j) (H'.comap j') := fun H H' h => by
        have h1 := isPrincipalTransform_comap_of_isClosedImmersion j j' f ft hsq' _ H (ker_le_ker_subschemeι_comp j Ct) H' h
        rwa [comap_ker_subschemeι_comp_eq] at h1
      refine ⟨⟨W', f ≫ s.π, M', Ex' ++ [(Ct.subschemeι ≫ j).ker.comap f]⟩, j',
        hs.tail ⟨(Ct.subschemeι ≫ j).ker, f, hf, hCsm, ?_, rfl, hM', Ex', hEx', rfl⟩, hj', ?_, ?_, ?_⟩
      · rw [support_ker_subschemeι_comp_eq_image]
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨ss.π.base y, hCZ hy, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
      · show j' ≫ f ≫ s.π = tt.π ≫ P.subschemeι
        rw [hπ, ← Category.assoc, hsq', Category.assoc, hsq, Category.assoc]
      · intro c
        exact huniq (ss.M c) _ _ (hM c ▸ hres _ _ (hM' c)) (hTM c)
      · show (Ex' ++ [(Ct.subschemeι ≫ j).ker.comap f]).map (fun D => D.comap j') = tt.Ex
        rw [hE, List.map_append, map_eq_of_forall₂_map (fun D => D.comap j) (fun D => D.comap j') hres
          (fun a b b' => huniq a b b') hEx' (hEx ▸ hTE), List.map_singleton,
          ← Scheme.IdealSheafData.comap_comp, hsq',
          Scheme.IdealSheafData.comap_comp, comap_ker_subschemeι_comp_eq]
  obtain ⟨t, j, ht, hj, hsq, hM, hEx⟩ := key
  obtain ⟨a, ha, hsa⟩ := admissibleSequenceIsBlowup k P.subscheme (P.subschemeι ≫ p) Zt κ _ [] tt htt
  obtain ⟨b, hb, hsb⟩ := admissibleSequenceIsBlowup k X p _ κ C [] t ht
  have hred : IsReduced P.subscheme := by
    have : ∀ x : P.subscheme, _root_.IsReduced (P.subscheme.presheaf.stalk x) := fun x => by
      have := Desingularization.LogResolution.CharZeroEmbeddedResolution.isDomain_stalk_of_smooth (P.subschemeι ≫ p) x
      infer_instance
    exact isReduced_of_isReduced_stalk _
  exact ⟨t, j, ht, hj, hsq, range_eq_support_strictTransformReduced P hP.2.2 Z hZ hPZ tt.π t.π j hsq a b ha hb
    ((Set.image_mono hsa).trans hZt) (hsb.trans hZt), hM, hEx⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
