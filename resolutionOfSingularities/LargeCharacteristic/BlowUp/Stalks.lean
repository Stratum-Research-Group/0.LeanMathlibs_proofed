import Mathlib

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

theorem exists_le_of_specializes_isOpenImmersion {A : CommRingCat.{u}} {W : Scheme.{u}}
    (ι : Spec A ⟶ W) [IsOpenImmersion ι] (P : PrimeSpectrum A) (w' : W)
    (h : w' ⤳ ι (P : Spec A)) : ∃ P' : PrimeSpectrum A, P' ≤ P ∧ ι (P' : Spec A) = w' := by
  have hmem : w' ∈ Set.range ι :=
    h.mem_open ι.isOpenEmbedding.isOpen_range ⟨P, rfl⟩
  obtain ⟨P', rfl⟩ := hmem
  exact ⟨P', (PrimeSpectrum.le_iff_specializes _ _).mpr
    ((ι.isOpenEmbedding.isInducing.specializes_iff).mp h), rfl⟩

private noncomputable def stalkMapIso {A : CommRingCat.{u}} {W : Scheme.{u}} (ι : Spec A ⟶ W)
    [IsOpenImmersion ι] (x : Spec A) :
    W.presheaf.stalk (ι x) ≅ (Spec A).presheaf.stalk x :=
  asIso (ι.stalkMap x)

private lemma stalkMapIso_hom {A : CommRingCat.{u}} {W : Scheme.{u}} (ι : Spec A ⟶ W)
    [IsOpenImmersion ι] (x : Spec A) : (stalkMapIso ι x).hom = ι.stalkMap x := rfl

theorem stalk_isOpenImmersion_spec {A : CommRingCat.{u}} {W : Scheme.{u}} (ι : Spec A ⟶ W)
    [IsOpenImmersion ι] :
    ∃ e : ∀ P : PrimeSpectrum A,
        W.presheaf.stalk (ι (P : Spec A)) ≅ CommRingCat.of (Localization.AtPrime P.asIdeal),
      ∀ (P P' : PrimeSpectrum A) (h : P' ≤ P) (a : A),
        (e P').hom.hom ((W.presheaf.stalkSpecializes
            (((PrimeSpectrum.le_iff_specializes P' P).mp h).map ι.continuous)).hom
          ((e P).inv.hom (algebraMap A (Localization.AtPrime P.asIdeal) a))) =
          algebraMap A (Localization.AtPrime P'.asIdeal) a := by
  refine ⟨fun P => stalkMapIso ι P ≪≫ Spec.stalkIso A P, fun P P' h a => ?_⟩
  have hs : (P' : Spec A) ⤳ (P : Spec A) := (PrimeSpectrum.le_iff_specializes P' P).mp h
  have h2 : W.presheaf.stalkSpecializes (hs.map ι.continuous) ≫ (stalkMapIso ι P').hom =
      (stalkMapIso ι P).hom ≫ (Spec A).presheaf.stalkSpecializes hs := by
    exact ι.stalkSpecializes_stalkMap (P' : Spec A) (P : Spec A) hs
  have key : CommRingCat.ofHom (algebraMap A (Localization.AtPrime P.asIdeal)) ≫
      (stalkMapIso ι P ≪≫ Spec.stalkIso A P).inv ≫
      W.presheaf.stalkSpecializes (hs.map ι.continuous) ≫
      (stalkMapIso ι P' ≪≫ Spec.stalkIso A P').hom =
      CommRingCat.ofHom (algebraMap A (Localization.AtPrime P'.asIdeal)) := by
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    have h3 : (Spec A).presheaf.germ ⊤ (P : Spec A) trivial ≫
        (Spec A).presheaf.stalkSpecializes hs = (Spec A).presheaf.germ ⊤ (P' : Spec A) trivial :=
      TopCat.Presheaf.germ_stalkSpecializes _ _ _
    rw [Spec.algebraMap_stalkIso_inv_assoc, reassoc_of% h2, Iso.inv_hom_id_assoc]
    erw [reassoc_of% h3]
    rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f.hom a) key

end LargeCharacteristic.BlowUp
