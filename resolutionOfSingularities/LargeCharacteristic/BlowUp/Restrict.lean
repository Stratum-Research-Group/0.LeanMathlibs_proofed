import LargeCharacteristic.BlowUp.Rees
import LargeCharacteristic.InverseImageIdeal
import LargeCharacteristic.BlowUp.Cartier

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

theorem isBlowUp_restrict {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (U : X.Opens) : IsBlowUp (J.comap U.ι) (π ∣_ U) := by
  have P := isPullback_morphismRestrict π U
  refine ⟨?_, fun T g hg => ?_⟩
  · unfold inverseImageIdeal
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartier_comap_of_isOpenImmersion hπ.1 _
  · have hg' : IsEffectiveCartier (inverseImageIdeal J (g ≫ U.ι)) := by
      unfold inverseImageIdeal
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨l, hl, hu⟩ := hπ.2 T (g ≫ U.ι) hg'
    refine ⟨P.lift g l hl.symm, P.lift_fst _ _ _, fun m hm => ?_⟩
    apply P.hom_ext
    · rw [hm, P.lift_fst]
    · rw [P.lift_snd]
      apply hu
      rw [Category.assoc, ← P.w, ← Category.assoc, hm]

theorem isBlowUp_unique {X W W' : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X} {π' : W' ⟶ X}
    (hπ : IsBlowUp J π) (hπ' : IsBlowUp J π') : ∃ e : W ≅ W', e.hom ≫ π' = π := by
  obtain ⟨a, ha, -⟩ := hπ'.2 W π hπ.1
  obtain ⟨b, hb, -⟩ := hπ.2 W' π' hπ'.1
  obtain ⟨l0, -, hu⟩ := hπ.2 W π hπ.1
  obtain ⟨l0', -, hu'⟩ := hπ'.2 W' π' hπ'.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact (hu _ (by simp only; rw [Category.assoc, hb, ha])).trans (hu _ (Category.id_comp π)).symm
  · exact (hu' _ (by simp only; rw [Category.assoc, ha, hb])).trans (hu' _ (Category.id_comp π')).symm

theorem isBlowUp_iso_comp {X W W' : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (e : W' ≅ W) : IsBlowUp J (e.hom ≫ π) := by
  refine ⟨?_, fun T g hg => ?_⟩
  · unfold inverseImageIdeal
    rw [Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartier_comap_of_isOpenImmersion hπ.1 e.hom
  · obtain ⟨l, hl, hu⟩ := hπ.2 T g hg
    refine ⟨l ≫ e.inv, by simp [hl], fun m hm => ?_⟩
    have : m ≫ e.hom = l := hu _ (by simp only at hm ⊢; rw [Category.assoc]; exact hm)
    rw [← this]
    simp

theorem isBlowUp_comp_iso {X Y W : Scheme.{u}} {J : X.IdealSheafData} (e : Y ≅ X) {π : W ⟶ Y}
    (hπ : IsBlowUp (J.comap e.hom) π) : IsBlowUp J (π ≫ e.hom) := by
  refine ⟨?_, fun T g hg => ?_⟩
  · unfold inverseImageIdeal
    rw [Scheme.IdealSheafData.comap_comp]
    exact hπ.1
  · have hg' : IsEffectiveCartier (inverseImageIdeal (J.comap e.hom) (g ≫ e.inv)) := by
      unfold inverseImageIdeal
      rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
      exact hg
    obtain ⟨l, hl, hu⟩ := hπ.2 T (g ≫ e.inv) hg'
    refine ⟨l, by
      show l ≫ π ≫ e.hom = g
      rw [← Category.assoc, hl, Category.assoc, e.inv_hom_id, Category.comp_id],
      fun m hm => hu m ?_⟩
    simp only at hm ⊢
    rw [← hm]
    simp

private theorem lift_eq_of_restrict {X W T : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    {U : X.Opens} (hπ : IsBlowUp (J.comap U.ι) (π ∣_ U)) (a : T ⟶ U.toScheme)
    (ha : IsEffectiveCartier (J.comap (a ≫ U.ι))) (k k' : T ⟶ W) (hk : k ≫ π = a ≫ U.ι)
    (hk' : k' ≫ π = a ≫ U.ι) : k = k' := by
  have P := isPullback_morphismRestrict π U
  have ha' : IsEffectiveCartier (inverseImageIdeal (J.comap U.ι) a) := by
    unfold inverseImageIdeal
    rw [← Scheme.IdealSheafData.comap_comp]
    exact ha
  obtain ⟨l, -, hu⟩ := hπ.2 T a ha'
  have e1 := hu (P.lift a k hk.symm) (P.lift_fst _ _ _)
  have e2 := hu (P.lift a k' hk'.symm) (P.lift_fst _ _ _)
  rw [← P.lift_snd a k hk.symm, ← P.lift_snd a k' hk'.symm, e1, e2]

private theorem exists_lift_of_restrict {X W T : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    {U : X.Opens} (hπ : IsBlowUp (J.comap U.ι) (π ∣_ U)) (a : T ⟶ U.toScheme)
    (ha : IsEffectiveCartier (J.comap (a ≫ U.ι))) : ∃ k : T ⟶ W, k ≫ π = a ≫ U.ι := by
  have ha' : IsEffectiveCartier (inverseImageIdeal (J.comap U.ι) a) := by
    unfold inverseImageIdeal
    rw [← Scheme.IdealSheafData.comap_comp]
    exact ha
  obtain ⟨l, hl, -⟩ := hπ.2 T a ha'
  exact ⟨l ≫ (π ⁻¹ᵁ U).ι, by rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hl]⟩

theorem isBlowUp_of_iSup_eq_top {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X} {ι : Type*}
    (U : ι → X.Opens) (hU : iSup U = ⊤) (h : ∀ i, IsBlowUp (J.comap (U i).ι) (π ∣_ U i)) :
    IsBlowUp J π := by
  refine ⟨?_, fun T g hg => ?_⟩
  · refine isEffectiveCartier_of_iSup_eq_top _ (fun i => π ⁻¹ᵁ U i) ?_ (fun i => ?_)
    · rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
    · have := (h i).1
      unfold inverseImageIdeal at this ⊢
      rwa [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
        Scheme.IdealSheafData.comap_comp] at this
  · have hV : TopologicalSpace.IsOpenCover (fun i => g ⁻¹ᵁ U i) := by
      change (⨆ i, g ⁻¹ᵁ U i) = ⊤
      rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
    let 𝒱 := T.openCoverOfIsOpenCover (fun i => g ⁻¹ᵁ U i) hV
    have hC : ∀ {S : Scheme.{u}} (o : S ⟶ T) [IsOpenImmersion o],
        IsEffectiveCartier (J.comap (o ≫ g)) := by
      intro S o _
      rw [Scheme.IdealSheafData.comap_comp]
      exact isEffectiveCartier_comap_of_isOpenImmersion hg o
    have hk : ∀ i, ∃ k : (g ⁻¹ᵁ U i).toScheme ⟶ W, k ≫ π = (g ⁻¹ᵁ U i).ι ≫ g := by
      intro i
      obtain ⟨k, hk⟩ := exists_lift_of_restrict (h i) (g ∣_ U i)
        (by rw [morphismRestrict_ι]; exact hC _)
      exact ⟨k, by rw [hk, morphismRestrict_ι]⟩
    choose k hk using hk
    have hcompat : ∀ i j : ι, pullback.fst (g ⁻¹ᵁ U i).ι (g ⁻¹ᵁ U j).ι ≫ k i =
        pullback.snd (g ⁻¹ᵁ U i).ι (g ⁻¹ᵁ U j).ι ≫ k j := by
      intro i j
      refine lift_eq_of_restrict (h i) (pullback.fst (g ⁻¹ᵁ U i).ι (g ⁻¹ᵁ U j).ι ≫ g ∣_ U i)
        ?_ _ _ ?_ ?_
      · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
        exact hC _
      · rw [Category.assoc, hk, Category.assoc, morphismRestrict_ι]
      · rw [Category.assoc, hk, Category.assoc, morphismRestrict_ι, ← Category.assoc,
          ← Category.assoc, pullback.condition]
    have hext : ∀ {Z : Scheme.{u}} (m m' : T ⟶ Z),
        (∀ i : ι, (g ⁻¹ᵁ U i).ι ≫ m = (g ⁻¹ᵁ U i).ι ≫ m') → m = m' :=
      fun m m' H => 𝒱.hom_ext m m' H
    let G : T ⟶ W := 𝒱.glueMorphisms k hcompat
    have hG : ∀ i : ι, (g ⁻¹ᵁ U i).ι ≫ G = k i := fun i => 𝒱.ι_glueMorphisms k hcompat i
    refine ⟨G, ?_, fun m hm => ?_⟩
    · refine hext _ _ fun i => ?_
      rw [← Category.assoc, hG, hk]
    · simp only at hm
      refine hext _ _ fun i => ?_
      rw [hG]
      refine lift_eq_of_restrict (h i) (g ∣_ U i) ?_ _ _ ?_ ?_
      · rw [morphismRestrict_ι]
        exact hC _
      · rw [Category.assoc, hm, morphismRestrict_ι]
      · rw [hk, morphismRestrict_ι]

theorem comap_fromSpec_eq_specIdealSheaf {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) : J.comap U.2.fromSpec = specIdealSheaf (J.ideal U) := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : (V : (Spec Γ(X, U)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ (U : X.Opens) :=
    le_top.trans (IsAffineOpen.fromSpec_preimage_self (hU := U.2)).ge
  rw [show J.comap U.2.fromSpec = inverseImageIdeal J U.2.fromSpec from rfl,
    inverseImageIdeal_ideal J U.2.fromSpec U V hV, specIdealSheaf,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  rw [Scheme.Hom.appLE]
  erw [IsAffineOpen.fromSpec_app_self (hU := U.2)]
  rw [Category.assoc, ← Functor.map_comp]
  rfl

end LargeCharacteristic.BlowUp
