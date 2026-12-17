import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {X Y S : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource P]
    (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) (hg : P g) : P (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (coprodOpenCover.{_, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · show P (coprod.inl ≫ coprod.desc f g)
    rw [coprod.inl_desc]
    exact hf
  · show P (coprod.inr ≫ coprod.desc f g)
    rw [coprod.inr_desc]
    exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.surjective_coprod_desc_id (g : Y ⟶ X) : Surjective (coprod.desc (𝟙 X) g) := by
  refine ⟨fun x => ⟨(coprod.inl : X ⟶ X ⨿ Y) x, ?_⟩⟩
  rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_eq_map_comp_codiag (f : X ⟶ S) (g : Y ⟶ S) :
    coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 S) (𝟙 S) := by
  ext <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isSeparated_coprod_desc (f : X ⟶ S) (g : Y ⟶ S) [IsSeparated f] [IsSeparated g] :
    IsSeparated (coprod.desc f g) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_eq_map_comp_codiag]
  have : IsSeparated (coprod.map f g) :=
    IsZariskiLocalAtTarget.coprodMap (P := @IsSeparated) f g ‹_› ‹_›
  have : IsAffineHom (coprod.desc (𝟙 S) (𝟙 S)) := inferInstance
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.quasiCompact_coprod_desc [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S) [QuasiCompact f] [QuasiCompact g] :
    QuasiCompact (coprod.desc f g) := by
  have hX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hY : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : CompactSpace (X ⨿ Y : Scheme.{u}) := (coprodMk X Y).compactSpace
  exact quasiCompact_of_compactSpace _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair : Γ(X ⨿ Y, ⊤) →+*
    Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤) × Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤) :=
  RingHom.prod ((coprod.inl : X ⟶ X ⨿ Y).app ⊤).hom ((coprod.inr : Y ⟶ X ⨿ Y).app ⊤).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair_bijective : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair (X := X) (Y := Y)) := by
  let A := Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)
  let B := Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)
  let e := Scheme.coprodPresheafObjIso (X := X) (Y := Y) ⊤
  let ψ := (limit.isLimit _).conePointUniqueUpToIso (CommRingCat.prodFanIsLimit A B)
  have h1 := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (CommRingCat.prodFanIsLimit A B) ⟨WalkingPair.left⟩
  have h2 := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (CommRingCat.prodFanIsLimit A B) ⟨WalkingPair.right⟩
  have hl : (e ≪≫ ψ).hom ≫ (CommRingCat.prodFan A B).π.app ⟨WalkingPair.left⟩ =
      (coprod.inl : X ⟶ X ⨿ Y).app ⊤ := by
    rw [Iso.trans_hom, Category.assoc, h1]
    exact Scheme.coprodPresheafObjIso_hom_fst (X := X) (Y := Y) ⊤
  have hr : (e ≪≫ ψ).hom ≫ (CommRingCat.prodFan A B).π.app ⟨WalkingPair.right⟩ =
      (coprod.inr : Y ⟶ X ⨿ Y).app ⊤ := by
    rw [Iso.trans_hom, Category.assoc, h2]
    exact Scheme.coprodPresheafObjIso_hom_snd (X := X) (Y := Y) ⊤
  have hb := ConcreteCategory.bijective_of_isIso (e ≪≫ ψ).hom
  have hfun : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair (X := X) (Y := Y) : Γ(X ⨿ Y, ⊤) → A × B) =
      fun x => ((e ≪≫ ψ).hom.hom x : A × B) := by
    funext x
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun φ => φ.hom x) hl).symm
    · exact (congrArg (fun φ => φ.hom x) hr).symm
  rw [hfun]
  exact hb

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv : Γ(X ⨿ Y, ⊤) ≃+*
    Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤) × Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤) :=
  RingEquiv.ofBijective _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsPair_bijective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.inl_app_top_sectionsEquiv_symm (a : Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤))
    (b : Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)) :
    (coprod.inl : X ⟶ X ⨿ Y).appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := X) (Y := Y)).symm (a, b)) = a :=
  congrArg Prod.fst ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := X) (Y := Y)).apply_symm_apply (a, b))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.inr_app_top_sectionsEquiv_symm (a : Γ(X, (coprod.inl : X ⟶ X ⨿ Y) ⁻¹ᵁ ⊤))
    (b : Γ(Y, (coprod.inr : Y ⟶ X ⨿ Y) ⁻¹ᵁ ⊤)) :
    (coprod.inr : Y ⟶ X ⨿ Y).appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := X) (Y := Y)).symm (a, b)) = b :=
  congrArg Prod.snd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := X) (Y := Y)).apply_symm_apply (a, b))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sections_ext_coprod {s t : Γ(X ⨿ Y, ⊤)} (h1 : (coprod.inl : X ⟶ X ⨿ Y).appTop s = (coprod.inl : X ⟶ X ⨿ Y).appTop t)
    (h2 : (coprod.inr : Y ⟶ X ⨿ Y).appTop s = (coprod.inr : Y ⟶ X ⨿ Y).appTop t) : s = t :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := X) (Y := Y)).injective (Prod.ext h1 h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.exists_affineOpen_mem {X : Scheme.{u}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.idealSheafData_ext_coprod {I J : (X ⨿ Y).IdealSheafData}
    (h1 : I.comap (coprod.inl : X ⟶ X ⨿ Y) = J.comap coprod.inl)
    (h2 : I.comap (coprod.inr : Y ⟶ X ⨿ Y) = J.comap coprod.inr) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := X.affineOpens ⊕ Y.affineOpens)
    (fun k => k.elim (fun V => ⟨(coprod.inl : X ⟶ X ⨿ Y) ''ᵁ V.1, V.2.image_of_isOpenImmersion _⟩)
      (fun V => ⟨(coprod.inr : Y ⟶ X ⨿ Y) ''ᵁ V.1, V.2.image_of_isOpenImmersion _⟩)) ?_ ?_
  · rw [eq_top_iff]
    rintro z -
    obtain ⟨w, rfl⟩ := (coprodMk X Y).surjective z
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases w with x | y
    · obtain ⟨V, hV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.exists_affineOpen_mem x
      refine ⟨Sum.inl V, ?_⟩
      rw [coprodMk_inl]
      exact ⟨x, hV, rfl⟩
    · obtain ⟨V, hV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.exists_affineOpen_mem y
      refine ⟨Sum.inr V, ?_⟩
      rw [coprodMk_inr]
      exact ⟨y, hV, rfl⟩
  · rintro (V | V)
    · have e1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I (coprod.inl : X ⟶ X ⨿ Y) V
      have e2 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J (coprod.inl : X ⟶ X ⨿ Y) V
      rw [h1] at e1
      exact Ideal.comap_injective_of_surjective _
        (ConcreteCategory.bijective_of_isIso ((coprod.inl : X ⟶ X ⨿ Y).appIso V.1).inv).2
        (e1.symm.trans e2)
    · have e1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I (coprod.inr : Y ⟶ X ⨿ Y) V
      have e2 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J (coprod.inr : Y ⟶ X ⨿ Y) V
      rw [h2] at e1
      exact Ideal.comap_injective_of_surjective _
        (ConcreteCategory.bijective_of_isIso ((coprod.inr : Y ⟶ X ⨿ Y).appIso V.1).inv).2
        (e1.symm.trans e2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductSections
