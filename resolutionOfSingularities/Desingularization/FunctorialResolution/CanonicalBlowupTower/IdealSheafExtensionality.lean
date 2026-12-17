import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.NormalizationExistence.ExistenceAndUniqueness
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution.Ingredients

theorem appLE_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (x : X)
    (hx : x ∈ V) : f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U (f x) (show f x ∈ U from e hx) ≫ f.stalkMap x := by
  rw [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res, Scheme.Hom.germ_stalkMap]

theorem idealSheaf_ext_of_cover {X : Scheme.{u}} {I J : X.IdealSheafData} {ι : Type*} (C : ι → Scheme.{u})
    (f : ∀ k, C k ⟶ X) [∀ k, IsOpenImmersion (f k)] (hcov : ∀ x : X, ∃ k c, f k c = x)
    (h : ∀ k, I.comap (f k) = J.comap (f k)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Σ k, (C k).affineOpens)
    (fun p => ⟨f p.1 ''ᵁ p.2, (show IsAffineOpen (p.2 : (C p.1).Opens) from p.2.2).image_of_isOpenImmersion (f p.1)⟩) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨k, c, rfl⟩ := hcov x
    obtain ⟨V, hcV, hV⟩ := (C k).exists_isAffineOpen_mem c
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨k, ⟨V, hV⟩⟩, ⟨c, hcV, rfl⟩⟩
  · rintro ⟨k, V⟩
    have e : (V : (C k).Opens) ≤ f k ⁻¹ᵁ (f k ''ᵁ V) := ((f k).preimage_image_eq V).ge
    have hV : IsAffineOpen (V : (C k).Opens) := V.2
    have hIJ : (I.comap (f k)).ideal V = (J.comap (f k)).ideal V := by rw [h k]
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I (f k) ⟨_, hV.image_of_isOpenImmersion (f k)⟩ V e,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE J (f k) ⟨_, hV.image_of_isOpenImmersion (f k)⟩ V e] at hIJ
    have hφ : (f k).appLE (f k ''ᵁ V) V e = ((f k).appIso V).hom := (Scheme.Hom.appIso_hom' _ _).symm
    rw [hφ] at hIJ
    have := congrArg (Ideal.map ((f k).appIso V).inv.hom) hIJ
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id] using this

private theorem ideal_eq_of_germ_eq {C : Scheme.{u}} {V : C.Opens} (hV : IsAffineOpen V)
    {I₁ I₂ : Ideal Γ(C, V)}
    (h : ∀ (c : C) (hc : c ∈ V), I₁.map (C.presheaf.germ V c hc).hom = I₂.map (C.presheaf.germ V c hc).hom) :
    I₁ = I₂ := by
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have := hV.isOpenImmersion_fromSpec
  let p : Spec Γ(C, V) := (⟨P, hP.isPrime⟩ : PrimeSpectrum Γ(C, V))
  let x : V := ⟨hV.fromSpec p, by
    show hV.fromSpec p ∈ (V : Set C)
    rw [← hV.range_fromSpec]
    exact ⟨p, rfl⟩⟩
  have hx : hV.primeIdealOf x = p :=
    hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf x)
  let _ : Algebra Γ(C, V) (C.presheaf.stalk x) := C.presheaf.algebra_section_stalk x
  have hloc : IsLocalization.AtPrime (C.presheaf.stalk x) P := by
    have := hV.isLocalization_stalk x
    rwa [hx] at this
  let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (C.presheaf.stalk x)
  have key : ∀ I : Ideal Γ(C, V), I.map (algebraMap _ (Localization.AtPrime P)) =
      (I.map (C.presheaf.germ V x x.2).hom).map (e.symm : C.presheaf.stalk x →+* Localization.AtPrime P) := by
    intro I
    rw [Ideal.map_map]
    congr 1
    ext r
    exact (e.symm.commutes r).symm
  rw [key, key, h x x.2]

theorem comap_ofIdeal_top_ext {C Z₁ Z₂ : Scheme.{u}} [IsAffine Z₁] [IsAffine Z₂] (m₁ : C ⟶ Z₁) (m₂ : C ⟶ Z₂)
    (J₁ : Ideal Γ(Z₁, ⊤)) (J₂ : Ideal Γ(Z₂, ⊤))
    (h : ∀ c : C, J₁.map (m₁.appTop ≫ C.presheaf.germ ⊤ c trivial).hom =
      J₂.map (m₂.appTop ≫ C.presheaf.germ ⊤ c trivial).hom) :
    (Scheme.IdealSheafData.ofIdealTop J₁).comap m₁ = (Scheme.IdealSheafData.ofIdealTop J₂).comap m₂ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := C.affineOpens) id ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨V, hxV, hV⟩ := C.exists_isAffineOpen_mem x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  · intro V
    simp only [id]
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ m₁ ⟨⊤, isAffineOpen_top Z₁⟩ V (fun _ _ => trivial),
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ m₂ ⟨⊤, isAffineOpen_top Z₂⟩ V (fun _ _ => trivial),
      Scheme.IdealSheafData.ofIdealTop_ideal_top, Scheme.IdealSheafData.ofIdealTop_ideal_top]
    apply ideal_eq_of_germ_eq V.2
    intro c hc
    rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact h c

theorem map_iso_eq_comap_inv {X Y : Scheme.{u}} (e : X ≅ Y) (I : X.IdealSheafData) : I.map e.hom = I.comap e.inv := by
  rw [← Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_iso e.symm e.hom I]
  simp

theorem isNormalization_comp_iso {X X' N : Scheme.{u}} {ν : N ⟶ X} (h : IsNormalization ν) (e : X ≅ X') : IsNormalization (ν ≫ e.hom) := by
  obtain ⟨hfin, hnorm, U, hU, hiso, hpre⟩ := h
  have hU' : e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ U) = U := by
    rw [← Scheme.Hom.comp_preimage, e.hom_inv_id, Scheme.Hom.id_preimage]
  refine ⟨inferInstance, hnorm, e.inv ⁻¹ᵁ U, hU.preimage e.inv.isOpenEmbedding.isOpenMap, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    have key : ∀ V : X.Opens, V = U → IsIso (ν ∣_ V) := by
      rintro _ rfl
      exact hiso
    have h₂ : IsIso (e.hom ∣_ (e.inv ⁻¹ᵁ U)) :=
      IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) (inferInstanceAs (IsIso e.hom)) _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (key _ hU') h₂
  · rw [Scheme.Hom.comp_preimage, hU']
    exact hpre

theorem isNormalizedBlowup_comp_iso {S S' W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : IsNormalizedBlowup π I) (e : S ≅ S') :
    IsNormalizedBlowup (π ≫ e.hom) (I.comap e.inv) := by
  obtain ⟨B, b, ν, hb, rfl, hν⟩ :=
    (Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iff _ _).1 h
  have hb' := Desingularization.FunctorialResolution.TowerAppend.isBlowup_conj_iso hb (Iso.refl B) e.symm
  simp only [Iso.refl_hom, Category.id_comp, Iso.symm_inv, Iso.symm_hom] at hb'
  rw [Category.assoc]
  exact Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_of_isNormalization hb' hν

theorem normalizedBlowup_unique {X W₁ W₂ : Scheme.{u}} [IsLocallyNoetherian X] [IsReduced X] {f₁ : W₁ ⟶ X} {f₂ : W₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : IsNormalizedBlowup f₁ I) (h₂ : IsNormalizedBlowup f₂ I) : ∃ e : W₁ ≅ W₂, e.hom ≫ f₂ = f₁ := by
  obtain ⟨B₁, b₁, ν₁, hb₁, rfl, hν₁⟩ :=
    (Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iff _ _).1 h₁
  obtain ⟨B₂, b₂, ν₂, hb₂, rfl, hν₂⟩ :=
    (Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_iff _ _).1 h₂
  obtain ⟨g₁, hg₁, -⟩ := hb₂.2 B₁ b₁ hb₁.1
  obtain ⟨g₂, hg₂, -⟩ := hb₁.2 B₂ b₂ hb₂.1
  have e₁ : g₁ ≫ g₂ = 𝟙 B₁ :=
    (hb₁.2 B₁ b₁ hb₁.1).unique (by rw [Category.assoc, hg₂, hg₁]) (Category.id_comp b₁)
  have e₂ : g₂ ≫ g₁ = 𝟙 B₂ :=
    (hb₂.2 B₂ b₂ hb₂.1).unique (by rw [Category.assoc, hg₁, hg₂]) (Category.id_comp b₂)
  let φ : B₁ ≅ B₂ := ⟨g₁, g₂, e₁, e₂⟩
  have : LocallyOfFiniteType b₂ :=
    Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf
      ((Desingularization.FunctorialResolution.IntegralClosurePowers.isBlowup_definitions_agree _ _).1 hb₂)
  have : IsLocallyNoetherian B₂ := LocallyOfFiniteType.isLocallyNoetherian b₂
  have : IsReduced B₂ :=
    (Desingularization.FunctorialResolution.isReduced_of_isBlowup X B₂ b₂ I hb₂ inferInstance).1
  obtain ⟨e, he⟩ := Desingularization.FunctorialResolution.normalization_unique B₂ W₁ W₂ (ν₁ ≫ φ.hom) ν₂
    (isNormalization_comp_iso hν₁ φ) hν₂
  refine ⟨e, ?_⟩
  rw [← Category.assoc, he, Category.assoc]
  exact congrArg (ν₁ ≫ ·) hg₁

end Desingularization.FunctorialResolution.CanonicalBlowupTower
