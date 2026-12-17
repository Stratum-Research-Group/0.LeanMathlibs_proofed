import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.FunctorialResolution.IntegralClosurePowers.AffineBlowupEmbedding
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

theorem isAffineOpen_coe {S : Scheme.{u}} (U : S.affineOpens) : IsAffineOpen (U : S.Opens) := by
  exact U.2

section

variable {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U : S.affineOpens)
  (hpre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (R : Subalgebra A (FractionRing A))
  (hinj : Function.Injective (genericSection η U hpre)) (hrange : ∀ x, x ∈ R ↔ ∃ y, genericSection η U hpre y = x)

noncomputable def chartSectionsEquiv : Γ(S, U) ≃+* R :=
  RingEquiv.ofBijective ((genericSection η U hpre).codRestrict R.toSubring fun y => (hrange _).mpr ⟨y, rfl⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy⟩ := (hrange x).mp x.2
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem chartSectionsEquiv_apply (y : Γ(S, U)) :
    (chartSectionsEquiv η U hpre R hinj hrange y : FractionRing A) = genericSection η U hpre y :=
  rfl

noncomputable def chartEmbedding : Spec (CommRingCat.of R) ⟶ S :=
  Spec.map (CommRingCat.ofHom (chartSectionsEquiv η U hpre R hinj hrange).toRingHom) ≫ (isAffineOpen_coe U).fromSpec

instance isIso_ofHom_chartSectionsEquiv : IsIso (CommRingCat.ofHom (chartSectionsEquiv η U hpre R hinj hrange).toRingHom) :=
  ⟨⟨CommRingCat.ofHom (chartSectionsEquiv η U hpre R hinj hrange).symm.toRingHom, by ext x; simp, by ext x; simp⟩⟩

instance instIsOpenImmersionChartEmbedding : IsOpenImmersion (chartEmbedding η U hpre R hinj hrange) := by
  unfold chartEmbedding
  infer_instance

theorem range_chartEmbedding : Set.range (chartEmbedding η U hpre R hinj hrange).base = (U : Set S) := by
  have hs : Function.Surjective (Spec.map (CommRingCat.ofHom (chartSectionsEquiv η U hpre R hinj hrange).toRingHom)) :=
    Scheme.Hom.surjective _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← (isAffineOpen_coe U).range_fromSpec]
    exact ⟨_, rfl⟩
  · intro hx
    rw [← (isAffineOpen_coe U).range_fromSpec] at hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨y, rfl⟩

theorem spec_map_comp_chartEmbedding : Spec.map (CommRingCat.ofHom R.val.toRingHom) ≫ chartEmbedding η U hpre R hinj hrange = η := by
  have key : CommRingCat.ofHom (chartSectionsEquiv η U hpre R hinj hrange).toRingHom ≫ CommRingCat.ofHom R.val.toRingHom =
      η.appLE U ⊤ hpre.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom := by
    ext y
    exact chartSectionsEquiv_apply η U hpre R hinj hrange y
  rw [chartEmbedding, ← Category.assoc, ← Spec.map_comp, key, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec η (isAffineOpen_coe U) (isAffineOpen_top _) hpre.ge,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

private theorem comap_specMap_specIdealSheafOfIdeal {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
    (J : Ideal B) :
    (Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal J).comap
        (Spec.map (CommRingCat.ofHom φ)) =
      Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal (J.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  change ((Desingularization.Blowup.specIdealSheaf J).comap _).ideal _ =
    (Desingularization.Blowup.specIdealSheaf _).ideal _
  rw [Desingularization.Blowup.comap_specIdealSheaf_ideal, Desingularization.Blowup.specIdealSheaf_ideal_top,
    Ideal.map_map]
  congr 1
  unfold Desingularization.Blowup.sectionsRingHom
  rw [← CommRingCat.hom_ofHom φ, ← CommRingCat.hom_comp, Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem comap_chartEmbedding (I : S.IdealSheafData) :
    I.comap (chartEmbedding η U hpre R hinj hrange) =
      Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal ((I.ideal U).map (chartSectionsEquiv η U hpre R hinj hrange).toRingHom) := by
  rw [chartEmbedding, Scheme.IdealSheafData.comap_comp,
    Desingularization.FunctorialResolution.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf]
  exact comap_specMap_specIdealSheafOfIdeal _ _

end

theorem chartEmbedding_comp {S S' : Scheme.{u}} (π : S' ⟶ S) (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S)
    (η' : Spec (CommRingCat.of (FractionRing A)) ⟶ S') (hη : η' ≫ π = η) (U : S.affineOpens) (U' : S'.affineOpens)
    (hU : (U' : S'.Opens) ≤ π ⁻¹ᵁ (U : S.Opens)) (hpre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (hpre' : η' ⁻¹ᵁ (U' : S'.Opens) = ⊤)
    (R R' : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection η U hpre))
    (hrange : ∀ x, x ∈ R ↔ ∃ y, genericSection η U hpre y = x) (hinj' : Function.Injective (genericSection η' U' hpre'))
    (hrange' : ∀ x, x ∈ R' ↔ ∃ y, genericSection η' U' hpre' y = x) (hR : R ≤ R') :
    chartEmbedding η' U' hpre' R' hinj' hrange' ≫ π =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hR)) ≫ chartEmbedding η U hpre R hinj hrange := by
  rw [chartEmbedding, chartEmbedding, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_coe U) (isAffineOpen_coe U') hU, ← Category.assoc,
    ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine congrArg (· ≫ _) (congrArg Spec.map ?_)
  ext x
  exact (chartSectionsEquiv_apply η' U' hpre' R' hinj' hrange' _).trans
    ((genericSection_comp π η η' hη U U' hU hpre hpre' x).trans
      (chartSectionsEquiv_apply η U hpre R hinj hrange x).symm)

end Desingularization.FunctorialResolution.BlowupTowerSchemes
