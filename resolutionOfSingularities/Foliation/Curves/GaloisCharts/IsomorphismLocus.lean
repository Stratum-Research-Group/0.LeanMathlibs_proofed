import Mathlib
import Foliation.Curves.GaloisCharts.GluingMapPropernessIsoLocus

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

section

variable {X W : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral W] (π : W ⟶ X)
  (φ : W.functionField →+* X.functionField)

theorem functionField_hom_stalkMap_algebraMap
    (hφ : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)),
      φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t)
    (w : W) (a : X.presheaf.stalk (π w)) :
    φ (algebraMap (W.presheaf.stalk w) W.functionField (π.stalkMap w a)) =
      algebraMap (X.presheaf.stalk (π w)) X.functionField a := by
  obtain ⟨U, hxU, t, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have hw' : w ∈ π ⁻¹ᵁ U := hxU
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨w, hw'⟩⟩
  have e1 := Scheme.algebraMap_germ_eq_germToFunctionField (X := W) (U := π ⁻¹ᵁ U) hw' (π.app U t)
  have e2 := Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := U) hxU t
  rw [Scheme.Hom.germ_stalkMap_apply, e2]
  exact (congrArg φ e1).trans (hφ U t)

theorem isIso_stalkMap_of_stalkImageVia_eq_stalkImage
    (hφ : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)),
      φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t)
    (w : W) (hw : stalkImageVia φ w = stalkImage (π w)) : IsIso (π.stalkMap w) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hinjX := IsFractionRing.injective (X.presheaf.stalk (π w)) X.functionField
  have hinjW := IsFractionRing.injective (W.presheaf.stalk w) W.functionField
  constructor
  · intro a b hab
    apply hinjX
    rw [← functionField_hom_stalkMap_algebraMap π φ hφ, ← functionField_hom_stalkMap_algebraMap π φ hφ]
    exact congrArg _ (congrArg _ hab)
  · intro b
    have hb : φ (algebraMap (W.presheaf.stalk w) W.functionField b) ∈ stalkImage (π w) := by
      rw [← hw]; exact ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hb
    refine ⟨a, hinjW (φ.injective ?_)⟩
    rw [functionField_hom_stalkMap_algebraMap π φ hφ, ha]

theorem exists_isIso_restrict_of_isIso_stalkMap [IsSeparated π] [LocallyOfFiniteType π] (w : W) [IsIso (π.stalkMap w)] :
    ∃ U : X.Opens, π w ∈ U ∧ IsIso (π ∣_ U) := by
  let g := π.stalkMap w
  let s0 : Spec (X.presheaf.stalk (π w)) ⟶ W := Spec.map (inv g) ≫ W.fromSpecStalk w
  have hs0 : s0 ≫ π = X.fromSpecStalk (π w) ≫ 𝟙 X := by
    simp only [s0, Category.assoc, Category.comp_id]
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id,
      Category.id_comp]
  obtain ⟨U, hxU, σ, hσ0, hσ⟩ := spread_out_of_isGermInjective' (𝟙 X) π s0 hs0
  rw [Category.comp_id] at hσ
  refine ⟨U, hxU, ?_⟩
  have hw : w ∈ π ⁻¹ᵁ U := hxU
  have hrange : Set.range σ ⊆ Set.range (π ⁻¹ᵁ U).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show π (σ y) ∈ U
    rw [← Scheme.Hom.comp_apply, hσ]
    exact y.2
  let σ' : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι σ hrange
  have hσ'ι : σ' ≫ (π ⁻¹ᵁ U).ι = σ := IsOpenImmersion.lift_fac _ _ _
  have h1 : σ' ≫ π ∣_ U = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ'ι, hσ,
      Category.id_comp]
  have h2 : π ∣_ U ≫ σ' = 𝟙 _ := by
    rw [← cancel_mono (π ⁻¹ᵁ U).ι, Category.assoc, hσ'ι, Category.id_comp]
    have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨w, hw⟩⟩
    let w' : (π ⁻¹ᵁ U).toScheme := ⟨w, hw⟩

    have hA : (π ⁻¹ᵁ U).fromSpecStalkOfMem w hw ≫ π ∣_ U =
        Spec.map g ≫ U.fromSpecStalkOfMem (π w) hxU := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
        Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hB : (π ⁻¹ᵁ U).fromSpecStalkOfMem w hw ≫ (π ∣_ U ≫ σ) =
        (π ⁻¹ᵁ U).fromSpecStalkOfMem w hw ≫ (π ⁻¹ᵁ U).ι := by
      rw [← Category.assoc, hA, Category.assoc, ← hσ0, Scheme.Opens.fromSpecStalkOfMem_ι]
      simp only [s0]
      rw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp]
    have key : (π ⁻¹ᵁ U).toScheme.fromSpecStalk w' ≫ (π ∣_ U ≫ σ) =
        (π ⁻¹ᵁ U).toScheme.fromSpecStalk w' ≫ (π ⁻¹ᵁ U).ι := by
      have hB' := congrArg (Spec.map ((π ⁻¹ᵁ U).ι.stalkMap w') ≫ ·) hB
      simp only [Scheme.Opens.fromSpecStalkOfMem, Category.assoc] at hB'
      erw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp] at hB'
      erw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp] at hB'
      exact hB'
    obtain ⟨V', hwV', hV'⟩ := spread_out_unique_of_isGermInjective' _ _ key
    haveI : IsDominant V'.ι := ⟨by
      change Dense (Set.range V'.ι)
      rw [Scheme.Opens.range_ι]
      exact V'.2.dense ⟨w', hwV'⟩⟩
    exact ext_of_isDominant_of_isSeparated π (by rw [Category.assoc, hσ, morphismRestrict_ι]) V'.ι hV'
  exact ⟨⟨σ', h2, h1⟩⟩

end

theorem isIso_morphismRestrict_iSup {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (h : ∀ i, IsIso (f ∣_ U i)) : IsIso (f ∣_ ⨆ i, U i) := by
  have hP : MorphismProperty.isomorphisms Scheme (f ∣_ ⨆ i, U i) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i => (⨆ i, U i).ι ⁻¹ᵁ U i) ?_ ?_
    · apply (⨆ i, U i).ι.image_injective
      dsimp
      rw [Scheme.Hom.image_iSup, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
      simp [Scheme.Hom.image_preimage_eq_opensRange_inf, le_iSup U]
    · intro i
      refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict f _ _)).mpr ?_
      refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictEq f ?_)).mpr (h i)
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr (le_iSup U i)
  exact hP

theorem properBirationalIsoNearEqualStalks : ProperBirationalIsoNearEqualStalks.{u} := by
  intro X W _ _ π _ φ hφ
  have H : ∀ w : {w : W // stalkImageVia φ w = stalkImage (π w)}, ∃ U : X.Opens, π w.1 ∈ U ∧ IsIso (π ∣_ U) :=
    fun w => by
      have := isIso_stalkMap_of_stalkImageVia_eq_stalkImage π φ hφ w.1 w.2
      exact exists_isIso_restrict_of_isIso_stalkMap π w.1
  choose U hU hUi using H
  refine ⟨⨆ i, U i, isIso_morphismRestrict_iSup π U hUi, fun w hw => ?_⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hU _⟩

end Foliation.Curves.GaloisCharts
