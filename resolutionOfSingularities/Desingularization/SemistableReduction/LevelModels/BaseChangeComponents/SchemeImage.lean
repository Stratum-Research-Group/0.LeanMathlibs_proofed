import Mathlib

open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

variable {G X : Scheme.{u}} (ζ : G ⟶ X) [QuasiCompact ζ]

theorem irreducibleSpace_image [IrreducibleSpace G] : IrreducibleSpace ζ.image := by
  rw [irreducibleSpace_def]
  have h1 : IsIrreducible (Set.range ζ.toImage) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ G).image _ ζ.toImage.continuous.continuousOn
  have h2 := h1.closure
  rwa [ζ.toImage.denseRange.closure_range] at h2

theorem isReduced_image [IsReduced G] : IsReduced ζ.image := by
  have : ∀ x : ζ.image, _root_.IsReduced (ζ.image.presheaf.stalk x) := by
    intro x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := ζ.imageι x) (U := ⊤) trivial
    have hW : IsAffineOpen (ζ.imageι ⁻¹ᵁ U) := hU.preimage ζ.imageι
    have hred : _root_.IsReduced Γ(ζ.image, ζ.imageι ⁻¹ᵁ U) :=
      isReduced_of_injective (ζ.toImage.app (ζ.imageι ⁻¹ᵁ U)).hom (ζ.toImage_app_injective ⟨U, hU⟩)
    let _ : Algebra Γ(ζ.image, ζ.imageι ⁻¹ᵁ U) (ζ.image.presheaf.stalk ((⟨x, hx⟩ : (ζ.imageι ⁻¹ᵁ U : ζ.image.Opens)) : ζ.image)) :=
      TopCat.Presheaf.algebra_section_stalk ζ.image.presheaf (⟨x, hx⟩ : (ζ.imageι ⁻¹ᵁ U : ζ.image.Opens))
    have hloc : IsLocalization.AtPrime (ζ.image.presheaf.stalk ((⟨x, hx⟩ : (ζ.imageι ⁻¹ᵁ U : ζ.image.Opens)) : ζ.image))
        (hW.primeIdealOf ⟨x, hx⟩).asIdeal := hW.isLocalization_stalk ⟨x, hx⟩
    exact isReduced_localizationPreserves (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ hred
  exact isReduced_of_isReduced_stalk _

theorem isIntegral_image [IsIntegral G] : IsIntegral ζ.image :=
  have := irreducibleSpace_image ζ
  have := isReduced_image ζ
  isIntegral_of_irreducibleSpace_of_isReduced _

theorem toImage_genericPoint [IsIntegral G] [IrreducibleSpace ζ.image] :
    ζ.toImage (genericPoint G) = genericPoint ζ.image := by
  have h := (genericPoint_spec G).image ζ.toImage.continuous
  rw [Set.image_univ, ζ.toImage.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec ζ.image)

noncomputable def imageFunctionFieldToFunctionField [IsIntegral G] [IrreducibleSpace ζ.image] : ζ.image.functionField ⟶ G.functionField :=
  ζ.image.presheaf.stalkSpecializes (specializes_of_eq (toImage_genericPoint ζ)) ≫ ζ.toImage.stalkMap (genericPoint G)

theorem imageFunctionFieldToFunctionField_germ [IsIntegral G] [IrreducibleSpace ζ.image] (U : X.Opens) (hU : ζ (genericPoint G) ∈ U) (a : Γ(X, U))
    (hU' : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ U) :
    (imageFunctionFieldToFunctionField ζ).hom ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ U) (genericPoint ζ.image) hU').hom ((ζ.imageι.app U).hom a)) =
      (ζ.stalkMap (genericPoint G)).hom ((X.presheaf.germ U (ζ (genericPoint G)) hU).hom a) := by
  have key : ∀ (ξ : G ⟶ X) (e : ζ.toImage ≫ ζ.imageι = ξ) (hξ : ξ (genericPoint G) ∈ U),
      (ξ.stalkMap (genericPoint G)).hom ((X.presheaf.germ U (ξ (genericPoint G)) hξ).hom a) =
        (ζ.toImage.stalkMap (genericPoint G)).hom ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ U) (ζ.toImage (genericPoint G))
          (by subst e; exact hξ)).hom ((ζ.imageι.app U).hom a)) := by
    rintro ξ rfl hξ
    rw [Scheme.Hom.stalkMap_comp]
    show (ζ.toImage.stalkMap (genericPoint G)).hom ((ζ.imageι.stalkMap (ζ.toImage (genericPoint G))).hom
      ((X.presheaf.germ U (ζ.imageι (ζ.toImage (genericPoint G))) hξ).hom a)) = _
    congr 1
    exact Scheme.Hom.germ_stalkMap_apply ζ.imageι U (ζ.toImage (genericPoint G)) hξ a
  rw [key ζ ζ.toImage_imageι hU, imageFunctionFieldToFunctionField, CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  exact TopCat.Presheaf.germ_stalkSpecializes_apply ζ.image.presheaf hU' _ _

end Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
