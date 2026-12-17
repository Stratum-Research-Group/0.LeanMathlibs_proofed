import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AffineGeneratorNeighborhoods
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.PullbackToAffine
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusImages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.exists_section_generator_locus_image {P Y : Scheme.{u}} (j : P ⟶ Y) [IsOpenImmersion j] (I : Y.IdealSheafData) (V : Y.Opens)
    (hV : j ''ᵁ ⊤ = V) (s' : Γ(P, ⊤)) (hs' : s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I.comap j) ⊤) :
    ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s = j ''ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap j) ⊤ s') := by
  subst hV
  have e : (⊤ : P.Opens) ≤ j ⁻¹ᵁ (j ''ᵁ ⊤) := by rw [Scheme.Hom.preimage_image_eq]
  let s : Γ(Y, j ''ᵁ ⊤) := (j.appIso ⊤).inv s'
  have hs : j.appLE (j ''ᵁ ⊤) ⊤ e s = s' := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_hom_map_homOfLE j (j ''ᵁ ⊤) ⊤ e le_rfl s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.presheaf_map_self, ← CommRingCat.comp_apply, Iso.inv_hom_id,
      CommRingCat.id_apply]
  refine ⟨s, ?_, ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local
    rintro z ⟨p, -, rfl⟩
    obtain ⟨D, hpD, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (W := P) p (U := ⊤) (V := ⊤) trivial trivial
    have hDV : j ''ᵁ D.1 ≤ j ''ᵁ ⊤ := j.image_mono le_top
    refine ⟨⟨j ''ᵁ D.1, D.2.image_of_isOpenImmersion j⟩, ⟨p, hpD, rfl⟩, hDV, ?_⟩
    have h1 := hs' D le_top
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, ← hs,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.map_homOfLE_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_inv_appLE j _ D.1 _ hDV] at h1
    exact h1
  · have hnv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.nonvanishingLocus_comap j I (j ''ᵁ ⊤) ⊤ rfl e s
    rw [hs] at hnv
    rw [hnv, Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange]
    exact (inf_eq_right.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le I _ s)).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusImages
