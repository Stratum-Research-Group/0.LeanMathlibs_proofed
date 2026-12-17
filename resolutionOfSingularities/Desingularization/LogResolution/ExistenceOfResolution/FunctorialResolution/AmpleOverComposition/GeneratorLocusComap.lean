import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_appLE {X Y : Scheme.{u}} (f : Y ⟶ X) {V O' : X.Opens} (hO' : O' ≤ V) {V' U'' : Y.Opens}
    (hU'' : U'' ≤ V') (e : V' ≤ f ⁻¹ᵁ V) (e' : U'' ≤ f ⁻¹ᵁ O') (s : Γ(X, V)) :
    Y.presheaf.map (homOfLE hU'').op (f.appLE V V' e s) =
      f.appLE O' U'' e' (X.presheaf.map (homOfLE hO').op s) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_comap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap.{u} := by
  intro X Y f I hI hIf V V' e s hs
  have hmem : f.appLE V V' e s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I.comap f) V' := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local _ _ (fun z hz => ?_)
    obtain ⟨O', hzO', hO'V, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (f.base z) (e hz) (e hz)
    obtain ⟨U'', hzU'', hU''V', hU''O'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (V := f ⁻¹ᵁ O'.1) z hz hzO'
    refine ⟨U'', hzU'', hU''V', ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_appLE f hO'V hU''V' e hU''O' s]
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.appLE_mem_comap_ideal I f O' U'' hU''O' (hs O' hO'V)
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · intro z hz
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _ hz, ?_⟩
    obtain ⟨O, hOV', hOe, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V' _ z).mp hz
    have hs1 : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I ^ 1) V := by rwa [pow_one]
    obtain ⟨U, hUV, h, u, hzU, hLn, -, hsu, hD, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow I hI 1 hs1 (f.base z) (e (hOV' hzO))
    rw [pow_one] at hLn hD
    obtain ⟨D, hzD, hDO, hDU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (V := f ⁻¹ᵁ U.1) z hzO hzU
    have eO := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le _ hDO hOe
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_appLE f hUV (hDO.trans hOV') e hDU s, hsu, map_mul] at eO
    have eC := _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f U D hDU {h} hLn
    rw [Set.image_singleton] at eC
    rw [eC] at eO
    have hn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_mem_nonZeroDivisors hIf D _ eC
    have hmem2 : f.appLE U.1 D.1 hDU h ∈ Ideal.span {f.appLE U.1 D.1 hDU u * f.appLE U.1 D.1 hDU h} := by
      rw [← eO]; exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem2
    have h1 : (c * f.appLE U.1 D.1 hDU u - 1) * f.appLE U.1 D.1 hDU h = 0 := by linear_combination hc
    have h2 := (mem_nonZeroDivisors_iff.mp hn).2 _ h1
    have hunit : IsUnit (f.appLE U.1 D.1 hDU u) := IsUnit.of_mul_eq_one c (by linear_combination h2)
    have hzb : z ∈ Y.basicOpen (f.appLE U.1 D.1 hDU u) := by
      rw [Y.basicOpen_of_isUnit hunit]; exact hzD
    rw [Scheme.basicOpen_appLE] at hzb
    exact hD hzb.2
  · rintro z ⟨hzV', hz⟩
    obtain ⟨O, hOV, hOe, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V s (f.base z)).mp hz
    obtain ⟨D, hzD, hDV', hDO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (V := f ⁻¹ᵁ O.1) z hzV' hzO
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V' _ z).mpr ⟨D, hDV', ?_, hzD⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_appLE f hOV hDV' e hDO s]
    have := _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f O D hDO _ hOe
    rwa [Set.image_singleton] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap
