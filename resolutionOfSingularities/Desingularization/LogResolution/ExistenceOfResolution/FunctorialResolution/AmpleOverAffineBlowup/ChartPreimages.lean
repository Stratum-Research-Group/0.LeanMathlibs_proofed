import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.NonZeroDivisorGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ChartPreimages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.specSectionHom_mem_ideal_sections {R : Type u} [CommRing R] (J : Ideal R) {P : Scheme.{u}} (ρ : P ⟶ Spec (CommRingCat.of R))
    (a : ↥J) : _root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ (a : R) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections ((_root_.Desingularization.Blowup.specIdealSheaf J).comap ρ) ⊤ := by
  intro W hW
  rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal, ← _root_.Desingularization.Blowup.sectionsRingHom_restrict ρ hW (a : R)]
  exact Ideal.mem_map_of_mem _ a.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.isAffineOpen_preimage_chart {R : Type u} [CommRing R] (J : Ideal R) {P : Scheme.{u}} (h : P ⟶ _root_.Desingularization.Blowup.affineBlowup J)
    [IsAffineHom h] (a : ↥J) : IsAffineOpen (h ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤)) :=
  ((isAffineOpen_top _).image_of_isOpenImmersion (_root_.Desingularization.Blowup.affineBlowupChart J a)).preimage h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ideal_preimage_chart_eq_span {R : Type u} [CommRing R] (J : Ideal R) {P : Scheme.{u}} (h : P ⟶ _root_.Desingularization.Blowup.affineBlowup J)
    [IsAffineHom h] (a : ↥J) :
    ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)).ideal ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.isAffineOpen_preimage_chart J h a⟩ =
      Ideal.span {(P.presheaf.map (homOfLE (le_top : h ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤) ≤ ⊤)).op
        (_root_.Desingularization.Blowup.sectionsRingHom (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) ⊤ (a : R)))} := by
  rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal_eq_span J h a ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.isAffineOpen_preimage_chart J h a⟩ le_rfl]
  congr 2
  exact _root_.Desingularization.Blowup.sectionsRingHom_restrict _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.generator_locus_eq_preimage_chart {R : Type u} [CommRing R] (J : Ideal R) {P : Scheme.{u}} (h : P ⟶ _root_.Desingularization.Blowup.affineBlowup J)
    [IsAffineHom h] (hcart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)))
    (a : ↥J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) ⊤
        (_root_.Desingularization.Blowup.sectionsRingHom (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) ⊤ (a : R)) =
      h ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨O, hV, he, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mp hz
    have hm := _root_.Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span J h hcart z a
      ⟨O, hzO, by rw [he, _root_.Desingularization.Blowup.sectionsRingHom_restrict _ hV]⟩
    show h.base z ∈ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤)
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hm
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus _ ⊤ _ ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.isAffineOpen_preimage_chart J h a⟩ le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ideal_preimage_chart_eq_span J h a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ChartPreimages
