import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.CompositionOfAmpleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLociBasis
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.affine_generator_loci_form_basis (hMul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusMul.{u}) (hExt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtensionFromGeneratorLocus.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLociFormBasis.{u} := by
  intro W G hG V hVc hVq hcov O w hwO hOV
  obtain ⟨N, hN, σ, hσ, hwσ, haff⟩ := hcov w (hOV hwO)
  have hYV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ ≤ V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _
  obtain ⟨c, hcO, hwc⟩ := haff.exists_basicOpen_le (V := O) ⟨w, hwO⟩ hwσ
  obtain ⟨q₀, hq₀⟩ := hExt W V hVc hVq G 1 hG N σ hN hσ _ hYV rfl c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ c)
  obtain ⟨T, hT, hTe⟩ := hq₀ (q₀ + 1) (by omega)
  rw [one_mul] at hT
  have e : G ^ N * G ^ (N * (q₀ + 1)) = G ^ (N * (q₀ + 1 + 1)) := by ring
  have hσY : W.presheaf.map (homOfLE hYV).op σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (G ^ N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections _ hYV hσ
  obtain ⟨hσq, hσqnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq W G hG _ N (q₀ + 1) _ hN (by omega) hσY
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ (N * (q₀ + 1 + 1))) V (σ * T) = W.basicOpen c := by
    rw [← e, hMul W _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hG N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hG _) V σ T hσ hT, inf_comm, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict W _ V _ hYV T, hTe,
      ← mul_one (G ^ (N * (q₀ + 1))),
      hMul W _ 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hG _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_one W) _ _ c hσq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ c), hσqnv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict, inf_idem]
    exact inf_eq_right.mpr (W.basicOpen_le c)
  refine ⟨N * (q₀ + 1 + 1), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), σ * T,
    e ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul hσ hT, ?_⟩
  rw [key]
  exact ⟨hwc, hcO, haff.basicOpen c⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLociBasis
