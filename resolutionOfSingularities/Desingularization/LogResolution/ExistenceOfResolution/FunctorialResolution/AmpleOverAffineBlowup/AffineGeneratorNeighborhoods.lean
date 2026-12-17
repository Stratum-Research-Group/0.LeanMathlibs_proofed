import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AffineGeneratorNeighborhoods
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.presheaf_map_self {Y : Scheme.{u}} {U : Y.Opens} (h : U ≤ U) (s : Γ(Y, U)) :
    Y.presheaf.map (homOfLE h).op s = s := by
  rw [show (homOfLE h).op = 𝟙 (Opposite.op U) from rfl, CategoryTheory.Functor.map_id,
    CommRingCat.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.exists_affine_generator_locus_nbhd {R : Type u} [CommRing R] (J : Ideal R) {P : Scheme.{u}} [CompactSpace P] [QuasiSeparatedSpace P]
    (h : P ⟶ _root_.Desingularization.Blowup.affineBlowup J) [IsAffineHom h]
    (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)))
    (O : P.Opens) (y : P) (hy : y ∈ O) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) ^ n) ⊤,
      y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) ^ n) ⊤ s ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) ^ n) ⊤ s ≤ O ∧
      IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) ^ n) ⊤ s) := by
  set L := (_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) with hLdef
  obtain ⟨a, ha⟩ : ∃ a : ↥J, h.base y ∈ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤) := by
    refine ⟨(_root_.Desingularization.Blowup.affineBlowupAffineOpenCover J).idx (h.base y), ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact (_root_.Desingularization.Blowup.affineBlowupAffineOpenCover J).covers (h.base y)
  set N := h ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤) with hNdef
  have hN : IsAffineOpen N := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.isAffineOpen_preimage_chart J h a
  have hyN : y ∈ N := ha
  set g := _root_.Desingularization.Blowup.sectionsRingHom (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) ⊤ (a : R) with hgdef
  have hg : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections L ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.specSectionHom_mem_ideal_sections J _ a
  have hnv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus L ⊤ g = N := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.generator_locus_eq_preimage_chart J h hEC a
  have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ideal_preimage_chart_eq_span J h a
  obtain ⟨f, hfle, hyf⟩ := hN.exists_basicOpen_le (V := O ⊓ N) ⟨y, hy, hyN⟩ hyN
  have hg1 : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ 1) ⊤ := by rwa [pow_one]
  have hle1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ 1) ⊤ g ≤ N := by rw [pow_one, hnv]
  obtain ⟨k, t, ht, hteq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.sections_on_nonvanishingLocus_extend P L hEC 1 le_rfl g hg1 (P.presheaf.map (homOfLE hle1).op f)
  rw [one_mul] at ht
  have hteq' : P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op t =
      P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op g ^ k * f := by
    have hNle : N ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ 1) ⊤ g := by rw [pow_one, hnv]
    calc P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op t
        = P.presheaf.map (homOfLE hNle).op (P.presheaf.map (homOfLE le_top).op t) :=
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE _ _ _).symm
      _ = P.presheaf.map (homOfLE hNle).op (P.presheaf.map (homOfLE le_top).op (g ^ k) *
            P.presheaf.map (homOfLE hle1).op f) := by rw [hteq]
      _ = _ := by
        rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE, map_pow]
        congr 1
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.presheaf_map_self _ f
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.generator_locus_pow_succ_mul_eq_basicOpen L hEC N hN g hg hnv hLN k t ht f hteq'
  refine ⟨k + 1, by omega, g * t, ?_, ?_⟩
  · rw [pow_succ']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul hg ht
  · rw [key]
    exact ⟨hyf, fun x hx => (hfle hx).1, hN.basicOpen f⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AffineGeneratorNeighborhoods
