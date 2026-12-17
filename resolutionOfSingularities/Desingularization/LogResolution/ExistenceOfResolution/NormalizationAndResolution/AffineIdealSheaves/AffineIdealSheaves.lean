import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {R S : Type u} [CommRing R] [CommRing S]

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specSectionHom_specMap_top (φ : R →+* S) :
    _root_.Desingularization.Blowup.sectionsRingHom (Spec.map (CommRingCat.ofHom φ)) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp φ := by
  ext r
  rw [_root_.Desingularization.Blowup.sectionsRingHom_apply, ← CommRingCat.comp_apply]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop] at h ⊢
  simp
  exact (congrArg (fun g => (CommRingCat.Hom.hom g) r) h).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap (φ : R →+* S) (I : Ideal R) :
    (_root_.Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φ)) = _root_.Desingularization.Blowup.specIdealSheaf (I.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal, _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map]
  exact congrArg (Ideal.map · I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specSectionHom_specMap_top φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ I : Ideal R, J = _root_.Desingularization.Blowup.specIdealSheaf I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (J.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
    CommRingCat.hom_id, Ideal.map_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective {I I' : Ideal R} (h : _root_.Desingularization.Blowup.specIdealSheaf I = _root_.Desingularization.Blowup.specIdealSheaf I') :
    I = I' := by
  have h1 := congrArg (fun J => J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top] at h1
  have h2 := congrArg (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom) h1
  rwa [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id, Ideal.map_id] at h2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
