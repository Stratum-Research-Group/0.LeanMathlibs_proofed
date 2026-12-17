import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesAlgebraGradedHom
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {R S : Type u} [CommRing R] [CommRing S]

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.specSectionHom_specMap_top (φ : R →+* S) :
    _root_.Desingularization.Blowup.sectionsRingHom (Spec.map (CommRingCat.ofHom φ)) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp φ := by
  ext r
  rw [_root_.Desingularization.Blowup.sectionsRingHom_apply, ← CommRingCat.comp_apply]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop] at h ⊢
  simp
  exact (congrArg (fun g => (CommRingCat.Hom.hom g) r) h).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.comap_specIdealSheaf_specMap (φ : R →+* S) (I : Ideal R) :
    (_root_.Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φ)) = _root_.Desingularization.Blowup.specIdealSheaf (I.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal, _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map]
  exact congrArg (Ideal.map · I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.specSectionHom_specMap_top φ)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
