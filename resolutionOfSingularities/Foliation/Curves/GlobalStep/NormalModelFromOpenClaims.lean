import Foliation.Curves.GlobalStep.NormalModelFromRemainingSteps
import Foliation.Curves.LocalToGlobal.RelativeTheoremFromClaims
import Foliation.Curves.GlobalStep.BlowupPreGoodDivisorFormula

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

universe u

theorem exists_normalModel_phi_le_delta_piInvertible_of_frameClaims_of_secondBlowupPreGoodDeltaSubEta (hB4 : LocalToGlobal.VeryGoodCentreClaim.{u}) (hP : LocalToGlobal.GradedNormalizationExists.{u}) (hDC : LocalToGlobal.DenseCasesExistForAllData.{u})
    (h8 : LocalToGlobal.StrictHenselIsHenselization.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta (LocalToGlobal.existsFrameModelVeryGoodAtCentre_of_openClaims hB4 hP hDC h8) hL6

theorem exists_normalModel_phi_le_delta_of_frameClaims_of_secondBlowupPreGoodDeltaSubEta (hB4 : LocalToGlobal.VeryGoodCentreClaim.{u}) (hP : LocalToGlobal.GradedNormalizationExists.{u}) (hDC : LocalToGlobal.DenseCasesExistForAllData.{u})
    (h8 : LocalToGlobal.StrictHenselIsHenselization.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (exists_normalModel_phi_le_delta_piInvertible_of_frameClaims_of_secondBlowupPreGoodDeltaSubEta hB4 hP hDC h8 hL6)

theorem exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta hREL secondBlowupPreGoodDeltaSubEta

theorem exists_normalModel_phi_le_delta_of_existsFrameModelVeryGoodAtCentre (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre hREL)

theorem exists_normalModel_phi_le_delta_piInvertible_of_frameClaims (hB4 : LocalToGlobal.VeryGoodCentreClaim.{u}) (hP : LocalToGlobal.GradedNormalizationExists.{u}) (hDC : LocalToGlobal.DenseCasesExistForAllData.{u})
    (h8 : LocalToGlobal.StrictHenselIsHenselization.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_frameClaims_of_secondBlowupPreGoodDeltaSubEta hB4 hP hDC h8 secondBlowupPreGoodDeltaSubEta

theorem exists_normalModel_phi_le_delta_of_frameClaims (hB4 : LocalToGlobal.VeryGoodCentreClaim.{u}) (hP : LocalToGlobal.GradedNormalizationExists.{u}) (hDC : LocalToGlobal.DenseCasesExistForAllData.{u})
    (h8 : LocalToGlobal.StrictHenselIsHenselization.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (exists_normalModel_phi_le_delta_piInvertible_of_frameClaims hB4 hP hDC h8)

end Foliation.Curves.GlobalStep
