import Foliation.Curves.LocalToGlobal.AssemblyFromOpenClaims
import Foliation.Curves.LocalToGlobal.SettingFromModelWholeSpace

universe u

namespace Foliation.Curves.LocalToGlobal

theorem bridgeAtGenericPoint_of_openClaims (hP : GradedNormalizationExists.{u}) (hDC : DenseCasesExistForAllData.{u}) (h8 : StrictHenselIsHenselization.{u}) :
    BridgeAtGenericPoint.{u} :=
  bridgeAtGenericPoint_of_claims (existsKummerNormalizedSetting_of_gradedNormalizationExists hP) existsStrictHenselizationInAlgClosure (Local.Uniformization.forallScaledGoodChartExists_of_denseCases hDC)
    existsNonzeroDerivation (stdSettingChoiceLemmas_of_strictHenselIsHenselization h8)

theorem existsFrameModelVeryGoodAtCentreGeneric_of_openClaims (hB4 : VeryGoodCentreClaim.{u}) (hP : GradedNormalizationExists.{u}) (hDC : DenseCasesExistForAllData.{u})
    (h8 : StrictHenselIsHenselization.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentreGeneric.{u} :=
  existsFrameModelVeryGoodAtCentreGeneric_of_components (bridgeAtGenericPoint_of_openClaims hP hDC h8) hB4 (chartsExistClaim_of_strictHenselIsHenselization h8) GlobalStep.exists_galoisStableIdeal_blowup_descent GlobalStep.veryGoodOfDataAtOneMaximalIdeal

theorem existsFrameModelVeryGoodAtCentre_of_openClaims (hB4 : VeryGoodCentreClaim.{u}) (hP : GradedNormalizationExists.{u}) (hDC : DenseCasesExistForAllData.{u})
    (h8 : StrictHenselIsHenselization.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentre.{u} :=
  GlobalStep.existsFrameModelVeryGoodAtCentre_of_generic_nonGeneric (existsFrameModelVeryGoodAtCentreGeneric_of_openClaims hB4 hP hDC h8) (existsFrameModelVeryGoodAtCentreNonGeneric_of_veryGoodCentreClaim_of_gradedNormalizationExists hB4 hP hDC h8)

end Foliation.Curves.LocalToGlobal
