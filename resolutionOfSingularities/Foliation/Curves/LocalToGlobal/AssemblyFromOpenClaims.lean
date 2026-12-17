import Foliation.Curves.LocalToGlobal.LemmaChainFromClaims
import Foliation.Curves.LocalToGlobal.LocalToGlobalComposition
import Foliation.Curves.LocalToGlobal.ChartsExist
import Foliation.Curves.LocalToGlobal.SettingFromModel
import Foliation.Curves.LocalToGlobal.NonzeroDerivationExists
import Foliation.Curves.LocalToGlobal.StrictHenselisationExists
import Foliation.Curves.LocalToGlobal.NormalizationFromRingPackage
import Foliation.Curves.GlobalStep.BlowupGaloisDescent
import Foliation.Curves.GlobalStep.VeryGoodOfOneMaximalIdeal
import Foliation.Curves.Local.Uniformization.LocalUniformization

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

def DenseCasesExistForAllData : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)), Local.BoundedCase.DenseCaseExists K F D

theorem chartsExistClaim_of_strictHenselIsHenselization (h8 : StrictHenselIsHenselization.{u}) : ChartsExistClaim.{u} :=
  chartsExistClaim_of_forall_setting fun _ _ _ _ _ _ _ _ _ S Ch hS hCh =>
    ⟨(frameFacts_of_isStandard S hS).2.2.1, (frameFacts_of_isStandard S hS).2.1, (frameFacts_of_isStandard S hS).2.2.2.1,
      residueDerivationExtension_of_coefficientFieldLifts S Ch hS hCh (coefficientFieldLifts_of_strictHenselIsHenselization S hS h8)⟩

theorem stdSettingChoiceLemmas_of_strictHenselIsHenselization (h8 : StrictHenselIsHenselization.{u}) : StdSettingChoiceLemmas.{u} :=
  fun _ _ _ _ _ _ _ _ _ S hS =>
    ⟨coefficientFieldLifts_of_strictHenselIsHenselization S hS h8, memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS (coefficientFieldLifts_of_strictHenselIsHenselization S hS h8), scaledHenselizationPassesDown_of_coefficientFieldLifts hS (coefficientFieldLifts_of_strictHenselIsHenselization S hS h8),
      fun Ch hCh => residueDerivationExtension_of_coefficientFieldLifts S Ch hS hCh (coefficientFieldLifts_of_strictHenselIsHenselization S hS h8)⟩

theorem existsSettingForValuation_of_gradedNormalizationExists (hP : GradedNormalizationExists.{u}) (hDC : DenseCasesExistForAllData.{u}) (h8 : StrictHenselIsHenselization.{u}) :
    ExistsSettingForValuation.{u} :=
  existsSettingForValuation_of_claims (existsKummerNormalizedSetting_of_gradedNormalizationExists hP) existsStrictHenselizationInAlgClosure (Local.Uniformization.forallScaledGoodChartExists_of_denseCases hDC)
    existsNonzeroDerivation (stdSettingChoiceLemmas_of_strictHenselIsHenselization h8)

theorem existsFrameModelVeryGoodAtCentreNonGeneric_of_veryGoodCentreClaim_of_gradedNormalizationExists (hB4 : VeryGoodCentreClaim.{u}) (hP : GradedNormalizationExists.{u}) (hDC : DenseCasesExistForAllData.{u})
    (h8 : StrictHenselIsHenselization.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentreNonGeneric.{u} :=
  existsFrameModelVeryGoodAtCentreNonGeneric_of_components (existsSettingForValuation_of_gradedNormalizationExists hP hDC h8) hB4 (chartsExistClaim_of_strictHenselIsHenselization h8) GlobalStep.exists_galoisStableIdeal_blowup_descent GlobalStep.veryGoodOfDataAtOneMaximalIdeal

end Foliation.Curves.LocalToGlobal
