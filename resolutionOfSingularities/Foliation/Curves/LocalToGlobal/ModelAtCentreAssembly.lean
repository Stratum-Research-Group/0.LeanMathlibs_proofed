import Foliation.Curves.LocalToGlobal.RelativeTheoremFromClaims
import Foliation.Curves.LocalToGlobal.StrictHenselizationIsHenselization
import Foliation.Curves.LocalToGlobal.NormalizedDataFromState
import Foliation.Curves.LocalToGlobal.ModelOverLcLocus
import Foliation.Curves.LocalToGlobal.ChartHenselizationRegularUnconditional
import Foliation.Curves.LocalToGlobal.ChartRingIndEtaleInputHolds
import Foliation.Curves.LocalToGlobal.ValuativeHenselizationProperties
import Foliation.Curves.LocalToGlobal.HenselizationLocalIndEtaleOverCoordinateLocalization
import Foliation.Curves.LocalToGlobal.LocalToGlobalFromGeometry
import Foliation.Curves.LocalToGlobal.KummerDataUnitStability

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

section

theorem strictHenselIsHenselization_holds : StrictHenselIsHenselization.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ hS => isHenselizationAt_adjoin_coefficientFieldAndParams_Osh hS

theorem denseCasesExistForAllData_holds : DenseCasesExistForAllData.{u} :=
  fun K F D => Local.Uniformization.forall_denseCaseExists K F D

theorem henselOmegaIsLocalIndEtale_holds : HenselOmegaIsLocalIndEtale.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ hS => localIndEtale_localizationAt_valuationRingScaledHenselization_over_localizationAt_adjoin_coefficientFieldAndParams hS regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds

section PartB

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem allLocalToGlobalSteps_of_isStandard_of_isValid (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) :
    CoefficientFieldLifts S ∧ ValuationRingPreimageHenselian S ∧ MemScaledHenselizationForLargeExponents S ∧ ScaledHenselizationPassesDown S ∧ TowerDerivationsBoundedOnCharts S ∧ ChartScaledHenselizationIsRegular S ∧ ResidueDerivationExtension S Ch ∧ DualDerivationsExist S ∧ PrincipalPartApproximation S Ch ∧ ScaledDerivationIsGood S Ch ∧
      ChartRingContainsAffineRing S Ch ∧ GaloisClosureChartEtale S Ch := by
  obtain ⟨c5, c7, -, c10, c12, cd5⟩ := frameFacts_of_isStandard S hS
  have cL1 : MonomialExpansionFacts S.residueField S.frame := (allStatements_of_std S.residueField S.frame hS.frame_standard).2.2.2.2.2.2.2.2.2.2.1
  have l1 : CoefficientFieldLifts S := coefficientFieldLifts_of_strictHenselIsHenselization S hS strictHenselIsHenselization_holds
  have l2 : ValuationRingPreimageHenselian S := valuationRingPreimageHenselian_of_isStandard hS
  have l3 : MemScaledHenselizationForLargeExponents S := memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS l1
  have l4 : ScaledHenselizationPassesDown S := scaledHenselizationPassesDown_of_coefficientFieldLifts hS l1
  have l5 : TowerDerivationsBoundedOnCharts S := towerDerivationsBoundedOnCharts S hS c10
  have d5 : ChartScaledHenselizationIsRegular S := chartScaledHenselizationIsRegular_of_coefficientFieldLifts hS l1 cL1 c7 c10
  have dder : DualDerivationsExist S := dualDerivationsExist S hS l1
  have d6 : ResidueDerivationExtension S Ch := residueDerivationExtension_of_coefficientFieldLifts S Ch hS hCh l1
  have p1 : PrincipalPartApproximation S Ch := principalPartApproximation_of_chartScaledHenselizationIsRegular S Ch hS hCh l1 d5 c7 c10
  have b3 : ScaledDerivationIsGood S Ch := scaledDerivationIsGood hS hCh l1 l2 l4 l5 d5 d6 p1 dder c5 c7 c12 cd5
  have q1 : ChartRingContainsAffineRing S Ch := chartRingContainsAffineRing_holds S Ch hS hCh l1 l2 l4 d5 c7 cd5
  have q2 : GaloisClosureChartEtale S Ch := galoisClosureChartEtale_of_extensionFacts S Ch hS hCh l1 l2 l4 d5 c7
    (chartRingIndEtaleOverRegularLocal_of_setting hS hCh l1 l2 l4 d5 Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds)
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale
    Algebra.unramifiedIffLeInertiaField
  exact ⟨l1, l2, l3, l4, l5, d5, d6, dder, p1, b3, q1, q2⟩

end PartB

theorem chartHenselIsIndEtaleOverCoordinateRing_holds : ChartHenselIsIndEtaleOverCoordinateRing.{u} := fun _ _ _ _ _ _ _ _ _ S Ch hS hCh =>
  have h := allLocalToGlobalSteps_of_isStandard_of_isValid S Ch hS hCh
  chartRingIndEtaleOverRegularLocal_of_setting hS hCh h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2.1 Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds

theorem existsKummerNormalizedSetting_of_kummerVeryGoodDataUnderUnitMultiples (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) : ExistsKummerNormalizedSetting.{u} :=
  existsKummerNormalizedSetting_of_kummerVeryGoodDataUnderUnitMultiples_of_modelPointEqOnLcLocus hVU modelPointEqOnLcLocus

theorem existsSettingForValuation_of_kummerVeryGoodDataUnderUnitMultiples (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) : ExistsSettingForValuation.{u} :=
  existsSettingForValuation_of_claims (existsKummerNormalizedSetting_of_kummerVeryGoodDataUnderUnitMultiples hVU) existsStrictHenselizationInAlgClosure (Local.Uniformization.forallScaledGoodChartExists_of_denseCases denseCasesExistForAllData_holds)
    existsNonzeroDerivation (stdSettingChoiceLemmas_of_strictHenselIsHenselization strictHenselIsHenselization_holds)

theorem bridgeAtGenericPoint_of_kummerVeryGoodDataUnderUnitMultiples (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) : BridgeAtGenericPoint.{u} :=
  bridgeAtGenericPoint_of_claims (existsKummerNormalizedSetting_of_kummerVeryGoodDataUnderUnitMultiples hVU) existsStrictHenselizationInAlgClosure (Local.Uniformization.forallScaledGoodChartExists_of_denseCases denseCasesExistForAllData_holds)
    existsNonzeroDerivation (stdSettingChoiceLemmas_of_strictHenselIsHenselization strictHenselIsHenselization_holds)

theorem chartsExistClaim_holds : ChartsExistClaim.{u} := chartsExistClaim_of_strictHenselIsHenselization strictHenselIsHenselization_holds

theorem existsFrameModelVeryGoodAtCentreNonGeneric_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hB4 : VeryGoodCentreClaim.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentreNonGeneric.{u} :=
  existsFrameModelVeryGoodAtCentreNonGeneric_of_components (existsSettingForValuation_of_kummerVeryGoodDataUnderUnitMultiples hVU) hB4 chartsExistClaim_holds GlobalStep.exists_galoisStableIdeal_blowup_descent GlobalStep.veryGoodOfDataAtOneMaximalIdeal

theorem existsFrameModelVeryGoodAtCentreGeneric_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hB4 : VeryGoodCentreClaim.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentreGeneric.{u} :=
  existsFrameModelVeryGoodAtCentreGeneric_of_components (bridgeAtGenericPoint_of_kummerVeryGoodDataUnderUnitMultiples hVU) hB4 chartsExistClaim_holds GlobalStep.exists_galoisStableIdeal_blowup_descent GlobalStep.veryGoodOfDataAtOneMaximalIdeal

end

theorem existsFrameModelVeryGoodAtCentre_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hB4 : VeryGoodCentreClaim.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentre.{u} :=
  GlobalStep.existsFrameModelVeryGoodAtCentre_of_generic_nonGeneric (existsFrameModelVeryGoodAtCentreGeneric_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim hVU hB4) (existsFrameModelVeryGoodAtCentreNonGeneric_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim hVU hB4)

section

theorem veryGoodCentreClaim_holds : VeryGoodCentreClaim.{u} := fun _ _ _ _ _ _ _ _ _ S Ch hS hCh hG =>
  have h := allLocalToGlobalSteps_of_isStandard_of_isValid S Ch hS hCh
  have c := frameFacts_of_isStandard S hS
  existsGoodModel_of_chartRingIndEtaleOverRegularLocal_of_noetherianWithIntegralFractions S Ch hS hCh h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2.1 c.2.1 c.2.2.2.2.2
    (chartRingIndEtaleOverRegularLocal_of_setting hS hCh h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2.1 Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds)
    h.2.2.2.2.2.2.2.2.2.1 hG

end

theorem existsFrameModelVeryGoodAtCentre_of_kummerVeryGoodDataUnderUnitMultiples (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) : GlobalStep.ExistsFrameModelVeryGoodAtCentre.{u} :=
  existsFrameModelVeryGoodAtCentre_of_kummerVeryGoodDataUnderUnitMultiples_of_veryGoodCentreClaim hVU veryGoodCentreClaim_holds

theorem existsFrameModelVeryGoodAtCentre_holds : GlobalStep.ExistsFrameModelVeryGoodAtCentre.{u} :=
  existsFrameModelVeryGoodAtCentre_of_kummerVeryGoodDataUnderUnitMultiples vgDataAtStableUnderUnitMultiples

end Foliation.Curves.LocalToGlobal
