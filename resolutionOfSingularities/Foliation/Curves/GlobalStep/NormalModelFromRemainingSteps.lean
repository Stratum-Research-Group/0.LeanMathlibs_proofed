import Foliation.Curves.GlobalStep.UnconditionalStatements
import Foliation.Curves.GlobalStep.ComparisonConsequences
import Foliation.Curves.GlobalStep.StructureOfCompactUnionReduction
import Foliation.Curves.GlobalStep.GluedModelIsStructureFromBlowups
import Foliation.Curves.GlobalStep.ResolutionFromLocalStructure
import Foliation.Curves.GlobalStep.TauIdealsAndJoin
import Foliation.Curves.GlobalStep.ColonOfJoinIdeal
import Foliation.Curves.GlobalStep.ComparisonConstants
import Foliation.Curves.GlobalStep.IntegralClosureInclusion
import Foliation.Curves.GlobalStep.KummerDescent
import Foliation.Curves.GlobalStep.BlowupAgreesWithOverlap

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

universe u

theorem structureOfCompactUnion_of_joinSteps (hL2 : JoinBlowupMinDeltaPreGood.{u}) (hD3 : DeltaDifferenceEffectiveQCartier.{u}) (hL3 : DeltaDifferenceBoundedPushforwardIdeal.{u}) (hD4 : TruncatedFunctionBracketIdealsExist.{u})
    (hL4 : BracketPushforwardIntegralClosureBound.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : StructureOfCompactUnion.{u} :=
  structureOfCompactUnion_of_blowupStatements structureRefinementSeesFamily hL2 hD3 hL3 hD4 (secondBlowupIdealsInvertible_of_bracketPushforwardIntegralClosureBound hL4) (secondBlowupOpenInBModelSameTube_of_bracketPushforwardIntegralClosureBound hL4) (gluedModelIsStructure_of_secondBlowup hL6 hL7)

theorem exists_normalModel_phi_le_delta_piInvertible_of_remainingSteps (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hDe : VeryGoodOfKummerGood.{u})
    (hL2 : JoinBlowupMinDeltaPreGood.{u}) (hD3 : DeltaDifferenceEffectiveQCartier.{u}) (hL3 : DeltaDifferenceBoundedPushforwardIdeal.{u}) (hD4 : TruncatedFunctionBracketIdealsExist.{u})
    (hL4 : BracketPushforwardIntegralClosureBound.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  existsLogCanonicalModificationPrincipalizing_of_existsFrameModelVeryGoodAtCentre hREL (veryGoodLocusIsOpenAndPreGood_of_veryGoodOfKummerGood hDe) (structureOfCompactUnion_of_joinSteps hL2 hD3 hL3 hD4 hL4 hL6 hL7)

theorem exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_descent (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hDe : VeryGoodOfKummerGood.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) :
    ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_remainingSteps hREL hDe joinBlowupMinDeltaPreGood deltaDifferenceEffectiveQCartier deltaDifferenceBoundedPushforwardIdeal truncatedFunctionBracketIdealsExist bracketPushforwardIntegralClosureBound hL6 hL7

theorem exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta_of_secondBlowupAgreesWithJoinInMiddle (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_descent hREL veryGoodOfKummerGood hL6 hL7

theorem exists_normalModel_phi_le_delta_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta_of_secondBlowupAgreesWithJoinInMiddle (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta_of_secondBlowupAgreesWithJoinInMiddle hREL hL6 hL7)

theorem exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta_of_secondBlowupAgreesWithJoinInMiddle hREL hL6 secondBlowupAgreesWithJoinInMiddle

theorem exists_normalModel_phi_le_delta_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (exists_normalModel_phi_le_delta_piInvertible_of_existsFrameModelVeryGoodAtCentre_of_secondBlowupPreGoodDeltaSubEta hREL hL6)

end Foliation.Curves.GlobalStep
