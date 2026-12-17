import Foliation.Curves.GlobalStep.StructureOfCompactUnionAssembly
import Foliation.Curves.GlobalStep.MirrorJoinAgreement
import Foliation.Curves.GlobalStep.GluingIdealsConstruction
import Foliation.Curves.GlobalStep.CommonCentreFromAgreement
import Foliation.Curves.GlobalStep.GluedNeighbourhoodOfCompact
import Foliation.Curves.GlobalStep.GluedModelDominatesSides
import Foliation.Curves.GlobalStep.GluedPiecesTubes
import Foliation.Curves.GlobalStep.SeparationSetup

namespace Foliation.Curves.GlobalStep

universe u

theorem structureOfCompactUnion_of_blowupStatements (h9 : StructureRefinementSeesFamily.{u}) (hL2 : JoinBlowupMinDeltaPreGood.{u}) (hD3 : DeltaDifferenceEffectiveQCartier.{u}) (hL3 : DeltaDifferenceBoundedPushforwardIdeal.{u})
    (hD4 : TruncatedFunctionBracketIdealsExist.{u}) (hD5 : SecondBlowupIdealsInvertible.{u}) (hL5 : SecondBlowupOpenInBModelSameTube.{u}) (hL9 : GluedModelIsStructure.{u}) : StructureOfCompactUnion.{u} :=
  structureOfCompactUnion_of_sectionLemmas separatingFunctionsForCompactUnion (sharedPresentationsStructuresExist_of_structureRefinementSeesFamily h9) hL2 hD3 hL3 hD4 hD5 hL5 mirrorDataExist gluingIdealsExist hL9

end Foliation.Curves.GlobalStep
