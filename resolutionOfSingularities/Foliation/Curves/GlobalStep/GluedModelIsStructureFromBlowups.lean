import Foliation.Curves.GlobalStep.GluedModelPreGoodNeighbourhood
import Foliation.Curves.GlobalStep.UnconditionalStatements

namespace Foliation.Curves.GlobalStep

universe u

theorem gluedModelIsStructure_of_secondBlowup (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : GluedModelIsStructure.{u} :=
  gluedModelIsStructure_of_secondBlowup_invariantBlowup hL6 hL7 invariantIdealBasicProperties blowupOfInvariantIdealPreGood

end Foliation.Curves.GlobalStep
