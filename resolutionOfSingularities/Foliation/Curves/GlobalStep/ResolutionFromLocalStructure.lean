import Foliation.Curves.GlobalStep.LocalStructure
import Foliation.Curves.GlobalStep.ResolutionFromPreGoodNeighbourhoods

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

universe u

theorem existsLogCanonicalModificationPrincipalizing_of_existsFrameModelVeryGoodAtCentre (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) : ExistsLogCanonicalModificationPrincipalizing.{u} :=
  existsLogCanonicalModificationPrincipalizing_of_preGoodNeighbourhood (preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre hREL h4 hG)

theorem existsLogCanonicalModification_of_existsFrameModelVeryGoodAtCentre (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) : ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_preGoodNeighbourhood (preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre hREL h4 hG)

end Foliation.Curves.GlobalStep
