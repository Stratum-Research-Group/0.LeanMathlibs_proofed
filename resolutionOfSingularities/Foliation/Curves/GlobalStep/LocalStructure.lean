import Foliation.Curves.GlobalStep.LocalStructureInduction
import Foliation.Curves.GlobalStep.PointDimensionBound
import Foliation.Curves.GlobalStep.SeminormCentredAtSpecialization
import Foliation.Curves.GlobalStep.UnconditionalStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels GlobalStep

universe u

theorem preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre_of_pointKrullDimBounded (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) (hPt : ExistsPtWithSupportCentered.{u})
    (hDim : PointKrullDimBounded.{u}) : PreGoodNeighbourhoodOfStrictTransform.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hs W hWm ξ hξ hξV
  have := perfectBaseField_of_charZero k
  obtain ⟨J, hJi, hJc, hW'm, hξW', V, hV, hcov⟩ :=
    preGoodBlowupNearClosure_all hREL h4 hG hPt hDim k K D hD hXc hs W ξ hWm hξ hξV
  have hX := singularLocusClosedByIdeal k K D hD sX AX hXc hs
  have hW := isVariety_of_isPrincipalizingBlowupModel hX.1 hWm
  have hVGpg := h4 k K D hD sX AX hXc hs W hWm
  have hβspec := isCoherentIdeal_badLocusIdeal_and_one_mem_iff hW hVGpg.1 hξ hξV
  refine ⟨J, normalizedBlowup W J, hJi, fun R hR _ hvg => ?_, fun R hR hn => ?_, rfl, hW'm, hξW', V, hV, hcov⟩
  · exact Seeing.one_mem_of_isCosupportedIn hW hJi hJc hR ((hβspec.2 R hR).2 (Or.inl hvg))
  · exact Seeing.one_mem_of_isCosupportedIn hW hJi hJc hR ((hβspec.2 R hR).2 (Or.inr ⟨hR, hn⟩))

theorem preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) : PreGoodNeighbourhoodOfStrictTransform.{u} :=
  preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre_of_pointKrullDimBounded hREL h4 hG existsPtWithSupportCentered pointKrullDimBounded

theorem preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentreGeneric_of_existsFrameModelVeryGoodAtCentreNonGeneric (hW : ExistsFrameModelVeryGoodAtCentreGeneric.{u}) (hT : ExistsFrameModelVeryGoodAtCentreNonGeneric.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) : PreGoodNeighbourhoodOfStrictTransform.{u} :=
  preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre (existsFrameModelVeryGoodAtCentre_of_generic_nonGeneric hW hT) h4 hG

theorem preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre_of_veryGoodOfKummerGood (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (hDe : VeryGoodOfKummerGood.{u}) (hG : StructureOfCompactUnion.{u}) : PreGoodNeighbourhoodOfStrictTransform.{u} :=
  preGoodNeighbourhoodOfStrictTransform_of_existsFrameModelVeryGoodAtCentre hREL (veryGoodLocusIsOpenAndPreGood_of_veryGoodOfKummerGood hDe) hG

end Foliation.Curves.GlobalStep
