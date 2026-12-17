import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalk
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

section
variable (S : Scheme.{u}) [IsIntegral S]

noncomputable def fromSpecFunctionField : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)

variable [QuasiSeparatedSpace S]

noncomputable abbrev normalization : Scheme.{u} := (fromSpecFunctionField S).normalization

noncomputable abbrev fromNormalization : normalization S ⟶ S := (fromSpecFunctionField S).fromNormalization

noncomputable abbrev toNormalization : Spec S.functionField ⟶ normalization S := (fromSpecFunctionField S).toNormalization

instance instIsIntegralNormalization : IsIntegral (normalization S) := inferInstance

noncomputable def imageOfClosedPoint : normalization S := toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem fromNormalization_imageOfClosedPoint : fromNormalization S (imageOfClosedPoint S) = genericPoint S := by
  have h : (toNormalization S ≫ fromNormalization S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

noncomputable def stalkNormalizationToFunctionField : (normalization S).presheaf.stalk (imageOfClosedPoint S) ⟶ S.functionField :=
  Scheme.stalkClosedPointTo (toNormalization S)

end

end Desingularization.SemistableReduction.SchemeModels.Normalization
