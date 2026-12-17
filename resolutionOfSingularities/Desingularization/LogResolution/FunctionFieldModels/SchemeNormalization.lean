import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels.Normalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

section
variable (S : Scheme.{u}) [IsIntegral S]

noncomputable def fromSpecFunctionField : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)

variable [QuasiSeparatedSpace S]

noncomputable abbrev normalization : Scheme.{u} := (fromSpecFunctionField S).normalization

noncomputable abbrev normalizationMap : normalization S ⟶ S := (fromSpecFunctionField S).fromNormalization

noncomputable abbrev toNormalization : Spec S.functionField ⟶ normalization S := (fromSpecFunctionField S).toNormalization

instance instIsIntegralNormalization : IsIntegral (normalization S) := inferInstance

noncomputable def imageOfClosedPoint : normalization S := toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem normalizationMap_imageOfClosedPoint : normalizationMap S (imageOfClosedPoint S) = genericPoint S := by
  have h : (toNormalization S ≫ normalizationMap S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

noncomputable def stalkClosedPointToFunctionField : (normalization S).presheaf.stalk (imageOfClosedPoint S) ⟶ S.functionField :=
  Scheme.stalkClosedPointTo (toNormalization S)

end

end Desingularization.LogResolution.SchemeModels.Normalization
