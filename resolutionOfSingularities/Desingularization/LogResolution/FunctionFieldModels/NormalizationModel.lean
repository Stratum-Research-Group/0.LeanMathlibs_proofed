import Desingularization.LogResolution.FunctionFieldModels.NormalizationFinite
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels.Normalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem imageOfClosedPoint_mem_preimage (hne : genericPoint S ∈ U) : imageOfClosedPoint S ∈ normalizationMap S ⁻¹ᵁ U := by
  show normalizationMap S (imageOfClosedPoint S) ∈ U
  rw [normalizationMap_imageOfClosedPoint]; exact hne

theorem stalkClosedPointToFunctionField_germ (b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    (stalkClosedPointToFunctionField S).hom (((normalization S).presheaf.germ _ (imageOfClosedPoint S) (imageOfClosedPoint_mem_preimage hne)).hom b) =
      (sectionsPreimageIso hne).hom.hom ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  have h1 := congrArg (fun φ => φ.hom b) (Scheme.germ_stalkClosedPointTo (toNormalization S) (normalizationMap S ⁻¹ᵁ U) (imageOfClosedPoint_mem_preimage hne))
  have h2 := congrArg (fun φ => φ.hom b) ((fromSpecFunctionField S).normalizationObjIso_hom_val hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  unfold stalkClosedPointToFunctionField
  erw [h1]
  have h2' : (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) =
      ((toNormalization S).appLE (normalizationMap S ⁻¹ᵁ U) (fromSpecFunctionField S ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage])).hom b := h2
  rw [h2']
  simp only [sectionsPreimageIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply, Scheme.Hom.appLE]
  congr 1

end

end Desingularization.LogResolution.SchemeModels.Normalization
