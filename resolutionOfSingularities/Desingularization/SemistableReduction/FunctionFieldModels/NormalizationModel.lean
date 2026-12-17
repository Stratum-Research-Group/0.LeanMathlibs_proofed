import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFinite
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem imageOfClosedPoint_mem_preimage (hne : genericPoint S ∈ U) : imageOfClosedPoint S ∈ fromNormalization S ⁻¹ᵁ U := by
  show fromNormalization S (imageOfClosedPoint S) ∈ U
  rw [fromNormalization_imageOfClosedPoint]; exact hne

theorem stalkNormalizationToFunctionField_germ (b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    (stalkNormalizationToFunctionField S).hom (((normalization S).presheaf.germ _ (imageOfClosedPoint S) (imageOfClosedPoint_mem_preimage hne)).hom b) =
      (sectionsPreimageIsoFunctionField hne).hom.hom ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  have h1 := congrArg (fun φ => φ.hom b) (Scheme.germ_stalkClosedPointTo (toNormalization S) (fromNormalization S ⁻¹ᵁ U) (imageOfClosedPoint_mem_preimage hne))
  have h2 := congrArg (fun φ => φ.hom b) ((fromSpecFunctionField S).normalizationObjIso_hom_val hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  unfold stalkNormalizationToFunctionField
  erw [h1]
  have h2' : (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) =
      ((toNormalization S).appLE (fromNormalization S ⁻¹ᵁ U) (fromSpecFunctionField S ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage])).hom b := h2
  rw [h2']
  simp only [sectionsPreimageIsoFunctionField, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply, Scheme.Hom.appLE]
  congr 1

end

end Desingularization.SemistableReduction.SchemeModels.Normalization
