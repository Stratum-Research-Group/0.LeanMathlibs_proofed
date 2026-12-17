import Mathlib
import Foliation.Curves.GaloisCharts.FunctionFieldOfGluedModel
import Foliation.Curves.GaloisCharts.GluingMapPropernessIsoLocus

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement.CompleteModels Foliation.Compat.FiniteGeneration

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem modelGluesToScheme : ModelGluesToScheme.{u} := by
  intro k K _ _ _ s A hmd hsep
  let D : SeparatedModelData k K s := ⟨A, hmd, hsep⟩
  obtain ⟨φ, hφ⟩ := D.exists_functionField_hom_compatible_with_germs
  refine ⟨D.subringAtlas.glued, inferInstance, D.specToGlued, D.gluedToSpecBase, φ, fun j => inferInstance, D.exists_mem_range_specToGlued, D.specToGlued_eq_of_localizationSet_eq, D.specToGlued_comp_gluedToSpecBase, D.gluedToSpecBase_locallyOfFiniteType_and_quasiCompact.1, D.gluedToSpecBase_locallyOfFiniteType_and_quasiCompact.2,
    D.isSeparated_gluedToSpecBase, ?_, ?_⟩
  · intro j y
    unfold stalkImageVia
    rw [range_stalk_in_field_of_isOpenImmersion (D.specToGlued j) φ _ (hφ j) y, range_specFunctionFieldLift_stalk]
    rfl
  · intro j
    let _ := Statement.specFunctionFieldAlgebra (A j)
    let f := specFunctionFieldLift (D.chartAlgebraToField j) (D.chartAlgebraToField_injective j)
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hmd.2 j).2 x
      let _ := algebraSpecFunctionFieldOfDomain (D.chartAlgebra j)
      refine ⟨algebraMap (D.chartAlgebra j) _ ⟨a, ha⟩ / algebraMap (D.chartAlgebra j) _ ⟨b, hb⟩, ?_⟩
      rw [map_div₀, specFunctionFieldLift_algebraMap, specFunctionFieldLift_algebraMap]
      rfl
    let e := RingEquiv.ofBijective f ⟨f.injective, hsurj⟩
    refine ⟨e.symm.toRingHom, fun a => ?_, fun U _ _ t => ?_⟩
    · apply e.injective
      exact (e.apply_symm_apply _).trans (specFunctionFieldLift_algebraMap _ (D.chartAlgebraToField_injective j) a).symm
    · apply e.injective
      exact (e.apply_symm_apply _).trans (hφ j U t)

end Foliation.Curves.GaloisCharts
