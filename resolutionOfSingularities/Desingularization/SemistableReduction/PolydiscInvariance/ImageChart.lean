import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ResidueCoordinateCount
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial Desingularization.SemistableReduction.CubeTranslations.ImageChart
universe u

namespace ImageChart
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def imageChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (C : LogCoordinateSystem η) (hC : C.IsChart) : MonomialChart (normValuation Ω) L where
  r := C.r
  c := C.c
  s := C.d
  x := fun i => P (C.x i)
  y := fun j => P (C.y j)
  W := fun l => P (C.W l)
  R := imageRing P C
  aff := exists_isAffineModel_imageRing_eq C hP hL
  x_mem := monomialCoord_mem_imageRing C hP
  y_mem := regularCoord_mem_imageRing C hP
  W_mem := fun l => map_mem_imageRing C (residueCoord_mem C l)
  max_eq := exists_eq_sum_mul_coords_of_lt_one C hP
  valIndep := multiplicativelyIndependentValues_monomialCoord C hP hC
  resIndep := algebraicIndependentResidues_residueCoord C hP
  res_sep := exists_residue_separable_polynomial C hP
  r_eq := numMonomialCoords_eq_rationalRank C hP hL hK hC
  s_eq := numResidueCoords_eq_residueTrdeg C hP hL hK hC
  dim_eq := by
    rw [← C.dim]
    exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (PullbackChart.eq_fieldRange hL).symm)).trdeg_eq

theorem isImageChart_imageChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (C : LogCoordinateSystem η) (hC : C.IsChart) : IsImageChart P C (imageChart hP hL hK C hC) :=
  ⟨Subalgebra.coe_map _ _, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
end ImageChart

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem chartGivesImageChart : ChartGivesImageChart k := by
  intro K _ _ Ω _ _ _ _ η P L hP hL hK C hC
  exact ⟨ImageChart.imageChart hP hL hK C hC, ImageChart.isImageChart_imageChart hP hL hK C hC⟩
end Desingularization.SemistableReduction.CubeTranslations
