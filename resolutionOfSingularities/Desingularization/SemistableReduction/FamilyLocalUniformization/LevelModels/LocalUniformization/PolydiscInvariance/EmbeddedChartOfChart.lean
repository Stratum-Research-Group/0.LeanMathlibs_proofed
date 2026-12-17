import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ResidueCountTranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
universe u

namespace ImageChart
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def imageChart [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)
    (hC : C.IsChart) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L where
  r := C.r
  c := C.c
  s := C.d
  π := C.ϖ
  x0 := P C.complementaryCoord
  x := fun i => P (C.x i)
  y := fun j => P (C.y j)
  W := fun l => P (C.W l)
  R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C
  aff := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_isAffineModel_imageRing_eq_localizationAtCenter C hP hL
  pi_ne := C.ϖne
  pi_lt := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_simplexConstant_lt_one C hP
  prod_eq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.map_complementaryCoord_mul_prod_eq_simplexConstant C
  x0_mem := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.complementaryCoord_mem_imageRing_and_lt_one C hP
  x_mem := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.boundaryCoord_mem_imageRing_and_lt_one C hP
  y_mem := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.interiorCoord_mem_imageRing_and_lt_one C hP
  W_mem := fun l => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residueCoord_mem C l)
  max_eq := fun f hf hlt => by
    obtain ⟨ϖ, a₀, a', a, b, b', h1, h2, h3, h4, h5, -, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_sum_coord_of_normValuation_lt_one C hP f hf hlt
    have hs : ∑ j, b' j * P (C.x' j) = 0 := by
      haveI : IsEmpty (Fin C.s) := by rw [hC.2.2.2.2]; infer_instance
      exact Fintype.sum_empty _
    exact ⟨ϖ, a₀, a', a, b, h1, h2, h3, h4, h5, by rw [hs, add_zero]⟩
  valIndep := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.valuesMulIndependent_boundaryCoord C hP hC
  resIndep := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residuesAlgebraicIndependent_residueCoord C hP
  res_sep := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_polynomial_residually_separable_at C hP
  r_eq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.numBoundary_eq_rationalRank C hP hL hK hG hC
  s_eq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.numResidue_eq_residueTrdeg C hP hL hK hG hC
  dim_eq := by
    rw [show C.r + C.c + C.d = C.r + C.c + C.d + C.s by rw [hC.2.2.2.2, add_zero], ← C.dim]
    exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.eq_fieldRange hL).symm)).trdeg_eq

theorem isImageChart_imageChart [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)
    (hC : C.IsChart) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P C (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageChart hP hL hK hG C hC) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
end ImageChart

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_embeddedChart_of_chart : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsEmbeddedChartOfChart vk := by
  intro K _ _ Ω _ _ _ _ η P L hP hL hK hG C hC
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageChart hP hL hK hG C hC, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isImageChart_imageChart hP hL hK hG C hC⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
