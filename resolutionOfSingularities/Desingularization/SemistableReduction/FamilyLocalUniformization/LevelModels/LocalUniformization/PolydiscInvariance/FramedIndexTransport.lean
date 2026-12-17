import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.EmbeddedChartOfChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

namespace ImageCoordinateShift
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

def toFramedIndex (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) : C.CoordIndex → Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (Fin.castAdd C.s j))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr l)
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inl (Fin.natAdd C.c j))

def ofFramedIndex (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d → C.CoordIndex
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl j) => Fin.addCases (fun j => Sum.inr (Sum.inl j)) (fun j => Sum.inr (Sum.inr (Sum.inr j))) j
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (Sum.inl l))

theorem ofFramedIndex_toFramedIndex (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (i : C.CoordIndex) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex C (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C i) = i := by
  rcases i with i | i | i | i <;> simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex]

theorem toFramedIndex_ofFramedIndex (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (i : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex C i) = i := by
  rcases i with i | j | l
  · rfl
  · induction j using Fin.addCases with
    | left j => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex]
    | right j => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex]
  · rfl

theorem toFramedIndex_injective (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) {i j : C.CoordIndex} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C i = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C j) : i = j := by
  have := congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex C) h
  rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex_toFramedIndex, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex_toFramedIndex] at this

noncomputable def imageFramedRing [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) : Desingularization.SemistableReduction.LevelSubrings.FramedRing L where
  r := C.r
  c := C.c + C.s
  s := C.d
  π := C.ϖ
  x0 := P C.complementaryCoord
  x := fun i => P (C.x i)
  y := Fin.append (fun j => P (C.y j)) (fun j => P (C.x' j))
  W := fun l => P (C.W l)
  R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C
  aff := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_isAffineModel_imageRing_eq_localizationAtCenter C hP hL
  pi_ne := C.ϖne
  pi_lt := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_simplexConstant_lt_one C hP
  prod_eq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.map_complementaryCoord_mul_prod_eq_simplexConstant C
  x0_mem := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.complementaryCoord_mem_imageRing_and_lt_one C hP
  x_mem := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.boundaryCoord_mem_imageRing_and_lt_one C hP
  y_mem := fun j => by
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.interiorCoord_mem_imageRing_and_lt_one C hP j
    | right j => rw [Fin.append_right]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.frameCoord_mem_imageRing_and_lt_one C hP j
  W_mem := fun l => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residueCoord_mem C l)
  max_eq := fun f hf hlt => by
    obtain ⟨ϖ, a₀, a', a, b, b', h1, h2, h3, h4, h5, h6, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_sum_coord_of_normValuation_lt_one C hP f hf hlt
    refine ⟨ϖ, a₀, a', a, Fin.append b b', h1, h2, h3, h4, fun j => ?_, ?_⟩
    · induction j using Fin.addCases with
      | left j => rw [Fin.append_left]; exact h5 j
      | right j => rw [Fin.append_right]; exact h6 j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring
  resIndep := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residuesAlgebraicIndependent_residueCoord C hP
  res_sep := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_polynomial_residually_separable_at C hP
  dim_eq := by
    rw [show C.r + (C.c + C.s) + C.d = C.r + C.c + C.d + C.s by ring, ← C.dim]
    exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.eq_fieldRange hL).symm)).trdeg_eq

theorem imageFramedRing_coord_toFramedIndex [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (i : C.CoordIndex) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C).coord (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C i) = P (C.coord i) := by
  rcases i with i | i | i | i
  · rfl
  · change (Fin.append (fun j => P (C.y j)) (fun j => P (C.x' j))) (Fin.castAdd C.s i) = P (C.y i)
    rw [Fin.append_left]
  · rfl
  · change (Fin.append (fun j => P (C.y j)) (fun j => P (C.x' j))) (Fin.natAdd C.c i) = P (C.x' i)
    rw [Fin.append_right]

noncomputable def equivImageField (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) : K ≃ₐ[k] L :=
  P.equivFieldRange.trans (IntermediateField.equivOfEq (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.eq_fieldRange hL).symm)

theorem equivImageField_apply (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (f : K) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL f : L) : Ω) = P f := rfl

theorem equivImageField_symm_apply_of_eq (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) {f : K} {z : L} (h : (z : Ω) = P f) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z = f := by
  apply (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).injective
  apply Subtype.ext
  rw [AlgEquiv.apply_symm_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_apply, h]

theorem apply_equivImageField_symm (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (z : L) : P ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z) = (z : Ω) := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_apply hL, AlgEquiv.apply_symm_apply]

noncomputable def transportCoordinateShift (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) : L →ₐ[k] PowerSeries L :=
  ((MvPowerSeries.mapAlgHom (σ := Unit) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).toAlgHom).comp α).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm.toAlgHom

theorem coeff_transportCoordinateShift (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (z : L) (n : ℕ) :
    PowerSeries.coeff n (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α z) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL (coeff (Finsupp.single () n) (α ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z))) := rfl

theorem transportCoordinateShift_apply (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (z : L) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α z = MvPowerSeries.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).toAlgHom.toRingHom (α ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z)) := rfl

theorem constantCoeff_transportCoordinateShift (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (hM : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α) (f : L) :
    PowerSeries.constantCoeff (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α f) = f := by
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.coeff_transportCoordinateShift hL α f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hM, AlgEquiv.apply_symm_apply]
end ImageCoordinateShift
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
