import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ImageDirectionDefs
import Desingularization.SemistableReduction.PolydiscInvariance.ImageChart
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

namespace ImageDirection
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem normValuation_lt_one_iff (z : Ω) : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by
  rw [← NNReal.coe_lt_coe, PullbackChart.normValuation_apply, NNReal.coe_one]

noncomputable def imageRegularChart [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) : RegularLocalChart L where
  r := C.r
  c := C.c
  s := C.d
  x := fun i => P (C.x i)
  y := fun j => P (C.y j)
  W := fun l => P (C.W l)
  R := ImageChart.imageRing P C
  aff := ImageChart.exists_isAffineModel_imageRing_eq C hP hL
  x_mem := fun i => ⟨(ImageChart.monomialCoord_mem_imageRing C hP i).1,
    fun h => C.x_ne i ((P : K →+* Ω).injective (by rw [map_zero]; exact h)),
    (normValuation_lt_one_iff _).1 (ImageChart.monomialCoord_mem_imageRing C hP i).2⟩
  y_mem := fun j => ⟨(ImageChart.regularCoord_mem_imageRing C hP j).1, (normValuation_lt_one_iff _).1 (ImageChart.regularCoord_mem_imageRing C hP j).2⟩
  W_mem := fun l => ImageChart.map_mem_imageRing C (ImageChart.residueCoord_mem C l)
  max_eq := fun f hf hlt => by
    obtain ⟨a, b, ha, hb, rfl⟩ := ImageChart.exists_eq_sum_mul_coords_of_lt_one C hP f hf ((normValuation_lt_one_iff _).2 hlt)
    exact ⟨Sum.elim a b, fun i => by cases i <;> simp [ha, hb], by simp [Fintype.sum_sum_type]⟩
  resIndep := ImageChart.algebraicIndependentResidues_residueCoord C hP
  res_sep := ImageChart.exists_residue_separable_polynomial C hP
  dim_eq := by
    rw [← C.dim]
    exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (PullbackChart.eq_fieldRange hL).symm)).trdeg_eq

theorem imageRegularChart_coordinates [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) (i : C.CoordinateIndex) :
    (imageRegularChart hP hL C).coordinates i = P (C.coord i) := by
  rcases i with i | i | i <;> rfl

noncomputable def equivImage (hL : IsImageField P L) : K ≃ₐ[k] L :=
  P.equivFieldRange.trans (IntermediateField.equivOfEq (PullbackChart.eq_fieldRange hL).symm)

theorem coe_equivImage_apply (hL : IsImageField P L) (f : K) : ((equivImage hL f : L) : Ω) = P f := rfl

theorem equivImage_symm_eq (hL : IsImageField P L) {f : K} {z : L} (h : (z : Ω) = P f) : (equivImage hL).symm z = f := by
  apply (equivImage hL).injective
  apply Subtype.ext
  rw [AlgEquiv.apply_symm_apply, coe_equivImage_apply, h]

theorem apply_equivImage_symm (hL : IsImageField P L) (z : L) : P ((equivImage hL).symm z) = (z : Ω) := by
  rw [← coe_equivImage_apply hL, AlgEquiv.apply_symm_apply]

noncomputable def transportToImage (hL : IsImageField P L) (α : SeriesAlgHom k K Unit) : L →ₐ[k] PowerSeries L :=
  ((MvPowerSeries.mapAlgHom (σ := Unit) (equivImage hL).toAlgHom).comp α).comp (equivImage hL).symm.toAlgHom

theorem coeff_transportToImage (hL : IsImageField P L) (α : SeriesAlgHom k K Unit) (z : L) (n : ℕ) :
    PowerSeries.coeff n (transportToImage hL α z) = equivImage hL (coeff (Finsupp.single () n) (α ((equivImage hL).symm z))) := rfl

theorem transportToImage_apply (hL : IsImageField P L) (α : SeriesAlgHom k K Unit) (z : L) :
    transportToImage hL α z = MvPowerSeries.map (equivImage hL).toAlgHom.toRingHom (α ((equivImage hL).symm z)) := rfl

theorem constantCoeff_transportToImage (hL : IsImageField P L) (α : SeriesAlgHom k K Unit) (hM : IsDeformation α) (f : L) :
    PowerSeries.constantCoeff (transportToImage hL α f) = f := by
  have h := coeff_transportToImage hL α f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hM,
    AlgEquiv.apply_symm_apply]
end ImageDirection
end Desingularization.SemistableReduction.CubeTranslations
