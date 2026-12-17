import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.NormedFamily
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.FiniteOrbitSupport
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.ClosenessEstimates
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.AlgebraicClosureMatroid
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.SphericallyCompleteHahnSeries
open Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields.ConstantCoeffResidue
open Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

theorem constantCoeff_eq_of_lt {x y : HahnSeriesField κ} (h : ‖x - y‖ < 1) : x.coeff 0 = y.coeff 0 := by
  have := HahnSeriesField.norm_lt_one_iff.1 h 0 le_rfl
  rwa [HahnSeriesField.coeff_sub, sub_eq_zero] at this

theorem lt_of_constantCoeff_eq {x y : HahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x.coeff 0 = y.coeff 0) :
    ‖x - y‖ < 1 := HahnSeriesField.norm_lt_one_iff.2 fun δ hδ => by
  rw [HahnSeriesField.coeff_sub]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [HahnSeriesField.norm_le_one_iff.1 hx δ hδ, HahnSeriesField.norm_le_one_iff.1 hy δ hδ, sub_zero]
  · rw [h, sub_self]

theorem lt_bound {x : HahnSeriesField κ} (hx : ‖x‖ ≤ 1) : ‖x - HahnSeriesField.CoefficientField (x.coeff 0)‖ < 1 :=
  lt_of_constantCoeff_eq hx (HahnSeriesField.norm_C_le _) (HahnSeriesField.coeff_C_zero _).symm

theorem constantCoeff_mul {x y : HahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [← HahnSeriesField.coeff_C_zero (x.coeff 0 * y.coeff 0), map_mul]
  refine constantCoeff_eq_of_lt (norm_sub_lt (b := x * HahnSeriesField.CoefficientField (y.coeff 0)) ?_ ?_)
  · rw [← mul_sub, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) (lt_bound hy)
  · rw [← sub_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt_bound hx) (HahnSeriesField.norm_C_le _)

theorem constantCoeff_one : (1 : HahnSeriesField κ).coeff 0 = 1 := by
  rw [← map_one HahnSeriesField.CoefficientField, HahnSeriesField.coeff_C_zero]

theorem constantCoeff_isometry (g : IsIsometric k (HahnSeriesField κ)) {z : HahnSeriesField κ} (hz : ‖z‖ ≤ 1) :
    ((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) (HahnSeriesField.CoefficientField (z.coeff 0))).coeff 0 = ((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) z).coeff 0 :=
  (constantCoeff_eq_of_lt (by rw [IsIsometric.norm_sub]; exact lt_bound hz)).symm

noncomputable def restrictHom (g : IsIsometric k (HahnSeriesField κ)) : κ →ₐ[k] κ where
  toFun c := ((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) (HahnSeriesField.CoefficientField c)).coeff 0
  map_one' := by rw [map_one, map_one, constantCoeff_one]
  map_mul' a b := by
    rw [map_mul, map_mul, constantCoeff_mul] <;> rw [IsIsometric.norm_apply] <;> exact HahnSeriesField.norm_C_le _
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add, HahnSeriesField.coeff_add]
  commutes' a := by rw [← HahnSeriesField.algebraMap_eq, AlgEquiv.commutes, HahnSeriesField.algebraMap_eq, HahnSeriesField.coeff_C_zero]

theorem residueHom_mul (g h : IsIsometric k (HahnSeriesField κ)) (c : κ) : restrictHom (g * h) c = restrictHom g (restrictHom h c) :=
  (constantCoeff_isometry g ((IsIsometric.norm_apply h _).trans_le (HahnSeriesField.norm_C_le c))).symm

theorem residueHom_one (c : κ) : restrictHom (1 : IsIsometric k (HahnSeriesField κ)) c = c := HahnSeriesField.coeff_C_zero c

noncomputable def restrict : IsIsometric k (HahnSeriesField κ) →* (κ ≃ₐ[k] κ) where
  toFun g := AlgEquiv.ofAlgHom (restrictHom g) (restrictHom g⁻¹)
    (AlgHom.ext fun c => (residueHom_mul g g⁻¹ c).symm.trans (by rw [mul_inv_cancel]; exact residueHom_one c))
    (AlgHom.ext fun c => (residueHom_mul g⁻¹ g c).symm.trans (by rw [inv_mul_cancel]; exact residueHom_one c))
  map_one' := AlgEquiv.ext (residueHom_one (k := k))
  map_mul' g h := AlgEquiv.ext (residueHom_mul g h)

theorem residue_apply (g : IsIsometric k (HahnSeriesField κ)) (c : κ) :
    restrict g c = ((g : HahnSeriesField κ ≃ₐ[k] HahnSeriesField κ) (HahnSeriesField.CoefficientField c)).coeff 0 := rfl

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : IsSphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

instance instCompleteSpaceHahnSeriesField : CompleteSpace (HahnSeriesField κ) := completeSpace_of_sphericallyComplete (sphericallyComplete_hahnSeries κ)

end Desingularization.SemistableReduction.RegularModels.GeometricFields.ConstantCoeffResidue
