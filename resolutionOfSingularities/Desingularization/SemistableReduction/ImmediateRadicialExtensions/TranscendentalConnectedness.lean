import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PointsAtRadius
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointAtRadius_mem_tensorSpectrum [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) : pointAtRadius a hN x r ∈ tensorSpectrum C N N' := by
  obtain ⟨hv, -⟩ := seminorm_of_mem_tensorSpectrum hx
  have q1 := fun z : N ⊗[C] N' => aeval_reprDenominator_ne_zero a hN z
  refine ⟨fun z w => ?_, fun z w => ?_, fun n b => ?_⟩
  · rw [pointAtRadius_eq_gaussNorm_div ha hx hr hρ (z * w) (reprDenominator a hN z * reprDenominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w)) (reprNumerator a hN z * reprNumerator a hN w) (by
        rw [Polynomial.map_mul, map_mul, map_mul, ← mul_evalTensor_reprDenominator a hN z, ← mul_evalTensor_reprDenominator a hN w]; ring),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, map_mul, norm_mul, pointAtRadius, pointAtRadius]
    ring
  · have hA := norm_pos_iff.mpr (q1 z)
    have hB := norm_pos_iff.mpr (q1 w)
    rw [pointAtRadius_eq_gaussNorm_div ha hx hr hρ (z + w) (reprDenominator a hN z * reprDenominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w))
        (reprNumerator a hN z * (reprDenominator a hN w).map (algebraMap C N') +
          reprNumerator a hN w * (reprDenominator a hN z).map (algebraMap C N')) (by
        rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← mul_evalTensor_reprDenominator a hN z,
          ← mul_evalTensor_reprDenominator a hN w]; ring), pointAtRadius, pointAtRadius, map_mul, norm_mul]
    have h1 := Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_add_le (ι := evalTensor (C := C) (N' := N') a) hv hr
      (reprNumerator a hN z * (reprDenominator a hN w).map (algebraMap C N'))
      (reprNumerator a hN w * (reprDenominator a hN z).map (algebraMap C N'))
    rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, gaussNorm_evalTensor_map a hx hr hρ, gaussNorm_evalTensor_map a hx hr hρ] at h1
    rw [div_le_iff₀ (mul_pos hA hB)]
    refine h1.trans (le_of_eq ?_)
    rw [max_mul_of_nonneg _ _ (mul_pos hA hB).le]
    congr 1 <;> field_simp
  · obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_ne_zero a hN n
    rw [pointAtRadius_eq_gaussNorm_div ha hx hr hρ _ Q hQ (P.map (algebraMap C N') * Polynomial.C b) (by
        rw [map_mul, evalTensor_map, evalTensor_map, evalTensor_C, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]; simp),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, gaussNorm_evalTensor_map a hx hr hρ, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_C hv hr, apply_evalTensor_C a hx, norm_div]
    ring

theorem isConnected_tensorSpectrum_of_transcendental [IsAlgClosed C] (ha : Transcendental C a)
    (hN' : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (hne : (tensorSpectrum C N N').Nonempty) :
    IsConnected (tensorSpectrum C N N') := by
  obtain ⟨x₀, hx₀⟩ := hne
  set hN := hN'
  refine ⟨⟨x₀, hx₀⟩, isPreconnected_of_forall (pointAtRadius a hN x₀ (distToBase (C := C) a)) fun y hy => ?_⟩
  have hI : ∀ r ∈ Set.Icc 0 (distToBase (C := C) a), pointAtRadius a hN y r ∈ tensorSpectrum C N N' := fun r hr =>
    pointAtRadius_mem_tensorSpectrum ha hy hr.1 fun c => hr.2.trans (distToBase_le a c)
  refine ⟨(fun r => pointAtRadius a hN y r) '' Set.Icc 0 (distToBase (C := C) a), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hI r hr
  · exact ⟨distToBase (C := C) a, ⟨distToBase_nonneg a, le_rfl⟩, pointAtRadius_distToBase_eq hy hx₀⟩
  · exact ⟨0, ⟨le_rfl, distToBase_nonneg a⟩, pointAtRadius_zero hy⟩
  · exact isPreconnected_Icc.image _ continuous_pointAtRadius.continuousOn

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
