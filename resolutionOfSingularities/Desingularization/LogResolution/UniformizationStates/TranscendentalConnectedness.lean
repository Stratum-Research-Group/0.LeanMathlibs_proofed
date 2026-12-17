import Desingularization.LogResolution.UniformizationStates.PointAtRadius
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointAtRadius_mem_tensorSpectrum [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) : pointAtRadius a hN x r ∈ tensorSpectrum C N N' := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  have q1 := fun z : N ⊗[C] N' => aeval_denominator_ne_zero a hN z
  refine ⟨fun z w => ?_, fun z w => ?_, fun n b => ?_⟩
  · rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ (z * w) (denominator a hN z * denominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w)) (numerator a hN z * numerator a hN w) (by
        rw [Polynomial.map_mul, map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, ← mul_evalAtTmulOne_denominator_eq_numerator a hN w]; ring),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, map_mul, norm_mul, pointAtRadius, pointAtRadius]
    ring
  · have hA := norm_pos_iff.mpr (q1 z)
    have hB := norm_pos_iff.mpr (q1 w)
    rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ (z + w) (denominator a hN z * denominator a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w))
        (numerator a hN z * (denominator a hN w).map (algebraMap C N') +
          numerator a hN w * (denominator a hN z).map (algebraMap C N')) (by
        rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z,
          ← mul_evalAtTmulOne_denominator_eq_numerator a hN w]; ring), pointAtRadius, pointAtRadius, map_mul, norm_mul]
    have h1 := Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_add_le (ι := evalAtTmulOne (C := C) (N' := N') a) hv hr
      (numerator a hN z * (denominator a hN w).map (algebraMap C N'))
      (numerator a hN w * (denominator a hN z).map (algebraMap C N'))
    rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, seminormOfRadius_map a hx hr hρ] at h1
    rw [div_le_iff₀ (mul_pos hA hB)]
    refine h1.trans (le_of_eq ?_)
    rw [max_mul_of_nonneg _ _ (mul_pos hA hB).le]
    congr 1 <;> field_simp
  · obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_ne_zero a hN n
    rw [pointAtRadius_eq_seminormOfRadius_div ha hx hr hρ _ Q hQ (P.map (algebraMap C N') * Polynomial.C b) (by
        rw [map_mul, evalAtTmulOne_map, evalAtTmulOne_map, evalAtTmulOne_C, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]; simp),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_C hv hr, apply_evalAtTmulOne_C a hx, norm_div]
    ring

theorem isConnected_tensorSpectrum_of_transcendental [IsAlgClosed C] (ha : Transcendental C a)
    (hN' : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (hne : (tensorSpectrum C N N').Nonempty) :
    IsConnected (tensorSpectrum C N N') := by
  obtain ⟨x₀, hx₀⟩ := hne
  set hN := hN'
  refine ⟨⟨x₀, hx₀⟩, isPreconnected_of_forall (pointAtRadius a hN x₀ (distToBaseField (C := C) a)) fun y hy => ?_⟩
  have hI : ∀ r ∈ Set.Icc 0 (distToBaseField (C := C) a), pointAtRadius a hN y r ∈ tensorSpectrum C N N' := fun r hr =>
    pointAtRadius_mem_tensorSpectrum ha hy hr.1 fun c => hr.2.trans (distToBaseField_le_norm_sub a c)
  refine ⟨(fun r => pointAtRadius a hN y r) '' Set.Icc 0 (distToBaseField (C := C) a), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hI r hr
  · exact ⟨distToBaseField (C := C) a, ⟨distToBaseField_nonneg a, le_rfl⟩, pointAtRadius_distToBaseField_eq hy hx₀⟩
  · exact ⟨0, ⟨le_rfl, distToBaseField_nonneg a⟩, pointAtRadius_zero hy⟩
  · exact isPreconnected_Icc.image _ continuous_pointAtRadius.continuousOn

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
