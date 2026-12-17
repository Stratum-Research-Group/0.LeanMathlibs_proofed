import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PointOfRadius
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] {a : N} {hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q}
  {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointOfRadius_mem [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ specPair C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) : rationalPoint a hN x r ∈ specPair C N N' := by
  obtain ⟨hv, -⟩ := isSeminorm_of_mem hx
  have q1 := fun z : N ⊗[C] N' => rationalRadius_ne a hN z
  refine ⟨fun z w => ?_, fun z w => ?_, fun n b => ?_⟩
  · rw [pointOfRadius_repr ha hx hr hρ (z * w) (residueQuotient a hN z * residueQuotient a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w)) (residueFieldMap a hN z * residueFieldMap a hN w) (by
        rw [Polynomial.map_mul, map_mul, map_mul, ← radius_spec a hN z, ← radius_spec a hN w]; ring),
      diskNorm_mul hv hr, map_mul, norm_mul, rationalPoint, rationalPoint]
    ring
  · have hA := norm_pos_iff.mpr (q1 z)
    have hB := norm_pos_iff.mpr (q1 w)
    rw [pointOfRadius_repr ha hx hr hρ (z + w) (residueQuotient a hN z * residueQuotient a hN w)
        (by rw [map_mul]; exact mul_ne_zero (q1 z) (q1 w))
        (residueFieldMap a hN z * (residueQuotient a hN w).map (algebraMap C N') +
          residueFieldMap a hN w * (residueQuotient a hN z).map (algebraMap C N')) (by
        rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← radius_spec a hN z,
          ← radius_spec a hN w]; ring), rationalPoint, rationalPoint, map_mul, norm_mul]
    have h1 := diskNorm_add_le (ι := inclusion (C := C) (N' := N') a) hv hr
      (residueFieldMap a hN z * (residueQuotient a hN w).map (algebraMap C N'))
      (residueFieldMap a hN w * (residueQuotient a hN z).map (algebraMap C N'))
    rw [diskNorm_mul hv hr, diskNorm_mul hv hr, diskNorm_map a hx hr hρ, diskNorm_map a hx hr hρ] at h1
    rw [div_le_iff₀ (mul_pos hA hB)]
    refine h1.trans (le_of_eq ?_)
    rw [max_mul_of_nonneg _ _ (mul_pos hA hB).le]
    congr 1 <;> field_simp
  · obtain ⟨P, Q, hQ, rfl⟩ := exists_fraction_repr a hN n
    rw [pointOfRadius_repr ha hx hr hρ _ Q hQ (P.map (algebraMap C N') * Polynomial.C b) (by
        rw [map_mul, embedding_map, embedding_map, embedding_C, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]; simp),
      diskNorm_mul hv hr, diskNorm_map a hx hr hρ, diskNorm_C hv hr, eval_embedding_C a hx, norm_div]
    ring

theorem isConnected_base [IsAlgClosed C] (ha : Transcendental C a)
    (hN' : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (hne : (specPair C N N').Nonempty) :
    _root_.IsConnected (specPair C N N') := by
  obtain ⟨x₀, hx₀⟩ := hne
  set hN := hN'
  refine ⟨⟨x₀, hx₀⟩, isPreconnected_of_forall (rationalPoint a hN x₀ (restrictionMap (C := C) a)) fun y hy => ?_⟩
  have hI : ∀ r ∈ Set.Icc 0 (restrictionMap (C := C) a), rationalPoint a hN y r ∈ specPair C N N' := fun r hr =>
    pointOfRadius_mem ha hy hr.1 fun c => hr.2.trans (radius_le a c)
  refine ⟨(fun r => rationalPoint a hN y r) '' Set.Icc 0 (restrictionMap (C := C) a), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hI r hr
  · exact ⟨restrictionMap (C := C) a, ⟨radius_nonneg a, le_rfl⟩, pointOfRadius_radius hy hx₀⟩
  · exact ⟨0, ⟨le_rfl, radius_nonneg a⟩, pointOfRadius_zero hy⟩
  · exact isPreconnected_Icc.image _ continuous_pointOfRadius.continuousOn

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
