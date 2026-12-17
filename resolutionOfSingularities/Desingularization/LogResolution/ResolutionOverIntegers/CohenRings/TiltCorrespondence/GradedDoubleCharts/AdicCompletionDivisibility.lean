import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
universe u

variable {R : Type u} [CommRing R]

theorem isSMulRegular_adicCompletion_algebraMap [IsNoetherianRing R] [IsDomain R] {π : R} (h : π ≠ 0) :
    IsSMulRegular (AdicCompletion (Ideal.span {π}) R) (algebraMap R (AdicCompletion (Ideal.span {π}) R) π) :=
  FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (fun _ _ hab => mul_left_cancel₀ h hab)

theorem exists_sub_algebraMap_eq_pow_mul_adicCompletion (π : R) (m : ℕ) (z : AdicCompletion (Ideal.span {π}) R) :
    ∃ (r : R) (y : AdicCompletion (Ideal.span {π}) R), z - algebraMap R _ r = algebraMap R _ π ^ m * y := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {π}) R m z)
  have h2 := FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (Ideal.span {π}) (Submodule.fg_span_singleton π) z r hr.symm
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h2
  obtain ⟨y, hy⟩ := h2
  exact ⟨r, y, by rw [← hy, mul_comm]⟩

theorem exists_eq_pow_mul_of_eq_pow_mul_adicCompletion (π : R) (m : ℕ) (r : R) (y : AdicCompletion (Ideal.span {π}) R)
    (h : algebraMap R _ r = algebraMap R _ π ^ m * y) : ∃ z : R, r = π ^ m * z := by
  have h1 := FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow (Ideal.span {π}) (Submodule.fg_span_singleton π) (n := m) (algebraMap R _ r) (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
  obtain ⟨z, hz⟩ := h1
  exact ⟨z, by rw [mul_comm, hz]; rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
