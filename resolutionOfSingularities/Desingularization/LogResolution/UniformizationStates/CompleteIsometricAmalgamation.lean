import Desingularization.LogResolution.UniformizationStates.UltrametricNormOfValuation
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation

theorem exists_isometric_amalgamation_of_completeSpace {R A B : Type u} [NormedField R] [CompleteSpace R] [NormedField A]
    [NormedField B] [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A] [Algebra R B]
    (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖) (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (fA : A →+* K) (fB : B →+* K),
      (∀ x, ‖fA x‖ = ‖x‖) ∧ (∀ x, ‖fB x‖ = ‖x‖) ∧
        fA.comp (algebraMap R A) = fB.comp (algebraMap R B) := by
  have hν : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm (Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm (R := R) (A := A) (B := B)) Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm :=
    ⟨Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_nonneg, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_zero, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_neg, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_add_le_max, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_mul_le, Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_one hA hB,
      fun _ => le_rfl⟩
  obtain ⟨μ, hμ, hm⟩ := Desingularization.NonarchimedeanAnalysis.Amalgamation.exists_multiplicative_isBoundedUltrametricSeminorm _ hν
  obtain ⟨K, _, _, φ, hφ⟩ := exists_ultrametric_normedField_of_valuation (valuationOfMultiplicative hμ hm)
  have hunit : ∀ (u u' : A ⊗[R] B) (r : ℝ), 0 < r → u * u' = 1 → μ u ≤ r → μ u' ≤ r⁻¹ →
      μ u = r := by
    intro u u' r hr h1 hu hu'
    refine le_antisymm hu ?_
    have := hm u u'
    rw [h1, hμ.one] at this
    have h0 : 0 ≤ μ u := hμ.nonneg u
    calc r = r * 1 := (mul_one r).symm
      _ = r * (μ u * μ u') := by rw [this]
      _ ≤ r * (μ u * r⁻¹) := by gcongr
      _ = μ u := by field_simp
  have hleft : ∀ a : A, μ (a ⊗ₜ[R] (1 : B)) = ‖a‖ := by
    intro a
    by_cases ha : a = 0
    · rw [ha, TensorProduct.zero_tmul, hμ.zero, norm_zero]
    refine hunit _ (a⁻¹ ⊗ₜ[R] (1 : B)) _ (norm_pos_iff.2 ha) ?_ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ha, mul_one,
        Algebra.TensorProduct.one_def]
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, mul_one]))
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, mul_one, norm_inv]))
  have hright : ∀ b : B, μ ((1 : A) ⊗ₜ[R] b) = ‖b‖ := by
    intro b
    by_cases hb : b = 0
    · rw [hb, TensorProduct.tmul_zero, hμ.zero, norm_zero]
    refine hunit _ ((1 : A) ⊗ₜ[R] b⁻¹) _ (norm_pos_iff.2 hb) ?_ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hb, mul_one,
        Algebra.TensorProduct.one_def]
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, one_mul]))
    · exact (hμ.le _).trans ((Desingularization.NonarchimedeanAnalysis.Amalgamation.tensorSeminorm_tmul_le _ _).trans (by rw [norm_one, one_mul, norm_inv]))
  refine ⟨K, inferInstance, inferInstance, φ.comp Algebra.TensorProduct.includeLeftRingHom,
    φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom, fun a => ?_,
    fun b => ?_, ?_⟩
  · rw [RingHom.comp_apply, hφ, valuationOfMultiplicative_apply, Algebra.TensorProduct.includeLeftRingHom_apply, hleft]
  · rw [RingHom.comp_apply, hφ, valuationOfMultiplicative_apply]
    change μ ((1 : A) ⊗ₜ[R] b) = ‖b‖
    exact hright b
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    change φ (algebraMap R A c ⊗ₜ[R] (1 : B)) = φ ((1 : A) ⊗ₜ[R] algebraMap R B c)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Desingularization.LogResolution.AlgClosedValuedFields.IsometricAmalgamation
