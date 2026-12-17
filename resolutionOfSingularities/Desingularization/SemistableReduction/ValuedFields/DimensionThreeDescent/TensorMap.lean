import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiniteResidueField
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

theorem sum_support_eq {A : Type u} [CommRing A] [Algebra κ A] {ι : Type u} (b : Module.Basis ι κ A)
    (z : M ⊗[κ] A) : z = ∑ j : ((totalBound b).repr z).support, (totalBound b).repr z j ⊗ₜ[κ] b j := by
  classical
  conv_lhs => rw [← (totalBound b).linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [totalBound, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']

variable {A A' : Type u} [Field A] [Algebra κ A] [Field A'] [Algebra κ A']
  [IsDomain (M ⊗[κ] A)] [IsDomain (M ⊗[κ] A')] (hR : ResidueData κ M) (σ : A →ₐ[κ] A')

noncomputable def traceMap : M ⊗[κ] A →ₐ[M] M ⊗[κ] A' := Algebra.TensorProduct.map (AlgHom.id M M) σ

theorem tensorMap_tmul (m : M) (a : A) : traceMap σ (m ⊗ₜ[κ] a) = m ⊗ₜ[κ] σ a := by
  simp [traceMap, Algebra.TensorProduct.map_tmul]

include hR in
theorem tensorNorm_map (z : M ⊗[κ] A) : denominatorNorm (algebraicBound κ A') (traceMap σ z) = denominatorNorm (algebraicBound κ A) z := by
  classical
  set b := algebraicBound κ A
  set c := (totalBound b).repr z
  have hz := sum_support_eq (M := M) b z
  have hz' : traceMap σ z = ∑ j : c.support, c j ⊗ₜ[κ] σ (b j) := by
    conv_lhs => rw [hz]
    rw [map_sum]; simp only [tensorMap_tmul]; rfl
  have hind : LinearIndependent κ (fun j : c.support => σ (b j)) :=
    (b.linearIndependent.comp _ Subtype.val_injective).map' σ.toLinearMap
      (LinearMap.ker_eq_bot.mpr σ.toRingHom.injective)
  refine le_antisymm ?_ ?_
  · rw [hz']
    exact tensorNorm_sum_le _ _ _ _ fun j _ => (tensorNorm_tmul _ hR.triv _ _).trans (le_coeffBound c j)
  · refine coeffBound_le fun i => ?_
    by_cases hi : i ∈ c.support
    · rw [hz']
      exact tensorNorm_of_linearIndependent _ hR.triv hR.res (fun j : c.support => σ (b j)) hind (fun j => c j) ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.mp hi, nnnorm_zero]; exact zero_le

include hR in
theorem tensorMap_injective : Function.Injective (traceMap (M := M) σ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have := tensorNorm_map hR σ z
  rw [hz, tensorNorm_zero] at this
  exact (tensorNorm_eq_zero _).mp this.symm

noncomputable def embedding : galoisField A hR →+* galoisField A' hR :=
  (WithAbs.equiv (denominatorAbsValue A' hR)).symm.toRingHom.comp
    ((IsFractionRing.lift (K := FractionRing (M ⊗[κ] A))
      (g := (algebraMap (M ⊗[κ] A') (FractionRing (M ⊗[κ] A'))).comp (traceMap σ).toRingHom)
      ((IsFractionRing.injective _ _).comp (tensorMap_injective hR σ))).comp
      (WithAbs.equiv (denominatorAbsValue A hR)).toRingHom)

theorem inclusion_comp_tensorEmbedding (z : M ⊗[κ] A) : embedding hR σ (tensorInclusion hR z) = tensorInclusion hR (traceMap σ z) := by
  simp only [embedding, tensorInclusion, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem inclusion_comp_matrixEmbedding (m : M) : embedding hR σ (moduleInclusion hR m) = moduleInclusion hR m := by
  show embedding hR σ (tensorInclusion hR (m ⊗ₜ[κ] 1)) = tensorInclusion hR (m ⊗ₜ[κ] 1)
  rw [inclusion_comp_tensorEmbedding, tensorMap_tmul, map_one]

theorem inclusion_comp_baseEmbedding (a : A) : embedding hR σ (algebraInclusion hR a) = algebraInclusion hR (σ a) := by
  show embedding hR σ (tensorInclusion hR (1 ⊗ₜ[κ] a)) = tensorInclusion hR (1 ⊗ₜ[κ] σ a)
  rw [inclusion_comp_tensorEmbedding, tensorMap_tmul]

theorem norm_inclusion (y : galoisField A hR) : ‖embedding hR σ y‖ = ‖y‖ := by
  obtain ⟨n, d, hd, h⟩ := isFractionRing_finiteField hR y
  have h' := congrArg (embedding hR σ) h
  rw [map_mul, inclusion_comp_tensorEmbedding, inclusion_comp_tensorEmbedding] at h'
  have e1 := congrArg norm h
  have e2 := congrArg norm h'
  rw [norm_mul, norm_tensorEmbedding, norm_tensorEmbedding] at e1 e2
  rw [tensorNorm_map hR σ, tensorNorm_map hR σ] at e2
  have hgd : (denominatorNorm (algebraicBound κ A) d : ℝ) ≠ 0 := by
    rw [NNReal.coe_ne_zero, Ne, tensorNorm_eq_zero]; exact hd
  exact mul_right_cancel₀ hgd (e2.trans e1.symm)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
