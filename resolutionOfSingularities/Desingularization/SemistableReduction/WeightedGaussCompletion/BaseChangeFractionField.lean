import Desingularization.SemistableReduction.WeightedGaussCompletion.TensorEmbedding

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

theorem eq_sum_support_repr_tmul {A : Type u} [CommRing A] [Algebra κ A] {ι : Type u} (b : Module.Basis ι κ A)
    (z : M ⊗[κ] A) : z = ∑ j : ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr z).support, (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr z j ⊗ₜ[κ] b j := by
  classical
  conv_lhs => rw [← (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']

variable {A A' : Type u} [Field A] [Algebra κ A] [Field A'] [Algebra κ A']
  [IsDomain (M ⊗[κ] A)] [IsDomain (M ⊗[κ] A')] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M) (σ : A →ₐ[κ] A')

noncomputable def baseChangeMap : M ⊗[κ] A →ₐ[M] M ⊗[κ] A' := Algebra.TensorProduct.map (AlgHom.id M M) σ

theorem baseChangeMap_tmul (m : M) (a : A) : baseChangeMap σ (m ⊗ₜ[κ] a) = m ⊗ₜ[κ] σ a := by
  simp [baseChangeMap, Algebra.TensorProduct.map_tmul]

include hR in
theorem basisNorm_baseChangeMap (z : M ⊗[κ] A) : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A') (baseChangeMap σ z) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A) z := by
  classical
  set b := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A
  set c := (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr z
  have hz := eq_sum_support_repr_tmul (M := M) b z
  have hz' : baseChangeMap σ z = ∑ j : c.support, c j ⊗ₜ[κ] σ (b j) := by
    conv_lhs => rw [hz]
    rw [map_sum]; simp only [baseChangeMap_tmul]; rfl
  have hind : LinearIndependent κ (fun j : c.support => σ (b j)) :=
    (b.linearIndependent.comp _ Subtype.val_injective).map' σ.toLinearMap
      (LinearMap.ker_eq_bot.mpr σ.toRingHom.injective)
  refine le_antisymm ?_ ?_
  · rw [hz']
    exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_sum_le _ _ _ _ fun j _ => (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_tmul_le _ hR.triv _ _).trans (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.nnnorm_le_supNorm c j)
  · refine Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.supNorm_le fun i => ?_
    by_cases hi : i ∈ c.support
    · rw [hz']
      exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.nnnorm_le_gaussNorm_sum_tmul _ hR.triv hR.res (fun j : c.support => σ (b j)) hind (fun j => c j) ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.mp hi, nnnorm_zero]; exact zero_le

include hR in
theorem baseChangeMap_injective : Function.Injective (baseChangeMap (M := M) σ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have := basisNorm_baseChangeMap hR σ z
  rw [hz, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_zero] at this
  exact (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_eq_zero _).mp this.symm

noncomputable def fractionFieldMap : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A' hR :=
  (WithAbs.equiv (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussAbsoluteValue A' hR)).symm.toRingHom.comp
    ((IsFractionRing.lift (K := FractionRing (M ⊗[κ] A))
      (g := (algebraMap (M ⊗[κ] A') (FractionRing (M ⊗[κ] A'))).comp (baseChangeMap σ).toRingHom)
      ((IsFractionRing.injective _ _).comp (baseChangeMap_injective hR σ))).comp
      (WithAbs.equiv (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussAbsoluteValue A hR)).toRingHom)

theorem fractionFieldMap_tensorEmbedding (z : M ⊗[κ] A) : fractionFieldMap hR σ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR z) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (baseChangeMap σ z) := by
  simp only [fractionFieldMap, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem fractionFieldMap_leftEmbedding (m : M) : fractionFieldMap hR σ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR m) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR m := by
  show fractionFieldMap hR σ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (m ⊗ₜ[κ] 1)) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (m ⊗ₜ[κ] 1)
  rw [fractionFieldMap_tensorEmbedding, baseChangeMap_tmul, map_one]

theorem fractionFieldMap_rightEmbedding (a : A) : fractionFieldMap hR σ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR a) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (σ a) := by
  show fractionFieldMap hR σ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (1 ⊗ₜ[κ] a)) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (1 ⊗ₜ[κ] σ a)
  rw [fractionFieldMap_tensorEmbedding, baseChangeMap_tmul]

theorem norm_fractionFieldMap (y : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) : ‖fractionFieldMap hR σ y‖ = ‖y‖ := by
  obtain ⟨n, d, hd, h⟩ := exists_mul_tensorEmbedding_eq_tensorEmbedding hR y
  have h' := congrArg (fractionFieldMap hR σ) h
  rw [map_mul, fractionFieldMap_tensorEmbedding, fractionFieldMap_tensorEmbedding] at h'
  have e1 := congrArg norm h
  have e2 := congrArg norm h'
  rw [norm_mul, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField] at e1 e2
  rw [basisNorm_baseChangeMap hR σ, basisNorm_baseChangeMap hR σ] at e2
  have hgd : (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A) d : ℝ) ≠ 0 := by
    rw [NNReal.coe_ne_zero, Ne, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_eq_zero]; exact hd
  exact mul_right_cancel₀ hgd (e2.trans e1.symm)

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
