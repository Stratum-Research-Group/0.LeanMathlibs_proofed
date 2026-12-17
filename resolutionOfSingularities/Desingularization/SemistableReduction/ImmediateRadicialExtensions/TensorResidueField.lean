import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectednessCriterion
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_baseChange_eq_tmul_one (c : C₁) : algebraMap C₁ (C₁ ⊗[C] N') c = c ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.algebraMap_apply]; rfl

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_tmul_one_eq_one_tmul_algebraMap (c : C) : (algebraMap C C₁ c ⊗ₜ[C] (1 : N')) = (1 : C₁) ⊗ₜ algebraMap C N' c := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

include hx in
omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem apply_algebraMap_eq_norm (c : C₁) : x (algebraMap C₁ (C₁ ⊗[C] N') c) = ‖c‖ := by
  rw [algebraMap_baseChange_eq_tmul_one, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one]

noncomputable def tensorToTensorResidueField : E ⊗[C] N' →+* E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) :=
  tensorLiftRingHom Algebra.TensorProduct.includeLeftRingHom
    ((Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
      ((toFractionRingQuotient (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)).comp
        (Algebra.TensorProduct.includeRight : N' →ₐ[C] C₁ ⊗[C] N').toRingHom)) (by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C C₁ E c, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', algebraMap_fractionRing_quotient, algebraMap_baseChange_eq_tmul_one, algebraMap_tmul_one_eq_one_tmul_algebraMap])

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorToTensorResidueField_tmul (e : E) (n : N') :
    tensorToTensorResidueField (E := E) hx (e ⊗ₜ n) = e ⊗ₜ toFractionRingQuotient (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx) ((1 : C₁) ⊗ₜ n) := by
  simp [tensorToTensorResidueField, tensorLiftRingHom_tmul]

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorToTensorResidueField_tensorMapLeft (t : C₁ ⊗[C] N') :
    tensorToTensorResidueField (E := E) hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t) =
      (1 : E) ⊗ₜ toFractionRingQuotient (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx) t := by
  have e : (tensorToTensorResidueField (E := E) hx).comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom =
      (Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
        (toFractionRingQuotient (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) := by
    refine tensorProduct_ringHom_ext fun c n => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorMapLeft,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
      tensorToTensorResidueField_tmul, Algebra.TensorProduct.includeRight_apply]
    have h1 : (c ⊗ₜ[C] n : C₁ ⊗[C] N') = algebraMap C₁ (C₁ ⊗[C] N') c * ((1 : C₁) ⊗ₜ n) := by
      rw [algebraMap_baseChange_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul, ← algebraMap_fractionRing_quotient, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  exact RingHom.congr_fun e t

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem comp_tensorToTensorResidueField_mem_and_tensorMapLeft_eq {z : E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) → ℝ}
    (hz : z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)))) :
    (fun t => z (tensorToTensorResidueField hx t)) ∈ tensorSpectrum C E N' ∧
      (fun t => z (tensorToTensorResidueField hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t))) = x := by
  refine ⟨⟨fun a b => by simp [map_mul_of_mem_tensorSpectrum hz], fun a b => by simp only [map_add]; exact map_add_le_of_mem_tensorSpectrum hz _ _,
    fun e n => ?_⟩, ?_⟩
  · simp only [tensorToTensorResidueField_tmul, apply_tmul_of_mem_tensorSpectrum hz, norm_toFractionRingQuotient, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]
  · funext t
    simp only [tensorToTensorResidueField_tensorMapLeft, apply_tmul_of_mem_tensorSpectrum hz, norm_toFractionRingQuotient, norm_one, one_mul]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
