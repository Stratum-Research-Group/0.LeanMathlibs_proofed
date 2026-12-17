import Desingularization.LogResolution.UniformizationStates.ConnectedFibers
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_tensorProduct_eq_tmul_one (c : C₁) : algebraMap C₁ (C₁ ⊗[C] N') c = c ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.algebraMap_apply]; rfl

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_tmul_one_eq_one_tmul_algebraMap (c : C) : (algebraMap C C₁ c ⊗ₜ[C] (1 : N')) = (1 : C₁) ⊗ₜ algebraMap C N' c := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

include hx in
omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem apply_algebraMap_eq_norm (c : C₁) : x (algebraMap C₁ (C₁ ⊗[C] N') c) = ‖c‖ := by
  rw [algebraMap_tensorProduct_eq_tmul_one, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one]

noncomputable def tensorBaseChangeResidueField : E ⊗[C] N' →+* E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) :=
  tensorProductLift Algebra.TensorProduct.includeLeftRingHom
    ((Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
      ((toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)).comp
        (Algebra.TensorProduct.includeRight : N' →ₐ[C] C₁ ⊗[C] N').toRingHom)) (by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C C₁ E c, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', algebraMap_fractionRing_quotient_kerIdeal, algebraMap_tensorProduct_eq_tmul_one, algebraMap_tmul_one_eq_one_tmul_algebraMap])

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorBaseChangeResidueField_tmul (e : E) (n : N') :
    tensorBaseChangeResidueField (E := E) hx (e ⊗ₜ n) = e ⊗ₜ toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) ((1 : C₁) ⊗ₜ n) := by
  simp [tensorBaseChangeResidueField, tensorProductLift_tmul]

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorBaseChangeResidueField_tensorMapLeft (t : C₁ ⊗[C] N') :
    tensorBaseChangeResidueField (E := E) hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t) =
      (1 : E) ⊗ₜ toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) t := by
  have e : (tensorBaseChangeResidueField (E := E) hx).comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom =
      (Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
        (toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) := by
    refine tensorProduct_ringHom_ext fun c n => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorMapLeft,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
      tensorBaseChangeResidueField_tmul, Algebra.TensorProduct.includeRight_apply]
    have h1 : (c ⊗ₜ[C] n : C₁ ⊗[C] N') = algebraMap C₁ (C₁ ⊗[C] N') c * ((1 : C₁) ⊗ₜ n) := by
      rw [algebraMap_tensorProduct_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul, ← algebraMap_fractionRing_quotient_kerIdeal, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  exact RingHom.congr_fun e t

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem comp_tensorBaseChangeResidueField_mem {z : E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) → ℝ}
    (hz : z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)))) :
    (fun t => z (tensorBaseChangeResidueField hx t)) ∈ tensorSpectrum C E N' ∧
      (fun t => z (tensorBaseChangeResidueField hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t))) = x := by
  refine ⟨⟨fun a b => by simp [apply_mul_of_mem_tensorSpectrum hz], fun a b => by simp only [map_add]; exact apply_add_le_max_of_mem_tensorSpectrum hz _ _,
    fun e n => ?_⟩, ?_⟩
  · simp only [tensorBaseChangeResidueField_tmul, apply_tmul_of_mem_tensorSpectrum hz, norm_toResidueField, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]
  · funext t
    simp only [tensorBaseChangeResidueField_tensorMapLeft, apply_tmul_of_mem_tensorSpectrum hz, norm_toResidueField, norm_one, one_mul]

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
