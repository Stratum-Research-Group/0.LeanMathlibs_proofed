import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormedAlgebraHoms
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_left (c : C₁) : algebraMap C₁ (C₁ ⊗[C] N') c = c ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.algebraMap_apply]; rfl

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_left_apply (c : C) : (algebraMap C C₁ c ⊗ₜ[C] (1 : N')) = (1 : C₁) ⊗ₜ algebraMap C N' c := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ specPair C C₁ N')

include hx in
omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem isClosed_fiber (c : C₁) : x (algebraMap C₁ (C₁ ⊗[C] N') c) = ‖c‖ := by
  rw [algebraMap_left, spectralNorm_tmul hx, norm_one, mul_one]

noncomputable def residueFieldAt : E ⊗[C] N' →+* E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)) :=
  liftRingHom Algebra.TensorProduct.includeLeftRingHom
    ((Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))).toRingHom.comp
      ((pointInclusion (isPoint_of_mem hx)).comp
        (Algebra.TensorProduct.includeRight : N' →ₐ[C] C₁ ⊗[C] N').toRingHom)) (by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C C₁ E c, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', algebraMap_fieldHom, algebraMap_left, algebraMap_left_apply])

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem residueMap_tmul (e : E) (n : N') :
    residueFieldAt (E := E) hx (e ⊗ₜ n) = e ⊗ₜ pointInclusion (isPoint_of_mem hx) ((1 : C₁) ⊗ₜ n) := by
  simp [residueFieldAt, liftRingHom_tmul]

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem residueMap_restrict (t : C₁ ⊗[C] N') :
    residueFieldAt (E := E) hx (restrictionLinear (IsScalarTower.toAlgHom C C₁ E) t) =
      (1 : E) ⊗ₜ pointInclusion (isPoint_of_mem hx) t := by
  have e : (residueFieldAt (E := E) hx).comp (restrictionLinear (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom =
      (Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))).toRingHom.comp
        (pointInclusion (isPoint_of_mem hx)) := by
    refine ringHom_ext_tensorProduct fun c n => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, restrictionLinear,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
      residueMap_tmul, Algebra.TensorProduct.includeRight_apply]
    have h1 : (c ⊗ₜ[C] n : C₁ ⊗[C] N') = algebraMap C₁ (C₁ ⊗[C] N') c * ((1 : C₁) ⊗ₜ n) := by
      rw [algebraMap_left, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul, ← algebraMap_fieldHom, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  exact RingHom.congr_fun e t

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem mem_fiber {z : E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)) → ℝ}
    (hz : z ∈ specPair C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)))) :
    (fun t => z (residueFieldAt hx t)) ∈ specPair C E N' ∧
      (fun t => z (residueFieldAt hx (restrictionLinear (IsScalarTower.toAlgHom C C₁ E) t))) = x := by
  refine ⟨⟨fun a b => by simp [spectralNorm_mul hz], fun a b => by simp only [map_add]; exact spectralNorm_add hz _ _,
    fun e n => ?_⟩, ?_⟩
  · simp only [residueMap_tmul, spectralNorm_tmul hz, norm_inclusion, spectralNorm_tmul hx, norm_one, one_mul]
  · funext t
    simp only [residueMap_restrict, spectralNorm_tmul hz, norm_inclusion, norm_one, one_mul]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
