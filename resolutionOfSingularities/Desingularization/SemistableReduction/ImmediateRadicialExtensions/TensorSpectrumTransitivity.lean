import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorResidueField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem exists_mem_tensorSpectrum_comp_eq {y : E ⊗[C] N' → ℝ} (hy : y ∈ tensorSpectrum C E N')
    (hyx : (fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) = x) :
    ∃ z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))),
      (fun t => z (tensorToTensorResidueField hx t)) = y := by
  have hx' := isMultiplicativeSeminorm_of_mem_tensorSpectrum hx
  have hy' := isMultiplicativeSeminorm_of_mem_tensorSpectrum hy
  let φ := (toFractionRingQuotient hy').comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom
  have hφ : ∀ t, ‖φ t‖ = x t := by
    intro t
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_toFractionRingQuotient]
    exact congrFun hyx t
  let φb : (C₁ ⊗[C] N') ⧸ kerIdeal x hx' →+* FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)) →+*
      FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (toFractionRingQuotient hx' t) = φ t := by
    intro t
    simp only [θ, toFractionRingQuotient, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb,
      Ideal.Quotient.lift_mk]
  have hθ : ∀ q, ‖θ q‖ = ‖q‖ := by
    intro q
    obtain ⟨a, b, -, rfl⟩ := exists_eq_toFractionRingQuotient_div hx' q
    rw [map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_toFractionRingQuotient, norm_toFractionRingQuotient]
  have hΛ : ((toFractionRingQuotient hy').comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap C₁ E) =
      θ.comp (algebraMap C₁ (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)))) := by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_fractionRing_quotient, hθι]
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMap_baseChange_eq_tmul_one,
      tensorMapLeft, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq]
  let Λ := tensorLiftRingHom ((toFractionRingQuotient hy').comp Algebra.TensorProduct.includeLeftRingHom) θ hΛ
  refine ⟨fun s => ‖Λ s‖, norm_comp_mem_tensorSpectrum Λ fun e h => ?_, ?_⟩
  · simp only [Λ, tensorLiftRingHom_tmul, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      norm_mul, norm_toFractionRingQuotient, hθ, apply_tmul_of_mem_tensorSpectrum hy, norm_one, mul_one]
  · have e : Λ.comp (tensorToTensorResidueField hx) = toFractionRingQuotient hy' := by
      refine tensorProduct_ringHom_ext fun e n => ?_
      simp only [RingHom.comp_apply, tensorToTensorResidueField_tmul, Λ, tensorLiftRingHom_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, hθι, φ, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, tensorMapLeft, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    simp only [← RingHom.comp_apply, e, norm_toFractionRingQuotient]

omit [IsUltrametricDist C₁] in
theorem tensorSpectrum_inter_preimage_eq_image : tensorSpectrum C E N' ∩
    (fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) ⁻¹' {x} =
    (fun z : E ⊗[C₁] (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))) → ℝ =>
      fun t => z (tensorToTensorResidueField hx t)) ''
      tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))) := by
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := exists_mem_tensorSpectrum_comp_eq hx hy hyx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(comp_tensorToTensorResidueField_mem_and_tensorMapLeft_eq hx hz).1, (comp_tensorToTensorResidueField_mem_and_tensorMapLeft_eq hx hz).2⟩

end

theorem isConnectedTensorSpectrum_trans {C C₁ E : Type u} [NormedField C] [NormedField C₁] [NormedField E]
    [IsUltrametricDist C₁] [IsUltrametricDist E]
    [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
    (h1 : IsConnectedTensorSpectrum C C₁) (h2 : IsConnectedTensorSpectrum C₁ E) : IsConnectedTensorSpectrum C E := by
  intro N' _ _ _
  let f := fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)
  have hf : Continuous f := continuous_pi fun t => continuous_apply _
  have hfib : ∀ x ∈ tensorSpectrum C C₁ N', IsConnected (tensorSpectrum C E N' ∩ f ⁻¹' {x}) := by
    intro x hx
    let _ := normedAlgebraFractionRingQuotient (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx) (apply_algebraMap_eq_norm hx)
    have : IsUltrametricDist (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx))) :=
      instIsUltrametricDistFractionRing (isMultiplicativeSeminorm_of_mem_tensorSpectrum hx)
    rw [tensorSpectrum_inter_preimage_eq_image hx]
    exact (h2 _).image _ (continuous_pi fun t => continuous_apply _).continuousOn
  refine isConnected_of_isCompact_of_isPreconnected_inter_preimage hf isCompact_tensorSpectrum ?_ (h1 N') fun x hx => (hfib x hx).isPreconnected
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact comp_tensorMapLeft_mem_tensorSpectrum _ (fun a => by simp [norm_algebraMap']) hy
  · intro hx
    obtain ⟨y, hy, hy2⟩ := (hfib x hx).nonempty
    exact ⟨y, hy, hy2⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
