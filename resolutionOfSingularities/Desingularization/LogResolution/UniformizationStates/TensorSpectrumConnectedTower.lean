import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.UniformizationStates.TensorBaseChangeResidueField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem exists_eq_comp_tensorBaseChangeResidueField {y : E ⊗[C] N' → ℝ} (hy : y ∈ tensorSpectrum C E N')
    (hyx : (fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) = x) :
    ∃ z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))),
      (fun t => z (tensorBaseChangeResidueField hx t)) = y := by
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  have hy' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hy
  let φ := (toResidueField hy').comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom
  have hφ : ∀ t, ‖φ t‖ = x t := by
    intro t
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_toResidueField]
    exact congrFun hyx t
  let φb : (C₁ ⊗[C] N') ⧸ kerIdeal x hx' →+* FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [RingHom.injective_iff_map_eq_zero (φb)]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →+*
      FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (toResidueField hx' t) = φ t := by
    intro t
    simp only [θ, toResidueField, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb,
      Ideal.Quotient.lift_mk]
  have hθ : ∀ q, ‖θ q‖ = ‖q‖ := by
    intro q
    obtain ⟨a, b, -, rfl⟩ := exists_eq_toResidueField_div hx' q
    rw [map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_toResidueField, norm_toResidueField]
  have hΛ : ((toResidueField hy').comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap C₁ E) =
      θ.comp (algebraMap C₁ (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)))) := by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_fractionRing_quotient_kerIdeal, hθι]
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMap_tensorProduct_eq_tmul_one,
      tensorMapLeft, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq]
  let Λ := tensorProductLift ((toResidueField hy').comp Algebra.TensorProduct.includeLeftRingHom) θ hΛ
  refine ⟨fun s => ‖Λ s‖, mem_tensorSpectrum_of_ringHom Λ fun e h => ?_, ?_⟩
  · simp only [Λ, tensorProductLift_tmul, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      norm_mul, norm_toResidueField, hθ, apply_tmul_of_mem_tensorSpectrum hy, norm_one, mul_one]
  · have e : Λ.comp (tensorBaseChangeResidueField hx) = toResidueField hy' := by
      refine tensorProduct_ringHom_ext fun e n => ?_
      simp only [RingHom.comp_apply, tensorBaseChangeResidueField_tmul, Λ, tensorProductLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, hθι, φ, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, tensorMapLeft, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    simp only [← RingHom.comp_apply, e, norm_toResidueField]

omit [IsUltrametricDist C₁] in
theorem fiber_eq_image_tensorBaseChangeResidueField : tensorSpectrum C E N' ∩
    (fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) ⁻¹' {x} =
    (fun z : E ⊗[C₁] (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) → ℝ =>
      fun t => z (tensorBaseChangeResidueField hx t)) ''
      tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) := by
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := exists_eq_comp_tensorBaseChangeResidueField hx hy hyx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(comp_tensorBaseChangeResidueField_mem hx hz).1, (comp_tensorBaseChangeResidueField_mem hx hz).2⟩

end

theorem tensorSpectrumConnected_trans {C C₁ E : Type u} [NormedField C] [NormedField C₁] [NormedField E]
    [IsUltrametricDist C₁] [IsUltrametricDist E]
    [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
    (h1 : TensorSpectrumConnected C C₁) (h2 : TensorSpectrumConnected C₁ E) : TensorSpectrumConnected C E := by
  intro N' _ _ _
  let f := fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)
  have hf : Continuous f := continuous_pi fun t => continuous_apply _
  have hfib : ∀ x ∈ tensorSpectrum C C₁ N', IsConnected (tensorSpectrum C E N' ∩ f ⁻¹' {x}) := by
    intro x hx
    let _ := normedAlgebraResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) (apply_algebraMap_eq_norm hx)
    have : IsUltrametricDist (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) :=
      instIsUltrametricDistFractionField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)
    rw [fiber_eq_image_tensorBaseChangeResidueField hx]
    exact (h2 _).image _ (continuous_pi fun t => continuous_apply _).continuousOn
  refine isConnected_of_isPreconnected_fibers hf isCompact_tensorSpectrum ?_ (h1 N') fun x hx => (hfib x hx).isPreconnected
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact comp_tensorMapLeft_mem_tensorSpectrum _ (fun a => by simp [norm_algebraMap']) hy
  · intro hx
    obtain ⟨y, hy, hy2⟩ := (hfib x hx).nonempty
    exact ⟨y, hy, hy2⟩

end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
