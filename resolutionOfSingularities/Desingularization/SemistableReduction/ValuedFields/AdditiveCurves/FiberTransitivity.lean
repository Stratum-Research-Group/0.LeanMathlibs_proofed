import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiberResidueFields
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ specPair C C₁ N')

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem fiber_surjective {y : E ⊗[C] N' → ℝ} (hy : y ∈ specPair C E N')
    (hyx : (fun t => y (restrictionLinear (IsScalarTower.toAlgHom C C₁ E) t)) = x) :
    ∃ z ∈ specPair C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))),
      (fun t => z (residueFieldAt hx t)) = y := by
  have hx' := isPoint_of_mem hx
  have hy' := isPoint_of_mem hy
  let φ := (pointInclusion hy').comp (restrictionLinear (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom
  have hφ : ∀ t, ‖φ t‖ = x t := by
    intro t
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_inclusion]
    exact congrFun hyx t
  let φb : (C₁ ⊗[C] N') ⧸ kernelIdeal x hx' →+* FractionRing ((E ⊗[C] N') ⧸ kernelIdeal y hy') :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [RingHom.injective_iff_map_eq_zero φb]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kernelIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)) →+*
      FractionRing ((E ⊗[C] N') ⧸ kernelIdeal y hy') := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (pointInclusion hx' t) = φ t := by
    intro t
    simp only [θ, pointInclusion, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb,
      Ideal.Quotient.lift_mk]
  have hθ : ∀ q, ‖θ q‖ = ‖q‖ := by
    intro q
    obtain ⟨a, b, -, rfl⟩ := inclusion_surjective hx' q
    rw [map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_inclusion, norm_inclusion]
  have hΛ : ((pointInclusion hy').comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap C₁ E) =
      θ.comp (algebraMap C₁ (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx)))) := by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_fieldHom, hθι]
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMap_left,
      restrictionLinear, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq]
  let Λ := liftRingHom ((pointInclusion hy').comp Algebra.TensorProduct.includeLeftRingHom) θ hΛ
  refine ⟨fun s => ‖Λ s‖, mem_of_ringHom Λ fun e h => ?_, ?_⟩
  · simp only [Λ, liftRingHom_tmul, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      norm_mul, norm_inclusion, hθ, spectralNorm_tmul hy, norm_one, mul_one]
  · have e : Λ.comp (residueFieldAt hx) = pointInclusion hy' := by
      refine ringHom_ext_tensorProduct fun e n => ?_
      simp only [RingHom.comp_apply, residueMap_tmul, Λ, liftRingHom_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, hθι, φ, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, restrictionLinear, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    simp only [← RingHom.comp_apply, e, norm_inclusion]

omit [IsUltrametricDist C₁] in
theorem fiber_eq : specPair C E N' ∩
    (fun y : E ⊗[C] N' → ℝ => fun t => y (restrictionLinear (IsScalarTower.toAlgHom C C₁ E) t)) ⁻¹' {x} =
    (fun z : E ⊗[C₁] (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))) → ℝ =>
        fun t => z (residueFieldAt hx t)) ''
      specPair C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))) := by
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := fiber_surjective hx hy hyx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(mem_fiber hx hz).1, (mem_fiber hx hz).2⟩

end

theorem isConnectedAt_trans {C C₁ E : Type u} [NormedField C] [NormedField C₁] [NormedField E]
    [IsUltrametricDist C₁] [IsUltrametricDist E]
    [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
    (h1 : IsConnectedAt C C₁) (h2 : IsConnectedAt C₁ E) : IsConnectedAt C E := by
  intro N' _ _ _
  let f := fun y : E ⊗[C] N' → ℝ => fun t => y (restrictionLinear (IsScalarTower.toAlgHom C C₁ E) t)
  have hf : Continuous f := continuous_pi fun t => continuous_apply _
  have hfib : ∀ x ∈ specPair C C₁ N', _root_.IsConnected (specPair C E N' ∩ f ⁻¹' {x}) := by
    intro x hx
    let _ := normedAlgebraHom (isPoint_of_mem hx) (isClosed_fiber hx)
    have : IsUltrametricDist (FractionRing ((C₁ ⊗[C] N') ⧸ kernelIdeal x (isPoint_of_mem hx))) :=
      instIsUltrametricDistFractionRingQuotient (isPoint_of_mem hx)
    rw [fiber_eq hx]
    exact (h2 _).image _ (continuous_pi fun t => continuous_apply _).continuousOn
  refine isConnected_of_fibers hf isCompact_spectralNorm ?_ (h1 N') fun x hx => (hfib x hx).isPreconnected
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact restrict_mem _ (fun a => by simp [norm_algebraMap']) hy
  · intro hx
    obtain ⟨y, hy, hy2⟩ := (hfib x hx).nonempty
    exact ⟨y, hy, hy2⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
