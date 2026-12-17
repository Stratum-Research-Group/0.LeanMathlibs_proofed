import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedOfImmediateSphericallyComplete
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem isCompleteAlgClosedBase_of_isImmediate_of_sphericallyComplete {p : ℕ} (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C K : Type u} [NormedField C] [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra C K] (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K)
    (himm : ∀ x : K, x ≠ 0 → ∃ c : C, ‖x - algebraMap C K c‖ < ‖x‖) : IsCompleteAlgClosedBase p K where
  cpl := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hsph
  um := inferInstance
  ac := isAlgClosed_of_isImmediate_of_sphericallyComplete hAmb hC hsph himm
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C K).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    exact ⟨algebraMap C K c, by rw [norm_algebraMap', hc]⟩

@[instance_reducible] noncomputable def normedAlgebraIntermediateFieldOfScalarTower {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (E : IntermediateField Ĉ S) : NormedAlgebra C E where
  norm_smul_le c m := by
    show ‖((c • m : E) : S)‖ ≤ ‖c‖ * ‖(m : S)‖
    rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : S)

theorem isConnectedTensorSpectrum_of_sphericallyComplete {p : ℕ} (hOne : ConnAtOfSimpleAlgebraic.{u} p) {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [IsUltrametricDist Ĉ] [IsUltrametricDist S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S]
    [NormedAlgebra C S] [IsScalarTower C Ĉ S] (hCĈ : IsConnectedTensorSpectrum C Ĉ) (hB : IsCompleteAlgClosedBase p Ĉ)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Ĉ) (b : S) :
    letI := normedAlgebraIntermediateFieldOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {b}); IsConnectedTensorSpectrum C (relativeAlgebraicClosure Ĉ S {b}) := by
  letI := normedAlgebraIntermediateFieldOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {b})
  exact isConnectedTensorSpectrum_trans hCĈ (hOne Ĉ (relativeAlgebraicClosure Ĉ S {b}) ⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩ hB (Or.inl hsph) (isAlgebraic_adjoin_singleton_relativeAlgebraicClosure b))

omit [CompleteSpace M] [IsAlgClosed M] in
theorem map_mem_relativeAlgebraicClosure_singleton {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ] [NormedField S]
    [IsUltrametricDist M] [IsUltrametricDist S] [NormedAlgebra C M]
    [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (f : M →ₐ[C] S) (hf : ∀ x, ‖f x‖ = ‖x‖) (a : M) {x : M} (hx : x ∈ relativeAlgebraicClosure C M {a}) :
    f x ∈ relativeAlgebraicClosure Ĉ S {f a} := by
  rw [mem_relativeAlgebraicClosure_iff] at hx ⊢
  have h1 := isAlgebraic_map_intermediateField f _ hx
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
  rw [isAlgebraic_intermediateField_iff_toSubfield] at h1 ⊢
  refine isAlgebraic_of_subfield_le (fun y hy => ?_) h1
  have hle : IntermediateField.adjoin C {f a} ≤
      (IntermediateField.adjoin Ĉ {f a}).restrictScalars C := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact (IntermediateField.mem_restrictScalars C).2
      (IntermediateField.mem_adjoin_simple_self Ĉ (f a))
  exact (IntermediateField.mem_restrictScalars C).1 (hle hy)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
