import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalAlgClosedSubfield
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem max_base {p : ℕ} (hAmb : ambientAlgebraicClosure.{u}) {C K : Type u} [NormedField C] [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra C K] (hC : BaseData p C) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K)
    (himm : ∀ x : K, x ≠ 0 → ∃ c : C, ‖x - algebraMap C K c‖ < ‖x‖) : BaseData p K where
  cpl := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hsph
  um := inferInstance
  ac := exists_maximal_algClosed hAmb hC hsph himm
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C K).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    refine ⟨algebraMap C K c, ?_⟩
    rw [norm_algebraMap', hc]

@[instance_reducible] noncomputable def normedAlgebraEquiv {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (E : IntermediateField Ĉ S) : NormedAlgebra C E where
  norm_smul_le c m := by
    show ‖((c • m : E) : S)‖ ≤ ‖c‖ * ‖(m : S)‖
    rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : S)

theorem isSpherical_succ {p : ℕ} (hOne : IsOneMinusConnected.{u} p) {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [IsUltrametricDist Ĉ] [IsUltrametricDist S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S]
    [NormedAlgebra C S] [IsScalarTower C Ĉ S] (hCĈ : IsConnectedAt C Ĉ) (hB : BaseData p Ĉ)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Ĉ) (b : S) :
    letI := normedAlgebraEquiv (C := C) (analyticRing Ĉ S {b}); IsConnectedAt C (analyticRing Ĉ S {b}) := by
  letI := normedAlgebraEquiv (C := C) (analyticRing Ĉ S {b})
  have h := hOne Ĉ (analyticRing Ĉ S {b}) ⟨b, mem_algClosureIn_self b⟩ hB (Or.inl hsph) (isAlgebraic_algClosureIn b)
  exact isConnectedAt_trans hCĈ h

omit [CompleteSpace M] [IsAlgClosed M] in
theorem mem_pushforward {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ] [NormedField S]
    [IsUltrametricDist M] [IsUltrametricDist S] [NormedAlgebra C M]
    [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (f : M →ₐ[C] S) (hf : ∀ x, ‖f x‖ = ‖x‖) (a : M) {x : M} (hx : x ∈ analyticRing C M {a}) :
    f x ∈ analyticRing Ĉ S {f a} := by
  rw [mem_algClosureIn] at hx ⊢
  have h1 := isAlgebraic_map f _ hx
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
  rw [isAlgebraic_toSubfield] at h1 ⊢
  refine isAlgebraic_subfield_mono (fun y hy => ?_) h1
  have hle : IntermediateField.adjoin C {f a} ≤
      (IntermediateField.adjoin Ĉ {f a}).restrictScalars C := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact (IntermediateField.mem_restrictScalars C).2
      (IntermediateField.mem_adjoin_simple_self Ĉ (f a))
  exact (IntermediateField.mem_restrictScalars C).1 (hle hy)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
