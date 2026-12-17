import Desingularization.LogResolution.UniformizationStates.SeparableDiagonalLocus
import Desingularization.CompleteValuedFields.DenseRangeAlgClosed
import Mathlib
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen

noncomputable instance instNormedAlgebraSubfield {Nh : Type*} [NormedField Nh] (S : Subfield Nh) :
    NormedAlgebra S Nh where
  norm_smul_le r x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [NormedField Nh] (j : N →+* Nh)

@[reducible] noncomputable def algebraOfEmbedding : Algebra C Nh := (j.comp (algebraMap C N)).toAlgebra

noncomputable def relativeAlgebraicClosure : Subfield Nh :=
  letI := algebraOfEmbedding (C := C) j
  (algebraicClosure C Nh).toSubfield

noncomputable def topologicalClosureAlgebraicClosure : Subfield Nh := (relativeAlgebraicClosure (C := C) j).topologicalClosure

theorem mem_relativeAlgebraicClosure_iff (x : Nh) : x ∈ relativeAlgebraicClosure (C := C) j ↔ (letI := algebraOfEmbedding (C := C) j; IsAlgebraic C x) := by
  let _ := algebraOfEmbedding (C := C) j
  exact mem_algebraicClosure_iff

theorem relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure : relativeAlgebraicClosure (C := C) j ≤ topologicalClosureAlgebraicClosure (C := C) j := Subfield.le_topologicalClosure _

theorem algebraMap_mem_topologicalClosureAlgebraicClosure (c : C) : j (algebraMap C N c) ∈ topologicalClosureAlgebraicClosure (C := C) j := by
  apply relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure
  rw [mem_relativeAlgebraicClosure_iff]
  let _ := algebraOfEmbedding (C := C) j
  exact isAlgebraic_algebraMap c

theorem mem_topologicalClosureAlgebraicClosure_of_isAlgebraic (a : N) (ha : IsAlgebraic C a) : j a ∈ topologicalClosureAlgebraicClosure (C := C) j := by
  apply relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure
  rw [mem_relativeAlgebraicClosure_iff]
  letI := algebraOfEmbedding (C := C) j
  letI : Algebra N Nh := j.toAlgebra
  have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (ha.algebraMap : IsAlgebraic C (algebraMap N Nh a))

variable {j}

theorem isCompleteAlgClosedBase_topologicalClosureAlgebraicClosure (p : ℕ) [Fact p.Prime] [CharP C p] [IsUltrametricDist Nh] [CompleteSpace Nh]
    [IsAlgClosed Nh] (hj : ∀ x, ‖j x‖ = ‖x‖) (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) :
    IsCompleteAlgClosedBase p (topologicalClosureAlgebraicClosure (C := C) j) := by
  let _ := algebraOfEmbedding (C := C) j
  have hCN : CharP Nh p := charP_of_injective_algebraMap (algebraMap C Nh).injective p
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((topologicalClosureAlgebraicClosure (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) := hcl.completeSpace_coe
  have honto' : ∀ r : ℝ, 0 ≤ r → ∃ c : topologicalClosureAlgebraicClosure (C := C) j, ‖c‖ = r := fun r hr => by
    obtain ⟨c, hc⟩ := honto r hr
    exact ⟨⟨_, algebraMap_mem_topologicalClosureAlgebraicClosure j c⟩, (hnorm c).trans hc⟩
  refine ⟨hcpl, inferInstance, ?_, inferInstance, honto'⟩
  obtain ⟨t, ht⟩ := honto' 2 (by norm_num)
  letI : NontriviallyNormedField (topologicalClosureAlgebraicClosure (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro rfl; simp at ht, by rw [ht]; norm_num⟩
  letI : Algebra (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j) :=
    (Subfield.inclusion (relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (relativeAlgebraicClosure (C := C) j) :=
    (inferInstance : IsAlgClosure C (algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (relativeAlgebraicClosure (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  exact Desingularization.NonarchimedeanAnalysis.LinearDisjointness.isAlgClosed_of_denseRange p hdense

variable (j)

theorem tmul_one_eq_one_tmul (s : topologicalClosureAlgebraicClosure (C := C) j) : ((s : Nh) ⊗ₜ[topologicalClosureAlgebraicClosure (C := C) j] (1 : Nh)) = 1 ⊗ₜ (s : Nh) := by
  have h : (s : Nh) = s • (1 : Nh) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [h, TensorProduct.smul_tmul]

noncomputable def tensorProductMap : N ⊗[C] N →+* Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh :=
  let cC : C →+* topologicalClosureAlgebraicClosure (C := C) j :=
    (j.comp (algebraMap C N)).codRestrict (topologicalClosureAlgebraicClosure (C := C) j) (algebraMap_mem_topologicalClosureAlgebraicClosure j)
  letI : Algebra C (Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh) :=
    ((algebraMap (topologicalClosureAlgebraicClosure (C := C) j) (Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh)).comp cC).toAlgebra
  let f : N →ₐ[C] Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeLeftRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rfl }
  let g : N →ₐ[C] Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeRight.toRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        exact (tmul_one_eq_one_tmul j (cC c)).symm }
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorProductMap_tmul (a b : N) : tensorProductMap j (a ⊗ₜ[C] b) = j a ⊗ₜ j b := by
  simp [tensorProductMap, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]

theorem tensorProductMap_tmul_one_sub_one_tmul_of_isAlgebraic (a : N) (ha : IsAlgebraic C a) : tensorProductMap j (a ⊗ₜ[C] 1 - 1 ⊗ₜ[C] a) = 0 := by
  rw [map_sub, tensorProductMap_tmul, tensorProductMap_tmul, map_one]
  have := tmul_one_eq_one_tmul j ⟨j a, mem_topologicalClosureAlgebraicClosure_of_isAlgebraic j a ha⟩
  simp only at this
  rw [this, sub_self]

theorem comp_tensorProductMap_mem_separableDiagonalLocus (hj : ∀ x, ‖j x‖ = ‖x‖) (y : Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh → ℝ)
    (hy : y ∈ tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh) : (fun z => y (tensorProductMap j z)) ∈ separableDiagonalLocus C N := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩, fun a ha => ?_⟩
  · simp only [map_mul]; exact hy.1 _ _
  · simp only [map_add]; exact hy.2.1 _ _
  · simp only [tensorProductMap_tmul]; rw [hy.2.2, hj, hj]
  · simp only
    rw [tensorProductMap_tmul_one_sub_one_tmul_of_isAlgebraic j a ha.isIntegral.isAlgebraic]
    exact apply_zero_of_mem_tensorSpectrum hy

theorem continuous_comp_tensorProductMap :
    Continuous fun (y : Nh ⊗[topologicalClosureAlgebraicClosure (C := C) j] Nh → ℝ) (z : N ⊗[C] N) => y (tensorProductMap j z) :=
  continuous_pi fun z => continuous_apply _

end Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen
