import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumCompactness
import Desingularization.CompleteValuedFields.DenseRangeAlgClosed
import Mathlib
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ClopenTensorSpectrum

noncomputable instance instNormedAlgebraSubfield {Nh : Type*} [NormedField Nh] (S : Subfield Nh) :
    NormedAlgebra S Nh where
  norm_smul_le r x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [NormedField Nh] (j : N →+* Nh)

@[reducible] noncomputable def algebraOfEmbedding : Algebra C Nh := (j.comp (algebraMap C N)).toAlgebra

noncomputable def algebraicClosureSubfield : Subfield Nh :=
  letI := algebraOfEmbedding (C := C) j
  (algebraicClosure C Nh).toSubfield

noncomputable def algClosureTopologicalClosure : Subfield Nh := (algebraicClosureSubfield (C := C) j).topologicalClosure

theorem mem_algebraicClosureSubfield_iff (x : Nh) : x ∈ algebraicClosureSubfield (C := C) j ↔ (letI := algebraOfEmbedding (C := C) j; IsAlgebraic C x) := by
  let _ := algebraOfEmbedding (C := C) j
  exact mem_algebraicClosure_iff

theorem algebraicClosureSubfield_le_algClosureTopologicalClosure : algebraicClosureSubfield (C := C) j ≤ algClosureTopologicalClosure (C := C) j := Subfield.le_topologicalClosure _

theorem algebraMap_mem_algClosureTopologicalClosure (c : C) : j (algebraMap C N c) ∈ algClosureTopologicalClosure (C := C) j := by
  apply algebraicClosureSubfield_le_algClosureTopologicalClosure
  rw [mem_algebraicClosureSubfield_iff]
  let _ := algebraOfEmbedding (C := C) j
  exact isAlgebraic_algebraMap c

theorem mem_algClosureTopologicalClosure_of_isAlgebraic (a : N) (ha : IsAlgebraic C a) : j a ∈ algClosureTopologicalClosure (C := C) j := by
  apply algebraicClosureSubfield_le_algClosureTopologicalClosure
  rw [mem_algebraicClosureSubfield_iff]
  letI := algebraOfEmbedding (C := C) j
  letI : Algebra N Nh := j.toAlgebra
  have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (ha.algebraMap : IsAlgebraic C (algebraMap N Nh a))

variable {j}

theorem isCompleteAlgClosedBase_algClosureTopologicalClosure (p : ℕ) [Fact p.Prime] [CharP C p] [IsUltrametricDist Nh] [CompleteSpace Nh]
    [IsAlgClosed Nh] (hj : ∀ x, ‖j x‖ = ‖x‖) (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) :
    IsCompleteAlgClosedBase p (algClosureTopologicalClosure (C := C) j) := by
  let _ := algebraOfEmbedding (C := C) j
  have hCN : CharP Nh p := charP_of_injective_algebraMap (algebraMap C Nh).injective p
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((algClosureTopologicalClosure (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (algClosureTopologicalClosure (C := C) j) := hcl.completeSpace_coe
  have honto' : ∀ r : ℝ, 0 ≤ r → ∃ c : algClosureTopologicalClosure (C := C) j, ‖c‖ = r := fun r hr => by
    obtain ⟨c, hc⟩ := honto r hr
    exact ⟨⟨_, algebraMap_mem_algClosureTopologicalClosure j c⟩, (hnorm c).trans hc⟩
  refine ⟨hcpl, inferInstance, ?_, inferInstance, honto'⟩
  obtain ⟨t, ht⟩ := honto' 2 (by norm_num)
  letI : NontriviallyNormedField (algClosureTopologicalClosure (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro rfl; simp at ht, by rw [ht]; norm_num⟩
  letI : Algebra (algebraicClosureSubfield (C := C) j) (algClosureTopologicalClosure (C := C) j) :=
    (Subfield.inclusion (algebraicClosureSubfield_le_algClosureTopologicalClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (algebraicClosureSubfield (C := C) j) :=
    (inferInstance : IsAlgClosure C (algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (algebraicClosureSubfield (C := C) j) (algClosureTopologicalClosure (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (algebraicClosureSubfield (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, algebraicClosureSubfield_le_algClosureTopologicalClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  exact Desingularization.NonarchimedeanAnalysis.LinearDisjointness.isAlgClosed_of_denseRange p hdense

variable (j)

theorem coe_tmul_one_eq_one_tmul (s : algClosureTopologicalClosure (C := C) j) : ((s : Nh) ⊗ₜ[algClosureTopologicalClosure (C := C) j] (1 : Nh)) = 1 ⊗ₜ (s : Nh) := by
  have h : (s : Nh) = s • (1 : Nh) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [h, TensorProduct.smul_tmul]

noncomputable def tensorProductMap : N ⊗[C] N →+* Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh :=
  let cC : C →+* algClosureTopologicalClosure (C := C) j :=
    (j.comp (algebraMap C N)).codRestrict (algClosureTopologicalClosure (C := C) j) (algebraMap_mem_algClosureTopologicalClosure j)
  letI : Algebra C (Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh) :=
    ((algebraMap (algClosureTopologicalClosure (C := C) j) (Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh)).comp cC).toAlgebra
  let f : N →ₐ[C] Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeLeftRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rfl }
  let g : N →ₐ[C] Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeRight.toRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        exact (coe_tmul_one_eq_one_tmul j (cC c)).symm }
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorProductMap_tmul (a b : N) : tensorProductMap j (a ⊗ₜ[C] b) = j a ⊗ₜ j b := by
  simp [tensorProductMap, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]

theorem tensorProductMap_tmul_sub_of_isAlgebraic (a : N) (ha : IsAlgebraic C a) : tensorProductMap j (a ⊗ₜ[C] 1 - 1 ⊗ₜ[C] a) = 0 := by
  rw [map_sub, tensorProductMap_tmul, tensorProductMap_tmul, map_one]
  have := coe_tmul_one_eq_one_tmul j ⟨j a, mem_algClosureTopologicalClosure_of_isAlgebraic j a ha⟩
  simp only at this
  rw [this, sub_self]

theorem comp_tensorProductMap_mem_separableDiagonalPoints (hj : ∀ x, ‖j x‖ = ‖x‖) (y : Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh → ℝ)
    (hy : y ∈ tensorSpectrum (algClosureTopologicalClosure (C := C) j) Nh Nh) : (fun z => y (tensorProductMap j z)) ∈ separableDiagonalPoints C N := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩, fun a ha => ?_⟩
  · simp only [map_mul]; exact hy.1 _ _
  · simp only [map_add]; exact hy.2.1 _ _
  · simp only [tensorProductMap_tmul]; rw [hy.2.2, hj, hj]
  · simp only
    rw [tensorProductMap_tmul_sub_of_isAlgebraic j a ha.isIntegral.isAlgebraic]
    exact tensorSpectrum_apply_zero hy

theorem continuous_comp_tensorProductMap :
    Continuous fun (y : Nh ⊗[algClosureTopologicalClosure (C := C) j] Nh → ℝ) (z : N ⊗[C] N) => y (tensorProductMap j z) :=
  continuous_pi fun z => continuous_apply _

end Desingularization.SemistableReduction.AlgClosedValuedFields.ClopenTensorSpectrum
