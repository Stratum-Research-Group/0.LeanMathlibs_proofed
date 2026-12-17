import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SpectrumCompactness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DenseRangeAlgClosed
import Mathlib
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum

noncomputable instance instNormedAlgebraSubfield {Nh : Type*} [NormedField Nh] (S : Subfield Nh) :
    NormedAlgebra S Nh where
  norm_smul_le r x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [NormedField Nh] (j : N →+* Nh)

@[reducible] noncomputable def algebraicClosure : Algebra C Nh := (j.comp (algebraMap C N)).toAlgebra

noncomputable def baseField : Subfield Nh :=
  letI := algebraicClosure (C := C) j
  (_root_.algebraicClosure C Nh).toSubfield

noncomputable def indicator : Subfield Nh := (baseField (C := C) j).topologicalClosure

theorem mem_subfield_iff (x : Nh) : x ∈ baseField (C := C) j ↔ (letI := algebraicClosure (C := C) j; IsAlgebraic C x) := by
  let _ := algebraicClosure (C := C) j
  exact mem_algebraicClosure_iff

theorem subfield_le_algebraicClosure : baseField (C := C) j ≤ indicator (C := C) j := Subfield.le_topologicalClosure _

theorem algebraMap_mem_algebraicClosure (c : C) : j (algebraMap C N c) ∈ indicator (C := C) j := by
  apply subfield_le_algebraicClosure
  rw [mem_subfield_iff]
  let _ := algebraicClosure (C := C) j
  exact isAlgebraic_algebraMap c

theorem mem_algebraicClosure_of_isAlgebraic (a : N) (ha : IsAlgebraic C a) : j a ∈ indicator (C := C) j := by
  apply subfield_le_algebraicClosure
  rw [mem_subfield_iff]
  letI := algebraicClosure (C := C) j
  letI : Algebra N Nh := j.toAlgebra
  have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (ha.algebraMap : IsAlgebraic C (algebraMap N Nh a))

variable {j}

theorem algebraicClosure_of_base (p : ℕ) [Fact p.Prime] [CharP C p] [IsUltrametricDist Nh] [CompleteSpace Nh]
    [IsAlgClosed Nh] (hj : ∀ x, ‖j x‖ = ‖x‖) (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) :
    BaseData p (indicator (C := C) j) := by
  let _ := algebraicClosure (C := C) j
  have hCN : CharP Nh p := charP_of_injective_algebraMap (algebraMap C Nh).injective p
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((indicator (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (indicator (C := C) j) := hcl.completeSpace_coe
  have honto' : ∀ r : ℝ, 0 ≤ r → ∃ c : indicator (C := C) j, ‖c‖ = r := fun r hr => by
    obtain ⟨c, hc⟩ := honto r hr
    exact ⟨⟨_, algebraMap_mem_algebraicClosure j c⟩, (hnorm c).trans hc⟩
  refine ⟨hcpl, inferInstance, ?_, inferInstance, honto'⟩
  obtain ⟨t, ht⟩ := honto' 2 (by norm_num)
  letI : NontriviallyNormedField (indicator (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro rfl; simp at ht, by rw [ht]; norm_num⟩
  letI : Algebra (baseField (C := C) j) (indicator (C := C) j) :=
    (Subfield.inclusion (subfield_le_algebraicClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (baseField (C := C) j) :=
    (inferInstance : IsAlgClosure C (_root_.algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (baseField (C := C) j) (indicator (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (baseField (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, subfield_le_algebraicClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  exact isAlgClosed_of_denseRange p hdense

variable (j)

theorem tmul_one_eq (s : indicator (C := C) j) : ((s : Nh) ⊗ₜ[indicator (C := C) j] (1 : Nh)) = 1 ⊗ₜ (s : Nh) := by
  have h : (s : Nh) = s • (1 : Nh) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [h, TensorProduct.smul_tmul]

noncomputable def phi : N ⊗[C] N →+* Nh ⊗[indicator (C := C) j] Nh :=
  let cC : C →+* indicator (C := C) j :=
    (j.comp (algebraMap C N)).codRestrict (indicator (C := C) j) (algebraMap_mem_algebraicClosure j)
  letI : Algebra C (Nh ⊗[indicator (C := C) j] Nh) :=
    ((algebraMap (indicator (C := C) j) (Nh ⊗[indicator (C := C) j] Nh)).comp cC).toAlgebra
  let f : N →ₐ[C] Nh ⊗[indicator (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeLeftRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rfl }
  let g : N →ₐ[C] Nh ⊗[indicator (C := C) j] Nh :=
    { (Algebra.TensorProduct.includeRight.toRingHom).comp j with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        exact (tmul_one_eq j (cC c)).symm }
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem map_tmul (a b : N) : phi j (a ⊗ₜ[C] b) = j a ⊗ₜ j b := by
  simp [phi, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]

theorem map_algebraMap (a : N) (ha : IsAlgebraic C a) : phi j (a ⊗ₜ[C] 1 - 1 ⊗ₜ[C] a) = 0 := by
  rw [map_sub, map_tmul, map_tmul, map_one]
  have := tmul_one_eq j ⟨j a, mem_algebraicClosure_of_isAlgebraic j a ha⟩
  simp only at this
  rw [this, sub_self]

theorem comap_mem (hj : ∀ x, ‖j x‖ = ‖x‖) (y : Nh ⊗[indicator (C := C) j] Nh → ℝ)
    (hy : y ∈ specPair (indicator (C := C) j) Nh Nh) : (fun z => y (phi j z)) ∈ maximalSubring C N := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩, fun a ha => ?_⟩
  · simp only [map_mul]; exact hy.1 _ _
  · simp only [map_add]; exact hy.2.1 _ _
  · simp only [map_tmul]; rw [hy.2.2, hj, hj]
  · simp only
    rw [map_algebraMap j a ha.isIntegral.isAlgebraic]
    exact zero_mem_spectrum hy

theorem continuous_comap :
    Continuous fun (y : Nh ⊗[indicator (C := C) j] Nh → ℝ) (z : N ⊗[C] N) => y (phi j z) :=
  continuous_pi fun z => continuous_apply _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum
