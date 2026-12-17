import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ConjugatePolynomial
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {S : IntermediateFieldData K} {γ : S.fieldEquiv ≃+* S.fieldEquiv} (hγ : AdmissibleGroup S γ)

namespace AdmissibleGroup
include hγ

theorem conj_mem_invariantField (P : S.fixingSubgroup[X]) : MemInverseSet S.fixingSubgroup (hγ.conjugate P) := fun i => by rw [conj_coeff]; exact Subtype.prop _

theorem exists_automorphism (hst : ∀ i, ‖(hγ.extension (S.minpolyPrimitiveElementInvariant.coeff i) : K) - S.minpolyPrimitiveElementInvariant.coeff i‖ < 1) :
    ∃ σ : S.subgroup ≃+* S.subgroup, (∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) ∧
      (∀ (z : S.subgroup) (hz : (z : K) ∈ S.fieldEquiv), (σ z : K) = γ ⟨z, hz⟩) ∧
      (∀ z : S.subgroup, (z : K) ∈ S.invariantField → (σ z : K) ∈ S.invariantField ∧ (σ.symm z : K) ∈ S.invariantField) ∧
      (∀ z : S.subgroup, (z : K) ∈ S.invariantField → ‖(z : K)‖ ≤ 1 → ‖(σ z : K) - z‖ < 1) := by
  obtain ⟨θ', hθ'K1, hθ't, hr, hrc⟩ := hγ.exists_generator hst
  have h1' : ‖θ'‖ ≤ 1 := by
    have : θ' = (θ' - S.θ) + S.θ := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hθ't.le S.valuation_generator_le_one)
  have hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ := (residue_eq_residue_iff h1' S.valuation_generator_le_one).2 hθ't
  have hμm : S.minpolyGeneratorInvariant.Monic := monic_of_map S.fixingSubgroup (S.factor_map_invariantField ▸ S.invariantField_spec.1)
  have hμd : S.minpolyGeneratorInvariant.natDegree = (minpoly (residueSet S.fixingSubgroup) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ)).natDegree := by
    rw [← S.invariantField_spec.2.1, ← S.factor_map_invariantField, natDegree_map]
  have hcjd : (hγ.conjugate S.minpolyGeneratorInvariant).natDegree = (minpoly (residueSet S.fixingSubgroup) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ)).natDegree := by
    rw [← hμd, AdmissibleGroup.conjugate, natDegree_map, natDegree_map_eq_of_injective hγ.extension.injective]
  have hmem : S.θ ∈ S.fixingSubgroup ⊔ Subfield.closure {θ'} :=
    root_mem_span S.fixingSubgroup (isClosed_topologicalClosure _) S.invariantField_unramified.1 S.invariantField_spec.1 S.invariantField_spec.2.2.1 S.invariantField_spec.2.2.2.1
      S.invariantField_spec.2.2.2.2.1 S.cofactor_isUnit.2 (hγ.conj_monic hμm) (hγ.conj_mem_invariantField _) hr hcjd S.valuation_generator_le_one h1' hres
  have X : ExtensionData S.fixingSubgroup S.θ θ' S.minpolyGeneratorInvariant hγ.extension :=
    { int := S.invariantField_unramified.1, mon := hμm, deg := hμd
      root := by rw [← eval_map_sub, S.factor_map_invariantField]; exact S.invariantField_spec.2.2.2.2.1
      root' := by rw [← hγ.conj_eval]; exact hr
      le1 := S.valuation_generator_le_one, le1' := h1', res' := hres, iso := hγ.extend_isometry
      mem' := S.intermediate_le_ambient hθ'K1, mem := hmem }
  have hrepKc : ∀ z ∈ S.invariantField, ∃ FH : S.fixingSubgroup[X], (∀ i, (FH.coeff i : K) ∈ S.compositum) ∧
      (FH.map S.fixingSubgroup.subtype).degree < (minpoly (residueSet S.compositum) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ)).natDegree ∧
      aeval S.θ FH = z := by
    intro z hz
    obtain ⟨F, hFH, hFd, hFe⟩ := repr_of_root S.compositum S.base_spec.1 S.base_spec.2.2.1 S.base_spec.2.2.2.2.1 z hz
    obtain ⟨FH, hFH'⟩ := exists_lift_root S.fixingSubgroup (fun i => S.base_le_invariantField (hFH i))
    refine ⟨FH, fun i => ?_, ?_, ?_⟩
    · have := hFH i; rw [← hFH', coeff_map] at this; exact this
    · rw [hFH', ← S.base_spec.2.1]; exact hFd
    · rw [← eval_map_sub, hFH', hFe]
  refine ⟨X.automorphismEquiv, X.norm_extendedAutomorphism, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, fun z hz hz1 => ?_⟩
  · have e := X.extendedAutomorphism_apply z (C ⟨z, S.extension_le_invariantField hz⟩) (by rw [aeval_C]; rfl)
    rw [e, Polynomial.map_C, aeval_C]
    exact hγ.extend_agree ⟨z, hz⟩
  · obtain ⟨FH, hFc, -, hFe⟩ := hrepKc z hz
    rw [X.extendedAutomorphism_apply z FH hFe, ← hγ.conj_eval]
    exact eval_mem (fun i => S.base_le_intermediate (hγ.conj_apply_base hFc i)) hθ'K1
  · set σ := X.automorphismEquiv
    set R : Subfield K := ((S.invariantField.comap S.subgroup.subtype).map σ.toRingHom).map S.subgroup.subtype
    have hmemR : ∀ w : S.subgroup, (w : K) ∈ S.invariantField → (σ w : K) ∈ R := fun w hw =>
      Subfield.mem_map.2 ⟨σ w, Subfield.mem_map.2 ⟨w, hw, rfl⟩, rfl⟩
    have hKcR : S.compositum ≤ R := fun c hc => by
      set e := hγ.extension.symm ⟨c, S.base_le_invariantField hc⟩
      have heKc : (e : K) ∈ S.compositum := hγ.extend_symm_apply_base _ hc
      have h := hmemR ⟨e, S.invariantField_le_ambient e.2⟩ (S.base_le_intermediate heKc)
      rwa [X.extendedAutomorphism_apply _ (C e) (by rw [aeval_C]; rfl), Polynomial.map_C, aeval_C,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
    have hθ'R : θ' ∈ R := by
      have h := hmemR ⟨S.θ, S.intermediate_le_ambient S.generator_mem_intermediate⟩ S.generator_mem_intermediate
      rwa [X.extendedAutomorphism_apply _ Polynomial.X (by rw [aeval_X]), Polynomial.map_X, aeval_X] at h
    have hμcm : S.minpolyGeneratorCompositumInvariant.Monic := monic_of_map S.fixingSubgroup (S.baseFactor_map ▸ S.base_spec.1)
    have hcjc : (hγ.conjugate S.minpolyGeneratorCompositumInvariant).natDegree = (minpoly (residueSet S.compositum) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ)).natDegree := by
      rw [← S.base_spec.2.1, ← S.baseFactor_map, AdmissibleGroup.conjugate, natDegree_map, natDegree_map, natDegree_map]
    have hθc : S.θ ∈ S.compositum ⊔ Subfield.closure {θ'} :=
      root_mem_span S.compositum (isClosed_topologicalClosure _) S.base_unramified.1 S.base_spec.1 S.base_spec.2.2.1 S.base_spec.2.2.2.1
        S.base_spec.2.2.2.2.1 S.baseCofactor_isUnit.2 (hγ.conj_monic hμcm) (hγ.conj_apply_base S.baseFactor_coeff_mem_base) hrc hcjc S.valuation_generator_le_one h1' hres
    have h2 : S.compositum ⊔ Subfield.closure {θ'} ≤ R :=
      sup_le hKcR (Subfield.closure_le.2 (Set.singleton_subset_iff.2 hθ'R))
    have h3 : S.invariantField ≤ R := sup_le hKcR (Subfield.closure_le.2 (Set.singleton_subset_iff.2 (h2 hθc)))
    obtain ⟨y, hy, hyz⟩ := Subfield.mem_map.1 (h3 hz)
    obtain ⟨w, hw, rfl⟩ := Subfield.mem_map.1 hy
    have : σ.symm z = w := by
      rw [RingEquiv.symm_apply_eq]; exact Subtype.ext hyz.symm
    rw [this]; exact hw
  · obtain ⟨FH, hFc, hFd, hFe⟩ := hrepKc z hz
    have hsm : finiteSum (FH.map S.fixingSubgroup.subtype) 1 := fun i => by
      have := isOrthogonal S.compositum S.base_unramified.1 S.valuation_generator_le_one rfl (F := FH.map S.fixingSubgroup.subtype)
        (fun j => by rw [coeff_map]; exact hFc j) hFd i
      rw [eval_map_sub, hFe] at this; exact this.trans hz1
    have hσz : (X.automorphismEquiv z : K) = (hγ.conjugate FH).eval θ' := by rw [X.extendedAutomorphism_apply z FH hFe, hγ.conj_eval]
    have hn : ‖(X.automorphismEquiv z : K)‖ ≤ 1 := by rw [X.norm_extendedAutomorphism]; exact hz1
    rw [← residue_eq_residue_iff hn hz1, hσz, residue_eval (hγ.conj_small hsm) h1', hγ.conj_reduction_base hsm hFc, hres,
      ← residue_eval hsm S.valuation_generator_le_one, eval_map_sub, hFe]

end AdmissibleGroup

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
