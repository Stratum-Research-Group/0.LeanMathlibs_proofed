import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.InvariantConjugate
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem finite_setOf_monic_dvd {k : Type u} [Field k] (f : k[X]) (hf : f ≠ 0) :
    {d : k[X] | d.Monic ∧ d ∣ f}.Finite := by
  classical
  have hsub : {d : k[X] | d.Monic ∧ d ∣ f} ⊆
      (fun s : Multiset k[X] => s.prod) '' ((UniqueFactorizationMonoid.normalizedFactors f).powerset.toFinset :
        Set (Multiset k[X])) := by
    rintro d ⟨hm, hd⟩
    have hd0 : d ≠ 0 := hm.ne_zero
    refine ⟨UniqueFactorizationMonoid.normalizedFactors d, ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
      exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hd0 hf).1 hd
    · show (UniqueFactorizationMonoid.normalizedFactors d).prod = d
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hd0, hm.normalize_eq_self]
  exact (Set.Finite.image _ (Finset.finite_toSet _)).subset hsub

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem IntermediateFieldData.cofactor_monic (S : IntermediateFieldData K) : S.minpolyPrimitiveElement.Monic :=
  Monic.of_mul_monic_left S.invariantField_spec.1 (S.invariantField_spec.2.2.2.2.2.2.2.2 ▸ S.chartGerm)

theorem IntermediateFieldData.cofactor_monic_invariantField (S : IntermediateFieldData K) : S.minpolyPrimitiveElementInvariant.Monic := monic_of_map S.fixingSubgroup (S.cofactor_map_invariantField ▸ S.cofactor_monic)

theorem IntermediateFieldData.factor_small_invariantField (S : IntermediateFieldData K) : finiteSum (S.minpolyGeneratorInvariant.map S.fixingSubgroup.subtype) 1 := S.factor_map_invariantField ▸ S.invariantField_spec.2.2.2.1

namespace AdmissibleGroup
variable {S : IntermediateFieldData K} {γ : S.fieldEquiv ≃+* S.fieldEquiv} (hγ : AdmissibleGroup S γ)

noncomputable def bound : (residue K)[X] := polynomialReduction (hγ.conjugate S.minpolyPrimitiveElementInvariant)

include hγ in
theorem norm_mem : hγ.bound ∈ {d : (residue K)[X] | d.Monic ∧ d ∣ polynomialReduction S.g} := by
  refine ⟨(reduction_monic (hγ.conj_monic S.cofactor_monic_invariantField)).1, ⟨polynomialReduction (hγ.conjugate S.minpolyGeneratorInvariant), ?_⟩⟩
  rw [← S.minpoly_map, ← hγ.conj_reduction_base S.minpoly_small S.minpoly_coeff_mem_base, S.minpoly_eq, hγ.conj_mul,
    reduction_mul (hγ.conj_small S.factor_small_invariantField) (hγ.conj_small S.cofactor_small_invariantField), mul_comm]; rfl

theorem extend_trans {γ' : S.fieldEquiv ≃+* S.fieldEquiv} (hγ' : AdmissibleGroup S γ') (hδ : AdmissibleGroup S (γ.trans γ'.symm)) :
    hδ.extension = hγ.extension.trans hγ'.extension.symm := by
  have h := extension_unique S.fieldEquiv hδ.continuous_extend (hγ'.continuous_extend_symm.comp hγ.continuous_extend) fun a => by
    apply Subtype.ext
    change (hδ.extension _ : K) = (hγ'.extension.symm (hγ.extension _) : K)
    rw [hδ.extend_agree]
    have e : hγ.extension (Subfield.inclusion (le_topologicalClosure S.fieldEquiv) a) = Subfield.inclusion (le_topologicalClosure S.fieldEquiv) (γ a) :=
      Subtype.ext (hγ.extend_agree a)
    rw [e, hγ'.extend_symm_agree]; rfl
  exact RingEquiv.ext fun z => congrFun h z

theorem stabilizer_of_norm_eq {γ' : S.fieldEquiv ≃+* S.fieldEquiv} (hγ' : AdmissibleGroup S γ') (hδ : AdmissibleGroup S (γ.trans γ'.symm))
    (h : hγ.bound = hγ'.bound) : ∀ i, ‖(hδ.extension (S.minpolyPrimitiveElementInvariant.coeff i) : K) - S.minpolyPrimitiveElementInvariant.coeff i‖ < 1 := by
  intro i
  have hc : ‖(S.minpolyPrimitiveElementInvariant.coeff i : K)‖ ≤ 1 := by have := S.cofactor_small_invariantField i; rwa [coeff_map] at this
  have e := congrArg (fun P => P.coeff i) h
  simp only [bound, coeff_reduction, conj_coeff] at e
  have h1 := (residue_eq_residue_iff (by rw [hγ.extend_isometry]; exact hc) (by rw [hγ'.extend_isometry]; exact hc)).1 e
  rw [hγ.extend_trans hγ' hδ, RingEquiv.trans_apply]
  have : (hγ'.extension.symm (hγ.extension (S.minpolyPrimitiveElementInvariant.coeff i)) : K) - S.minpolyPrimitiveElementInvariant.coeff i =
      (hγ'.extension.symm (hγ.extension (S.minpolyPrimitiveElementInvariant.coeff i) - hγ'.extension (S.minpolyPrimitiveElementInvariant.coeff i)) : K) := by
    rw [map_sub, RingEquiv.symm_apply_apply, Subfield.coe_sub]
  rw [this, hγ'.extend_symm_isometry, Subfield.coe_sub]; exact h1

end AdmissibleGroup

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
