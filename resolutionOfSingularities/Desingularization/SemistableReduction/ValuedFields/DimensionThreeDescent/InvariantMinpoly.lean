import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AdmissibleGroup
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem exists_lift_root (H : Subfield K) {F : K[X]} (hF : MemInverseSet H F) : ∃ FH : H[X], FH.map H.subtype = F := by
  obtain ⟨FH, h⟩ := mem_of_lifts hF
  rw [coe_mapRingHom] at h
  exact ⟨FH, h⟩

theorem monic_of_map (H : Subfield K) {FH : H[X]} (h : (FH.map H.subtype).Monic) : FH.Monic := by
  rw [Monic, leadingCoeff_map_of_injective H.subtype_injective] at h
  exact H.subtype_injective (h.trans (map_one _).symm)

variable [CompleteSpace K]

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

noncomputable def generatorInField : S.fixingSubgroup[X] := Classical.choose (exists_lift_root S.fixingSubgroup S.coeffs_mem_invariantField)
noncomputable def minpolyGeneratorInvariant : S.fixingSubgroup[X] := Classical.choose (exists_lift_root S.fixingSubgroup S.invariantField_spec.2.2.1)
noncomputable def minpolyPrimitiveElementInvariant : S.fixingSubgroup[X] := Classical.choose (exists_lift_root S.fixingSubgroup S.invariantField_spec.2.2.2.2.2.2.1)
noncomputable def minpolyGeneratorCompositumInvariant : S.fixingSubgroup[X] := Classical.choose (exists_lift_root S.fixingSubgroup (fun i => S.base_le_invariantField (S.base_spec.2.2.1 i)))
noncomputable def minpolyPrimitiveElementCompositumInvariant : S.fixingSubgroup[X] :=
  Classical.choose (exists_lift_root S.fixingSubgroup (fun i => S.base_le_invariantField (S.base_spec.2.2.2.2.2.2.1 i)))

theorem minpoly_map : S.generatorInField.map S.fixingSubgroup.subtype = S.g := Classical.choose_spec (exists_lift_root S.fixingSubgroup S.coeffs_mem_invariantField)
theorem factor_map_invariantField : S.minpolyGeneratorInvariant.map S.fixingSubgroup.subtype = S.minpolyGenerator := Classical.choose_spec (exists_lift_root S.fixingSubgroup S.invariantField_spec.2.2.1)
theorem cofactor_map_invariantField : S.minpolyPrimitiveElementInvariant.map S.fixingSubgroup.subtype = S.minpolyPrimitiveElement :=
  Classical.choose_spec (exists_lift_root S.fixingSubgroup S.invariantField_spec.2.2.2.2.2.2.1)
theorem baseFactor_map : S.minpolyGeneratorCompositumInvariant.map S.fixingSubgroup.subtype = S.minpolyGeneratorCompositum :=
  Classical.choose_spec (exists_lift_root S.fixingSubgroup (fun i => S.base_le_invariantField (S.base_spec.2.2.1 i)))
theorem baseCofactor_map : S.minpolyPrimitiveElementCompositumInvariant.map S.fixingSubgroup.subtype = S.minpolyPrimitiveElementCompositum :=
  Classical.choose_spec (exists_lift_root S.fixingSubgroup (fun i => S.base_le_invariantField (S.base_spec.2.2.2.2.2.2.1 i)))

theorem minpoly_eq : S.generatorInField = S.minpolyGeneratorInvariant * S.minpolyPrimitiveElementInvariant := by
  apply map_injective S.fixingSubgroup.subtype Subtype.val_injective
  rw [Polynomial.map_mul, minpoly_map, factor_map_invariantField, cofactor_map_invariantField]
  exact S.invariantField_spec.2.2.2.2.2.2.2.2

theorem minpoly_eq_map_base : S.generatorInField = S.minpolyGeneratorCompositumInvariant * S.minpolyPrimitiveElementCompositumInvariant := by
  apply map_injective S.fixingSubgroup.subtype Subtype.val_injective
  rw [Polynomial.map_mul, minpoly_map, baseFactor_map, baseCofactor_map]
  exact S.base_spec.2.2.2.2.2.2.2.2

theorem minpoly_coeff_mem_base (i : ℕ) : (S.generatorInField.coeff i : K) ∈ S.compositum := by
  have h := S.gH i
  rw [← S.minpoly_map, coeff_map] at h
  exact h

theorem baseFactor_coeff_mem_base (i : ℕ) : (S.minpolyGeneratorCompositumInvariant.coeff i : K) ∈ S.compositum := by
  have h := S.base_spec.2.2.1 i
  rw [← S.baseFactor_map, coeff_map] at h
  exact h

theorem baseCofactor_coeff_mem_base (i : ℕ) : (S.minpolyPrimitiveElementCompositumInvariant.coeff i : K) ∈ S.compositum := by
  have h := S.base_spec.2.2.2.2.2.2.1 i
  rw [← S.baseCofactor_map, coeff_map] at h
  exact h

end IntermediateFieldData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
