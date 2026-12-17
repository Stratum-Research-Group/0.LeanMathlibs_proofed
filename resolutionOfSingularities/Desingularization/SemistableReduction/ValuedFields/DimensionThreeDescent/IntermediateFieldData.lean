import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AlmostInvariant
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure IntermediateFieldData (K : Type u) [NormedField K] where
  P : Subfield K
  L : Subfield K
  Kc0 : Subfield K
  le0 : Kc0 ≤ P ⊔ L
  θ : K
  g : K[X]
  chartGerm : g.Monic
  gH : MemInverseSet (closureField Kc0) g
  g1 : finiteSum g 1
  g0 : g.eval θ = 0
  gd : ‖(derivative g).eval θ‖ = 1

def unitData (H : Subfield K) (θ : K) (g μ ν : K[X]) : Prop :=
  μ.Monic ∧ μ.natDegree = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).natDegree ∧ MemInverseSet H μ ∧ finiteSum μ 1 ∧ μ.eval θ = 0 ∧
    polynomialReduction μ = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).map (residueSet H).subtype ∧ MemInverseSet H ν ∧ finiteSum ν 1 ∧ g = μ * ν

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

abbrev fieldEquiv : Subfield K := S.P ⊔ S.L
abbrev fixingSubgroup : Subfield K := closureField S.fieldEquiv
abbrev compositum : Subfield K := closureField S.Kc0
abbrev invariantField : Subfield K := S.compositum ⊔ Subfield.closure {S.θ}
abbrev subgroup : Subfield K := S.fixingSubgroup ⊔ Subfield.closure {S.θ}

theorem base_le_invariantField : S.compositum ≤ S.fixingSubgroup := fun _ hx => closure_mono (fun _ hy => S.le0 hy) hx
theorem extension_le_invariantField : S.fieldEquiv ≤ S.fixingSubgroup := le_topologicalClosure _
theorem intermediate_le_ambient : S.invariantField ≤ S.subgroup := sup_le_sup_right S.base_le_invariantField _
theorem invariantField_le_ambient : S.fixingSubgroup ≤ S.subgroup := le_sup_left
theorem generator_mem_intermediate : S.θ ∈ S.invariantField := le_sup_right (a := S.compositum) (Subfield.subset_closure rfl)
theorem base_le_intermediate : S.compositum ≤ S.invariantField := le_sup_left
theorem valuation_generator_le_one : ‖S.θ‖ ≤ 1 := norm_root_le_one S.chartGerm S.g1 S.g0
theorem coeffs_mem_invariantField : MemInverseSet S.fixingSubgroup S.g := fun i => S.base_le_invariantField (S.gH i)

theorem base_unramified : IsIntegral (residueSet S.compositum) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ) ∧ ∃ μ ν : K[X], unitData S.compositum S.θ S.g μ ν :=
  isUnramified S.compositum (isClosed_topologicalClosure _) S.chartGerm S.gH S.g1 S.g0 S.gd

theorem invariantField_unramified : IsIntegral (residueSet S.fixingSubgroup) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ) ∧ ∃ μ ν : K[X], unitData S.fixingSubgroup S.θ S.g μ ν :=
  isUnramified S.fixingSubgroup (isClosed_topologicalClosure _) S.chartGerm S.coeffs_mem_invariantField S.g1 S.g0 S.gd

noncomputable def minpolyGeneratorCompositum : K[X] := Classical.choose S.base_unramified.2
noncomputable def minpolyPrimitiveElementCompositum : K[X] := Classical.choose (Classical.choose_spec S.base_unramified.2)
noncomputable def minpolyGenerator : K[X] := Classical.choose S.invariantField_unramified.2
noncomputable def minpolyPrimitiveElement : K[X] := Classical.choose (Classical.choose_spec S.invariantField_unramified.2)
theorem base_spec : unitData S.compositum S.θ S.g S.minpolyGeneratorCompositum S.minpolyPrimitiveElementCompositum := Classical.choose_spec (Classical.choose_spec S.base_unramified.2)
theorem invariantField_spec : unitData S.fixingSubgroup S.θ S.g S.minpolyGenerator S.minpolyPrimitiveElement := Classical.choose_spec (Classical.choose_spec S.invariantField_unramified.2)

end IntermediateFieldData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
