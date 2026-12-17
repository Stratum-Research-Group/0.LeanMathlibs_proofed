import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionData
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AlgebraicTransfer
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OptimalFlagBasis
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueLinearDependence
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

noncomputable abbrev residueMap : Subfield (residue K) := residueSet S.P

theorem p_le_subgroup : S.P ≤ S.subgroup := fun _ hx => S.extension_le_ambient (S.generated_le_extension hx)

noncomputable def fieldIdeal : IntermediateField S.residueMap (residue K) :=
  Subfield.toIntermediateField (residueSet S.subgroup) fun x => subring_mono S.p_le_subgroup x.2

noncomputable def residueFieldIdeal (hPK1 : S.P ≤ S.invariantField) : IntermediateField S.residueMap (residue K) :=
  Subfield.toIntermediateField (residueSet S.invariantField) fun x => subring_mono hPK1 x.2

theorem ideal_le (hPK1 : S.P ≤ S.invariantField) : S.residueFieldIdeal hPK1 ≤ S.fieldIdeal := fun _ hx => subring_mono S.intermediate_le_ambient hx

noncomputable def residueField (hPK1 : S.P ≤ S.invariantField) : IntermediateField S.residueMap S.fieldIdeal := IntermediateField.restrict (S.ideal_le hPK1)

theorem mem_residueField (hPK1 : S.P ≤ S.invariantField) (y : S.fieldIdeal) : y ∈ S.residueField hPK1 ↔ (y : residue K) ∈ residueSet S.invariantField :=
  IntermediateField.mem_restrict _ y

end IntermediateFieldData

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

theorem mem_of_linearIndependent {x : residue K} : x ∈ S.fieldIdeal ↔ x ∈ residueSet S.subgroup := Iff.rfl

noncomputable def residueAlgebra (σ : S.subgroup ≃+* S.subgroup) (hσ : GaloisData S σ) : S.fieldIdeal ≃ₐ[S.residueMap] S.fieldIdeal where
  toFun u := ⟨(residueEquiv σ hσ.iso ⟨u.1, u.2⟩ : residue K), (residueEquiv σ hσ.iso ⟨u.1, u.2⟩).2⟩
  invFun u := ⟨((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩ : residue K), ((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩).2⟩
  left_inv u := by
    apply Subtype.ext
    show ((residueEquiv σ hσ.iso).symm (residueEquiv σ hσ.iso ⟨u.1, u.2⟩) : residue K) = u.1
    rw [RingEquiv.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    show ((residueEquiv σ hσ.iso) ((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩) : residue K) = u.1
    rw [RingEquiv.apply_symm_apply]
  map_mul' u v := by
    apply Subtype.ext
    change ((residueEquiv σ hσ.iso (⟨u.1, u.2⟩ * ⟨v.1, v.2⟩)) : residue K) = _
    rw [map_mul]; rfl
  map_add' u v := by
    apply Subtype.ext
    change ((residueEquiv σ hσ.iso (⟨u.1, u.2⟩ + ⟨v.1, v.2⟩)) : residue K) = _
    rw [map_add]; rfl
  commutes' r := by
    apply Subtype.ext
    obtain ⟨c, hc, hc1, hcr⟩ := r.2
    change (residueEquiv σ hσ.iso ⟨(r : residue K), _⟩ : residue K) = (r : residue K)
    have hcH : c ∈ S.subgroup := S.p_le_subgroup hc
    rw [reducedExtension_spec σ hσ.iso _ ⟨c, hcH⟩ hc1 hcr, ← hcr]
    by_cases h0 : c = 0
    · have : (⟨c, hcH⟩ : S.subgroup) = 0 := Subtype.ext (by show c = ((0 : S.subgroup) : K); rw [h0]; simp)
      rw [this, map_zero]; simp [h0]
    · have hne : (⟨c, hcH⟩ : S.subgroup) ≠ 0 := fun h => h0 (by have := congrArg Subtype.val h; simpa using this)
      have hp := hσ.pfix ⟨c, hcH⟩ hc hne
      exact (residue_eq_residue_iff (by rw [hσ.iso]; exact hc1) hc1).2 (lt_of_lt_of_le hp hc1)

theorem residue_spec (σ : S.subgroup ≃+* S.subgroup) (hσ : GaloisData S σ) (z : S.subgroup) (hz : ‖(z : K)‖ ≤ 1) :
    (S.residueAlgebra σ hσ ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (z : K), residue_mem_subring z.2 hz⟩ : residue K) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ z : K) :=
  reducedExtension_spec σ hσ.iso _ z hz rfl

theorem gt_of_mem (σ : galoisSubgroup S) : GaloisData S σ.1 := σ.2

noncomputable def residueAlgebraHom : galoisSubgroup S →* (S.fieldIdeal ≃ₐ[S.residueMap] S.fieldIdeal) where
  toFun σ := S.residueAlgebra σ.1 (S.gt_of_mem σ)
  map_one' := by
    ext u
    obtain ⟨z, hz1, hzu⟩ := residue_representative (⟨u.1, u.2⟩ : residueSet S.subgroup)
    have hu : u = ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (z : K), residue_mem_subring z.2 hz1⟩ := Subtype.ext hzu.symm
    show (S.residueAlgebra (1 : galoisSubgroup S).1 (S.gt_of_mem 1) u : residue K) = u
    rw [hu, S.residue_spec _ _ z hz1]; rfl
  map_mul' a b := by
    ext u
    obtain ⟨z, hz1, hzu⟩ := residue_representative (⟨u.1, u.2⟩ : residueSet S.subgroup)
    have hu : u = ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (z : K), residue_mem_subring z.2 hz1⟩ := Subtype.ext hzu.symm
    show (S.residueAlgebra (a * b).1 (S.gt_of_mem (a * b)) u : residue K) =
      (S.residueAlgebra a.1 (S.gt_of_mem a) (S.residueAlgebra b.1 (S.gt_of_mem b) u) : residue K)
    rw [hu, S.residue_spec _ _ z hz1]
    have e : S.residueAlgebra b.1 (S.gt_of_mem b) ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (z : K), residue_mem_subring z.2 hz1⟩ =
        ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (b.1 z : K), residue_mem_subring (b.1 z).2 (by rw [(S.gt_of_mem b).iso]; exact hz1)⟩ :=
      Subtype.ext (S.residue_spec b.1 (S.gt_of_mem b) z hz1)
    rw [e, S.residue_spec _ _ (b.1 z) (by rw [(S.gt_of_mem b).iso]; exact hz1)]; rfl

end IntermediateFieldData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
