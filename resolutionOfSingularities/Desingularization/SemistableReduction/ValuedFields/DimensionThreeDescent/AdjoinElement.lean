import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueBasis
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK)

theorem element_relation_residue (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (hdet : M'.det ≠ 0) (a : Fin Z.F.m) :
    ∑ l, ((Z.F.M a l : Z.K') : KK) * Z.h l =
      ∑ b, (((Z.F.M * M'⁻¹) a b : Z.K') : KK) * ∑ l, ((M' b l : Z.K') : KK) * Z.h l := by
  have hC : Z.F.M = (Z.F.M * M'⁻¹) * M' := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  set C := Z.F.M * M'⁻¹
  have hM : ∀ l, Z.F.M a l = ∑ b, C a b * M' b l := fun l => by
    rw [← Matrix.mul_apply, ← hC]
  simp only [hM, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem adjoin_element_eq (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
    (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
    {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
    (hWi : LiesWithin M' Z.F.M 1) (a : Fin Z.F.m) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (∑ l, ((Z.F.M a l : Z.K') : KK) * Z.h l) ∈ Algebra.adjoin (residueSet (Z.K'))
      (Set.range fun b => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).point b)) := by
  have hdet : M'.det ≠ 0 := det_ne_zero_of_lowerTriangular _ hM'.2.1 fun a => by
    rw [hM'.1 a]; exact (Z.F.diag a).2
  rw [element_relation_residue Z M' hdet a]
  have hD1 : ∀ b, ‖(((Z.F.M * M'⁻¹) a b : Z.K') : KK)‖ ≤ 1 := fun b => (hWi a b).2
  have hx1 : ∀ b, ‖∑ l, ((M' b l : Z.K') : KK) * Z.h l‖ ≤ 1 := fun b => mem_sup_of_basis Z M' hWi b
  rw [residue_sum _ _ fun b _ => by rw [norm_mul]; exact mul_le_one₀ (hD1 b) (norm_nonneg _) (hx1 b)]
  refine Subalgebra.sum_mem _ fun b _ => ?_
  rw [residue_mul (hD1 b) (hx1 b)]
  refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin ⟨b, rfl⟩)
  have hm' : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (((Z.F.M * M'⁻¹) a b : Z.K') : KK) ∈ residueSet Z.K' := residue_mem_subring (Subtype.prop _) (hD1 b)
  exact Subalgebra.algebraMap_mem _ (⟨_, hm'⟩ : residueSet Z.K')

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
