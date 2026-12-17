import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueAlgebra
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem residueField_isAlgClosed (P : Subfield K) (hP : IsAlgClosed P) : IsAlgClosed (residueSet P) := by
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  have hmap : ∀ i, (q.map (residueSet P).subtype).coeff i ∈ residueSet P := fun i => by
    rw [coeff_map]; exact (q.coeff i).2
  obtain ⟨F, hFm, hFd, hFH, hF1, hFr⟩ := exists_monic_lift P _ hmap (hq.map _)
  obtain ⟨FP, hFP⟩ := exists_lift_root P hFH
  have hFPm : FP.Monic := monic_of_map P (hFP ▸ hFm)
  have hdeg : FP.degree ≠ 0 := by
    intro h0
    have h1 : FP.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    have h2 : q.natDegree = 0 := by
      rw [natDegree_map] at hFd; rw [← hFd, ← hFP, natDegree_map, h1]
    exact (Irreducible.natDegree_pos hirr).ne' h2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root FP hdeg
  have hr0 : F.eval (r : K) = 0 := by
    rw [← hFP, eval_map, show (r : K) = P.subtype r from rfl, eval₂_at_apply, hr.eq_zero, map_zero]
  have hr1 : ‖(r : K)‖ ≤ 1 := norm_root_le_one hFm hF1 hr0
  refine ⟨⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (r : K), residue_mem_subring r.2 hr1⟩, ?_⟩
  apply (residueSet P).subtype_injective
  rw [map_zero, ← eval₂_at_apply, ← eval_map]
  change (q.map (residueSet P).subtype).eval (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (r : K)) = 0
  rw [← hFr, ← residue_eval hF1 hr1, hr0, residue_zero]

variable [CompleteSpace K]

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

noncomputable def residueBasis (z : K) (hz : z ∈ S.subgroup) (h1 : ‖z‖ ≤ 1) : S.fieldIdeal := ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction z, residue_mem_subring hz h1⟩

theorem coe_basis (z : K) (hz : z ∈ S.subgroup) (h1 : ‖z‖ ≤ 1) : (S.residueBasis z hz h1 : residue K) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction z := rfl

theorem residue_basis (σ : S.subgroup ≃+* S.subgroup) (hσ : GaloisData S σ) (z : K) (hz : z ∈ S.subgroup) (h1 : ‖z‖ ≤ 1) :
    (S.residueAlgebra σ hσ (S.residueBasis z hz h1) : residue K) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨z, hz⟩ : K) := S.residue_spec σ hσ ⟨z, hz⟩ h1

theorem coe_smul_of_linearIndependent (c : S.residueMap) (y : S.fieldIdeal) : ((c • y : S.fieldIdeal) : residue K) = (c : residue K) * y := rfl

theorem coe_sum_of_linearIndependent {n : ℕ} (f : Fin n → S.fieldIdeal) : ((∑ i, f i : S.fieldIdeal) : residue K) = ∑ i, (f i : residue K) := by
  simp

theorem linearIndependent_w {N : ℕ} (w : Fin N → K) (hwH : ∀ i, w i ∈ S.subgroup) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (hworth : ∀ (c : Fin N → S.P) i, ‖(c i : K)‖ ≤ ‖∑ l, (c l : K) * w l‖) :
    LinearIndependent S.residueMap (fun i => S.residueBasis (w i) (hwH i) (hw1 i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : ∀ l, ∃ c ∈ S.P, ‖c‖ ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction c = (g l : residue K) := fun l => (g l).2
  choose c hcP hc1 hcr using hc
  have h0 := congrArg (fun y : S.fieldIdeal => (y : residue K)) hg
  simp only [coe_sum_of_linearIndependent, coe_smul_of_linearIndependent, coe_basis, ZeroMemClass.coe_zero] at h0
  have hsum : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (∑ l, c l * w l) = 0 := by
    rw [residue_sum _ _ fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (hw1 l)]
    rw [← h0]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_mul (hc1 l) (hw1 l), hcr]
  have hlt := (residue_eq_zero_iff (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ zero_le_one fun l _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (hw1 l))).1 hsum
  have := hworth (fun l => ⟨c l, hcP l⟩) i
  simp only at this
  have hci : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (c i) = 0 := (residue_eq_zero_iff (hc1 i)).2 (lt_of_le_of_lt this hlt)
  apply Subtype.ext; rw [← hcr, hci]; rfl

end IntermediateFieldData

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

theorem coe_smul_residueField (hPK1 : S.P ≤ S.invariantField) (c : S.residueField hPK1) (y : S.fieldIdeal) :
    ((c • y : S.fieldIdeal) : residue K) = ((c : S.fieldIdeal) : residue K) * y := rfl

theorem linearIndependent_x (hPK1 : S.P ≤ S.invariantField) (F : ReductionData S) :
    LinearIndependent (S.residueField hPK1) (fun a => S.residueBasis (F.point a) (F.x_mem a) (F.x_one a)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : ∀ l, ∃ c ∈ S.invariantField, ‖c‖ ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction c = ((g l : S.fieldIdeal) : residue K) := fun l =>
    (S.mem_residueField hPK1 (g l)).1 (g l).2
  choose c hcK hc1 hcr using hc
  have h0 := congrArg (fun y : S.fieldIdeal => (y : residue K)) hg
  simp only [coe_sum_of_linearIndependent, coe_smul_residueField, coe_basis, ZeroMemClass.coe_zero] at h0
  have hsum : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (∑ l, c l * F.point l) = 0 := by
    rw [residue_sum _ _ fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (F.x_one l)]
    rw [← h0]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_mul (hc1 l) (F.x_one l), hcr]
  have hlt := (residue_eq_zero_iff (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ zero_le_one fun l _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (F.x_one l))).1 hsum
  have := F.orth c hcK i
  have hci : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (c i) = 0 := (residue_eq_zero_iff (hc1 i)).2 (lt_of_le_of_lt this hlt)
  apply Subtype.ext; apply Subtype.ext; rw [← hcr, hci]; rfl

end IntermediateFieldData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
