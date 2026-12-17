import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueIntermediateField
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem isAlgClosed_residueSubfield (P : Subfield K) (hP : IsAlgClosed P) : IsAlgClosed (residueSubfield P) := by
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  have hmap : ∀ i, (q.map (residueSubfield P).subtype).coeff i ∈ residueSubfield P := fun i => by
    rw [coeff_map]; exact (q.coeff i).2
  obtain ⟨F, hFm, hFd, hFH, hF1, hFr⟩ := exists_monic_lift_residuePolynomial P _ hmap (hq.map _)
  obtain ⟨FP, hFP⟩ := exists_map_subtype_eq_of_coeffsMem P hFH
  have hFPm : FP.Monic := monic_of_monic_map_subtype P (hFP ▸ hFm)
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
  refine ⟨⟨residue (r : K), residue_mem_residueSubfield r.2 hr1⟩, ?_⟩
  apply (residueSubfield P).subtype_injective
  rw [map_zero, ← eval₂_at_apply, ← eval_map]
  change (q.map (residueSubfield P).subtype).eval (residue (r : K)) = 0
  rw [← hFr, ← residue_eval hF1 hr1, hr0, residue_zero]

variable [CompleteSpace K]

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

noncomputable def residueOf (z : K) (hz : z ∈ S.compositumClosureAdjoinRoot) (h1 : ‖z‖ ≤ 1) : S.residueIntermediateField := ⟨residue z, residue_mem_residueSubfield hz h1⟩

theorem coe_residueOf (z : K) (hz : z ∈ S.compositumClosureAdjoinRoot) (h1 : ‖z‖ ≤ 1) : (S.residueOf z hz h1 : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue z := rfl

theorem residueAlgEquiv_residueOf (σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) (hσ : IsImageFixingIsometry S σ) (z : K) (hz : z ∈ S.compositumClosureAdjoinRoot) (h1 : ‖z‖ ≤ 1) :
    (S.residueAlgEquiv σ hσ (S.residueOf z hz h1) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue (σ ⟨z, hz⟩ : K) := S.residueAlgEquiv_apply_residue σ hσ ⟨z, hz⟩ h1

theorem coe_smul_residueIntermediateField (c : S.perfectResidueField) (y : S.residueIntermediateField) : ((c • y : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = (c : Desingularization.NonarchimedeanAnalysis.NormResidueField K) * y := rfl

theorem coe_sum_residueIntermediateField {n : ℕ} (f : Fin n → S.residueIntermediateField) : ((∑ i, f i : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = ∑ i, (f i : Desingularization.NonarchimedeanAnalysis.NormResidueField K) := by
  simp

theorem linearIndependent_residueOf_of_orthogonal {N : ℕ} (w : Fin N → K) (hwH : ∀ i, w i ∈ S.compositumClosureAdjoinRoot) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (hworth : ∀ (c : Fin N → S.P) i, ‖(c i : K)‖ ≤ ‖∑ l, (c l : K) * w l‖) :
    LinearIndependent S.perfectResidueField (fun i => S.residueOf (w i) (hwH i) (hw1 i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : ∀ l, ∃ c ∈ S.P, ‖c‖ ≤ 1 ∧ residue c = (g l : Desingularization.NonarchimedeanAnalysis.NormResidueField K) := fun l => (g l).2
  choose c hcP hc1 hcr using hc
  have h0 := congrArg (fun y : S.residueIntermediateField => (y : Desingularization.NonarchimedeanAnalysis.NormResidueField K)) hg
  simp only [coe_sum_residueIntermediateField, coe_smul_residueIntermediateField, coe_residueOf, ZeroMemClass.coe_zero] at h0
  have hsum : residue (∑ l, c l * w l) = 0 := by
    rw [residue_sum _ _ fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (hw1 l)]
    rw [← h0]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_mul (hc1 l) (hw1 l), hcr]
  have hlt := (residue_eq_zero_iff (norm_sum_le_of_norm_le _ _ zero_le_one fun l _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (hw1 l))).1 hsum
  have := hworth (fun l => ⟨c l, hcP l⟩) i
  simp only at this
  have hci : residue (c i) = 0 := (residue_eq_zero_iff (hc1 i)).2 (lt_of_le_of_lt this hlt)
  apply Subtype.ext; rw [← hcr, hci]; rfl

end SimpleRootSetup

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

theorem coe_smul_intermediateResidueField (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (c : S.intermediateResidueField hPK1) (y : S.residueIntermediateField) :
    ((c • y : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = ((c : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) * y := rfl

theorem linearIndependent_residueOf_frameVector (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (F : OrthogonalFrame S) :
    LinearIndependent (S.intermediateResidueField hPK1) (fun a => S.residueOf (F.frameVector a) (F.frameVector_mem a) (F.norm_frameVector_le_one a)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : ∀ l, ∃ c ∈ S.baseClosureAdjoinRoot, ‖c‖ ≤ 1 ∧ residue c = ((g l : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) := fun l =>
    (S.mem_intermediateResidueField hPK1 (g l)).1 (g l).2
  choose c hcK hc1 hcr using hc
  have h0 := congrArg (fun y : S.residueIntermediateField => (y : Desingularization.NonarchimedeanAnalysis.NormResidueField K)) hg
  simp only [coe_sum_residueIntermediateField, coe_smul_intermediateResidueField, coe_residueOf, ZeroMemClass.coe_zero] at h0
  have hsum : residue (∑ l, c l * F.frameVector l) = 0 := by
    rw [residue_sum _ _ fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (F.norm_frameVector_le_one l)]
    rw [← h0]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_mul (hc1 l) (F.norm_frameVector_le_one l), hcr]
  have hlt := (residue_eq_zero_iff (norm_sum_le_of_norm_le _ _ zero_le_one fun l _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 l) (norm_nonneg _) (F.norm_frameVector_le_one l))).1 hsum
  have := F.orth c hcK i
  have hci : residue (c i) = 0 := (residue_eq_zero_iff (hc1 i)).2 (lt_of_le_of_lt this hlt)
  apply Subtype.ext; apply Subtype.ext; rw [← hcr, hci]; rfl

end SimpleRootSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
