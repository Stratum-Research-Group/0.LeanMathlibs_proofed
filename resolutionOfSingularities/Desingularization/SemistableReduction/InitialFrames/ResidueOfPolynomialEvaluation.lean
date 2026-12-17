import Desingularization.SemistableReduction.TaylorPolydiscs.ResidueSubfield
open MvPolynomial

namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.ResidueOfEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

variable {Q : Type*} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_le_one_and_residue_sum {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 ∧ residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    have ha1 := h a (Finset.mem_insert_self a s)
    obtain ⟨hn, hr⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨norm_add_le_one ha1 hn, ?_⟩
    rw [residue_add ha1 hn, hr]

lemma norm_prod_le_one_and_residue_prod {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 ∧ residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    have ha1 := h a (Finset.mem_insert_self a s)
    obtain ⟨hn, hr⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨norm_mul_le_one ha1 hn, ?_⟩
    rw [residue_mul ha1 hn, hr]

lemma eval₂_eq_sum_of_support_subset {σ R S : Type*} [CommSemiring R] [CommSemiring S] (g : R →+* S) (x : σ → S)
    (f : MvPolynomial σ R) (T : Finset (σ →₀ ℕ)) (hT : f.support ⊆ T) :
    eval₂ g x f = ∑ d ∈ T, g (f.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [eval₂_eq]
  refine Finset.sum_subset hT ?_
  intro d _ hd
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

lemma residue_eval_eq_aeval_residue {σ : Type*} (y : σ → Q) (hy : ∀ l, ‖y l‖ ≤ 1) (G : MvPolynomial σ Q)
    (hG : ∀ d, ‖G.coeff d‖ ≤ 1) {K : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)} (p : MvPolynomial σ K)
    (hp : ∀ d, ((p.coeff d : K) : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) = residue (G.coeff d)) :
    ‖eval y G‖ ≤ 1 ∧ residue (eval y G) = aeval (fun l => residue (y l)) p := by
  classical
  have hmon : ∀ d : σ →₀ ℕ, ‖∏ i ∈ d.support, y i ^ d i‖ ≤ 1 ∧
      residue (∏ i ∈ d.support, y i ^ d i) = ∏ i ∈ d.support, residue (y i) ^ d i := by
    intro d
    obtain ⟨h1, h2⟩ := norm_prod_le_one_and_residue_prod d.support (fun i => y i ^ d i)
      (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i))
    refine ⟨h1, ?_⟩
    rw [h2]
    exact Finset.prod_congr rfl (fun i _ => residue_pow (hy i) _)
  have e1 : eval y G = ∑ d ∈ G.support ∪ p.support, G.coeff d * ∏ i ∈ d.support, y i ^ d i := by
    have : eval y G = eval₂ (RingHom.id Q) y G := rfl
    rw [this, eval₂_eq_sum_of_support_subset _ _ _ _ Finset.subset_union_left]
    rfl
  have e2 : aeval (fun l => residue (y l)) p = ∑ d ∈ G.support ∪ p.support,
      ((p.coeff d : K) : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) * ∏ i ∈ d.support, residue (y i) ^ d i := by
    rw [aeval_def, eval₂_eq_sum_of_support_subset _ _ _ _ Finset.subset_union_right]
    rfl
  have ht : ∀ d ∈ G.support ∪ p.support, ‖G.coeff d * ∏ i ∈ d.support, y i ^ d i‖ ≤ 1 :=
    fun d _ => norm_mul_le_one (hG d) (hmon d).1
  obtain ⟨s1, s2⟩ := norm_sum_le_one_and_residue_sum _ _ ht
  rw [e1, e2]
  refine ⟨s1, ?_⟩
  rw [s2]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [residue_mul (hG d) (hmon d).1, (hmon d).2, hp d]

end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.ResidueOfEvaluation
