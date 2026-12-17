import Desingularization.SemistableReduction.LevelSubgroups.PolynomialCombinations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eval_mem_of_coeff_mem {σ : Type} (S : Subring P) (q : MvPolynomial σ P) (a : σ → P)
    (hq : ∀ α, q.coeff α ∈ S) (ha : ∀ ν, a ν ∈ S) : MvPolynomial.eval a q ∈ S := by
  classical
  rw [MvPolynomial.eval_eq]
  exact S.sum_mem fun α _ => S.mul_mem (hq α) (S.prod_mem fun ν _ => S.pow_mem (ha ν) _)

lemma boundedMonomial_mem {M D : ℕ} (S : Subring P) (x : Fin M → P) (hx : ∀ a, x a ∈ S) (J : Fin M → Fin D) :
    boundedMonomial D x J ∈ S := S.prod_mem fun b _ => S.pow_mem (hx b) _

lemma norm_boundedMonomial_le_one {M D : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (J : Fin M → Fin D) :
    ‖boundedMonomial D x J‖ ≤ 1 := by
  rw [boundedMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx b)

noncomputable def monomialBasis {M : ℕ} (D : ℕ) (x : Fin M → P) (j : Fin (D ^ M)) : P :=
  boundedMonomial D x (finFunctionFinEquiv.symm j)

section
variable [CompleteSpace P] {K' : Subfield P} {AA : Subring P} {M : ℕ} {x : Fin M → P}
  (haff : IsAffinoidPresentation K' AA x) (E : Subfield P) (hELeAA : ∀ e ∈ E, e ∈ AA)
  (ι : K' →+* P) (hιE : ∀ g, ι g ∈ E) {cι : ℝ} (hcι : cι < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ cι * ‖g‖)
  {D r : ℕ} [NeZero D] (a₀ : Fin r → P) (ha₀A : ∀ ν, a₀ ν ∈ AA)
  (idx : Fin M → Fin D → Fin r) (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include haff hELeAA hιE hcι hι ha₀A hx

theorem exists_approx_sum_eval_mul_monomialBasis (y : P) (hy : y ∈ AA) :
    ∃ z : Fin (D ^ M) → MvPolynomial (Fin r) P,
      (∀ J α, (z J).coeff α ∈ E ∧ ‖(z J).coeff α‖ ≤ ‖y‖) ∧
      y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J ∈ AA ∧
      ‖y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J‖ ≤ max (1 / 2) cι * ‖y‖ := by
  classical
  set θ := max (1 / 2 : ℝ) cι
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) (le_max_left _ _)
  have hmemΦ : ∀ z : Fin (D ^ M) → MvPolynomial (Fin r) P, (∀ J α, (z J).coeff α ∈ E) →
      y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J ∈ AA := fun z hz =>
    AA.sub_mem hy (AA.sum_mem fun J _ => AA.mul_mem
      (eval_mem_of_coeff_mem AA _ _ (fun α => hELeAA _ (hz J α)) ha₀A)
      (boundedMonomial_mem AA x (fun a => (haff.1 a).1) _))
  by_cases hy0 : y = 0
  · refine ⟨fun _ => 0, fun J α => by simp [E.zero_mem], hmemΦ _ (fun J α => by simp [E.zero_mem]), ?_⟩
    simp [hy0]
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨F, c, hc, hap⟩ := Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.exists_monomial_approx_of_isAffinoidPresentation K' AA x haff y hy (‖y‖ / 2) (by positivity)
  have hsp : ∀ K : Fin M →₀ ℕ, IsPolynomialCombination E D x a₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K) := fun K => isPolynomialCombination_mono idx hx K
  choose q hq hqe using hsp
  let cK : (Fin M →₀ ℕ) → K' := fun K => ⟨c K, (hc K).1⟩
  let z : Fin (D ^ M) → MvPolynomial (Fin r) P := fun j =>
    ∑ K ∈ F, MvPolynomial.C (ι (cK K)) * q K (finFunctionFinEquiv.symm j)
  have hnι : ∀ K, ‖ι (cK K)‖ ≤ ‖y‖ := fun K => by
    rw [norm_iota ι hcι hι]; exact (hc K).2
  refine ⟨z, fun J α => ?_, hmemΦ z fun J α => ?_, ?_⟩
  · simp only [z, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine ⟨E.sum_mem fun K _ => E.mul_mem (hιE _) (hq K _ α).1,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hyp.le fun K _ => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq K _ α).2).trans (hnι K)
  · simp only [z, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    exact E.sum_mem fun K _ => E.mul_mem (hιE _) (hq K _ α).1
  · have hΦ : ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J = ∑ K ∈ F, ι (cK K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
      simp only [z, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul, monomialBasis]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [hqe K, Finset.mul_sum,
        ← (finFunctionFinEquiv (m := D) (n := M)).symm.sum_comp (fun J => ι (cK K) *
          (MvPolynomial.eval a₀ (q K J) * boundedMonomial D x J))]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hΦ]
    have hsplit : y - ∑ K ∈ F, ι (cK K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K =
        (y - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K) + ∑ K ∈ F, (c K - ι (cK K)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hap.trans (by
        have : ‖y‖ / 2 = (1 / 2) * ‖y‖ := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hyp.le)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
      rw [norm_mul]
      have hm : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ 1 := by
        have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one (fun a => (haff.1 a).2) K
        rwa [one_pow] at this
      have h1 : ‖c K - ι (cK K)‖ ≤ cι * ‖c K‖ := by
        rw [norm_sub_rev]; exact hι (cK K)
      calc ‖c K - ι (cK K)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ ‖c K - ι (cK K)‖ := mul_le_of_le_one_right (norm_nonneg _) hm
        _ ≤ cι * ‖c K‖ := h1
        _ ≤ θ * ‖c K‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ ≤ θ * ‖y‖ := mul_le_mul_of_nonneg_left (hc K).2 hθ0

theorem exists_eq_sum_evalAt_mul_monomialBasis (hE : IsClosed (E : Set P)) (ha₀ : ∀ ν, ‖a₀ ν‖ ≤ 1) :
    ∀ y ∈ AA, ∃ Z : Fin (D ^ M) → MvPowerSeries (Fin r) P, (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧
      (∀ J I, coeff I (Z J) ∈ E ∧ ‖coeff I (Z J)‖ ≤ ‖y‖) ∧
      y = ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J) * monomialBasis D x J :=
  exists_eq_sum_evalAt_mul_of_approx E hE a₀ ha₀ (monomialBasis D x) (fun j => norm_boundedMonomial_le_one x (fun a => (haff.1 a).2) _) (AA : Set P)
    (le_trans (by norm_num) (le_max_left (1 / 2 : ℝ) cι)) (max_lt (by norm_num) hcι)
    (fun y hy => exists_approx_sum_eval_mul_monomialBasis haff E hELeAA ι hιE hcι hι a₀ ha₀A idx hx y hy)

end

end Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
