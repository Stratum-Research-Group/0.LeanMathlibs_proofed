import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : HasBoundedCoeffs f := by
  classical
  have hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, fun I => ?_⟩
  have h0 := Finset.sum_nonneg (s := hfin.toFinset) (fun I _ => norm_nonneg (coeff I f))
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hm : I ∈ hfin.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hm
    linarith
  · push Not at hI
    linarith

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Summable fun I => coeff I f * monomialEval a I := by
  apply summable_of_finite_setOf_le_norm
  intro ε hε
  apply (hf ε hε).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 : ‖monomialEval a I‖ ≤ 1 := by simpa using norm_monomialEval_le_pow_degree zero_le_one ha I
  calc ε ≤ ‖coeff I f * monomialEval a I‖ := hI
    _ ≤ ‖coeff I f‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma norm_evalTsum_sub_sum_le {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (S : Finset (σ →₀ ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ I, I ∉ S → ‖coeff I f‖ ≤ ε) :
    ‖evalTsum a f - ∑ I ∈ S, coeff I f * monomialEval a I‖ ≤ ε := by
  rw [evalTsum_eq, ← (summable_coeff_mul_monomialEval ha hf).sum_add_tsum_compl (s := S), add_sub_cancel_left]
  refine norm_tsum_le_of_forall_norm_le hε fun I => ?_
  have hI : (I : σ →₀ ℕ) ∉ S := I.2
  have h1 : ‖monomialEval a I‖ ≤ 1 := by simpa using norm_monomialEval_le_pow_degree zero_le_one ha (I : σ →₀ ℕ)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hS _ hI)

end

section
variable {σ : Type} {P : Type u} [NormedField P]

lemma aeval_X_eq_coe (G : MvPolynomial σ P) :
    MvPolynomial.aeval (fun l => (X l : MvPowerSeries σ P)) G = (G : MvPowerSeries σ P) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p n hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]

noncomputable def toMvPolynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) : MvPolynomial σ P :=
  ∑ I ∈ S, MvPolynomial.monomial I (coeff I f)

open Classical in
lemma coeff_toMvPolynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) (J : σ →₀ ℕ) :
    coeff J (toMvPolynomialOn S f : MvPowerSeries σ P) = if J ∈ S then coeff J f else 0 := by
  classical
  rw [MvPolynomial.coeff_coe, toMvPolynomialOn, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma eval_toMvPolynomialOn (a : σ → P) (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) :
    MvPolynomial.eval a (toMvPolynomialOn S f) = ∑ I ∈ S, coeff I f * monomialEval a I := by
  rw [toMvPolynomialOn, map_sum]
  simp only [MvPolynomial.eval_monomial]
  rfl

end
end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
