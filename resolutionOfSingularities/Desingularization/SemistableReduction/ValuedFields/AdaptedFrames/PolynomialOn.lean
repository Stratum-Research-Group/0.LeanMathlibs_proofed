import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isBounded_of_restrict {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := by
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

lemma summable_restrict {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    Summable fun I => coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I := by
  apply summable_of_finite_ge
  intro ε hε
  apply (hf ε hε).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ 1 := by simpa using norm_monomial_le zero_le_one ha I
  calc ε ≤ ‖coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ := hI
    _ ≤ ‖coeff I f‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma norm_evalAt_sub_sum_le {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (S : Finset (σ →₀ ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ I, I ∉ S → ‖coeff I f‖ ≤ ε) :
    ‖evalAt a f - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ ε := by
  rw [eval_eq_tsum, ← (summable_restrict ha hf).sum_add_tsum_compl (s := S), add_sub_cancel_left]
  refine norm_tsum_le_of_le hε fun I => ?_
  have hI : (I : σ →₀ ℕ) ∉ S := I.2
  have h1 : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ 1 := by simpa using norm_monomial_le zero_le_one ha (I : σ →₀ ℕ)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hS _ hI)

end

section
variable {σ : Type} {P : Type u} [NormedField P]

lemma aeval_X_coe (G : MvPolynomial σ P) :
    MvPolynomial.aeval (fun l => (X l : MvPowerSeries σ P)) G = (G : MvPowerSeries σ P) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p n hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]

noncomputable def polynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) : MvPolynomial σ P :=
  ∑ I ∈ S, MvPolynomial.monomial I (coeff I f)

open Classical in
lemma coeff_polynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) (J : σ →₀ ℕ) :
    coeff J (polynomialOn S f : MvPowerSeries σ P) = if J ∈ S then coeff J f else 0 := by
  classical
  rw [MvPolynomial.coeff_coe, polynomialOn, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma eval_polynomialOn (a : σ → P) (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) :
    MvPolynomial.eval a (polynomialOn S f) = ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I := by
  rw [polynomialOn, map_sum]
  simp only [MvPolynomial.eval_monomial]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
