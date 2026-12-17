import Desingularization.SemistableReduction.OrthonormalFrames.MemTateAlgebraBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma norm_monomial_le_one (hw : ∀ i, ‖w i‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I‖ ≤ 1 := by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hw I

lemma norm_coeff_le_norm_evalAt_of_isGaussVariables (hG : IsGaussVariables K' w) {c : MvPowerSeries (Fin m) E} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hK : ∀ I, coeff I c ∈ K') (I : Fin m →₀ ℕ) : ‖coeff I c‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c‖ := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, h1, h2⟩ := exists_between hlt
  have hδ : 0 < δ := (norm_nonneg _).trans_lt h1
  set S := (hr δ hδ).toFinset
  have hS : ∀ J, J ∈ S ↔ δ ≤ ‖coeff J c‖ := fun J => by simp [S]
  let Pl : MvPolynomial (Fin m) E := ∑ J ∈ S, MvPolynomial.monomial J (coeff J c)
  have hcP : ∀ J, Pl.coeff J = if J ∈ S then coeff J c else 0 := fun J => by
    simp only [Pl, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hPK : ∀ J, Pl.coeff J ∈ K' := fun J => by
    rw [hcP]; split_ifs
    · exact hK J
    · exact K'.zero_mem
  have hev : MvPolynomial.eval w Pl = ∑ J ∈ S, coeff J c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w J := by
    simp only [Pl, map_sum, MvPolynomial.eval_monomial]; rfl
  have hsum : Summable fun J => coeff J c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w J :=
    summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_bounded hr (norm_monomial_le_one hG.1))
  have hdiff : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c - MvPolynomial.eval w Pl‖ ≤ δ := by
    rw [hev, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine norm_tsum_sub_sum_le hsum S hδ.le fun J hJ => ?_
    rw [hS] at hJ; push Not at hJ
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hG.1 J)).trans hJ.le
  have hP : ‖MvPolynomial.eval w Pl‖ ≤ δ := by
    have := IsUltrametricDist.norm_add_le_max (MvPolynomial.eval w Pl - Desingularization.NonarchimedeanAnalysis.evalTsum w c) (Desingularization.NonarchimedeanAnalysis.evalTsum w c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((norm_sub_rev _ _).le.trans hdiff) h1.le)
  have hI : I ∈ S := (hS I).2 h2.le
  have := hG.2 Pl hPK I
  rw [hcP, if_pos hI] at this
  linarith

lemma memTateAlgebra_norm_self_of_isGaussVariables (hG : IsGaussVariables K' w) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : MemTateAlgebra K' w ‖y‖ y := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  exact ⟨c, hr, fun I => ⟨(hc I).1, norm_coeff_le_norm_evalAt_of_isGaussVariables hG hr (fun I => (hc I).1) I⟩, rfl⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (t : ι → P) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i ∈ s, ‖t i‖ < δ) : ‖∑ i ∈ s, t i‖ < δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tendsToZeroCofinite_of_norm_le_geometric {t : ℕ → P} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ n, ‖t n‖ ≤ C * ρ ^ n) :
    TendsToZeroCofinite t := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : (0:ℝ) < |C| + 1)) hρ
  apply (Set.finite_lt_nat N).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  by_contra hge; push Not at hge
  have h1 : ρ ^ n ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ.le hge
  have h2 : C * ρ ^ n ≤ (|C| + 1) * ρ ^ N := by
    calc C * ρ ^ n ≤ |C| * ρ ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ (|C| + 1) * ρ ^ N := mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  have h3 : (|C| + 1) * ρ ^ N < δ := by
    rw [lt_div_iff₀ (by positivity)] at hN; linarith
  linarith [h n]

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
