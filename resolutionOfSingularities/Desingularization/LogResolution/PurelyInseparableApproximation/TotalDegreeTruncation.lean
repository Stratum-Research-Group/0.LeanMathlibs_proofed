import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralSeries
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {j : ℕ}

lemma hasBoundedCoeffs_of_isIntegralSeries {f : MvPowerSeries σ Q} (hf : IsIntegralSeries f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma hasBoundedCoeffs_aeval_and_evalTsum_aeval {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {a : Fin j → MvPowerSeries σ Q}
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (p : MvPolynomial (Fin j) Q) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval a p) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum b (MvPolynomial.aeval a p) = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; rfl⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp.1 hq.1, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp.1 (ha i), by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb hp.1 (ha i), hp.2]⟩

noncomputable def truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : MvPolynomial (Fin j) Q :=
  ∑ I ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset, MvPolynomial.monomial I (coeff I c)

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) :
    (truncTotalDegree N c).coeff I = if I.degree ≤ N then coeff I c else 0 := by
  classical
  simp only [truncTotalDegree, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Set.Finite.mem_toFinset]

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_sub_truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) :
    coeff I (c - (truncTotalDegree N c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) = if I.degree ≤ N then 0 else coeff I c := by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotalDegree]
  split_ifs <;> simp

lemma norm_evalTsum_le_of_constantCoeff_eq_zero {a : MvPowerSeries σ Q} (ha0 : constantCoeff a = 0) (ha1 : IsIntegralSeries a)
    {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ ρ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b a‖ ≤ ρ := by
  have := norm_evalTsum_le_mul_pow_of_coeff_eq_zero hρ0 hρ1 hb zero_le_one ha1 (N := 1) fun I hI => by
    have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, ha0]
  simpa using this

theorem evalTsum_subst {a : Fin j → MvPowerSeries σ Q} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha1 : ∀ i, IsIntegralSeries (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hz : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)‖ ≤ ρ := fun i =>
    norm_evalTsum_le_of_constantCoeff_eq_zero (ha0 i) (ha1 i) hρ0 hρ1.le hρ
  have hzD : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)‖ < 1 := fun i => lt_of_le_of_lt (hz i) hρ1
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm c * ρ) hρ0 hρ1 fun N => ?_
  set p := truncTotalDegree N c
  set R := c - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) with hR
  have hcR : c = (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) + R := by rw [hR]; abel
  have hRc : ∀ I, ‖coeff I R‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm c := fun I => by
    rw [hR, coeff_sub_truncTotalDegree]; split_ifs
    · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hc I
  have hRz : ∀ I : Fin j →₀ ℕ, I.degree < N + 1 → coeff I R = 0 := fun I hI => by
    rw [hR, coeff_sub_truncTotalDegree, if_pos (by omega)]
  have hRb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs R := ⟨Desingularization.NonarchimedeanAnalysis.supNorm c, hRc⟩
  have hpb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := by
    have : (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = c - R := by rw [hR]; abel
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hc hRb
  have habd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i) := fun i => hasBoundedCoeffs_of_isIntegralSeries (ha1 i)
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a c) = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p +
      Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R) := by
    rw [hcR, subst_add hs, subst_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_aeval_and_evalTsum_aeval hb habd p).1
      (hasBoundedCoeffs_subst a ha0 ha1 hRb), (hasBoundedCoeffs_aeval_and_evalTsum_aeval hb habd p).2]
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) c = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p +
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R := by
    conv_lhs => rw [hcR]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hzD hpb hRb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]
  rw [e1, e2, add_sub_add_left_eq_sub]
  have n1 := norm_evalTsum_le_mul_pow_of_coeff_eq_zero hρ0 hρ1.le hρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c)
    (norm_coeff_subst_le a ha0 ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c) hRc) (fun I hI => coeff_subst_eq_zero_of_degree_lt a ha0 hRz hI)
  have n2 := norm_evalTsum_le_mul_pow_of_coeff_eq_zero hρ0 hρ1.le hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c) hRc hRz
  calc _ ≤ max ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R)‖ ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R‖ := by
        have := IsUltrametricDist.norm_add_le_max (Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R))
          (-Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R)
        simpa [sub_eq_add_neg] using this
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm c * ρ ^ (N + 1) := max_le n1 n2
    _ = Desingularization.NonarchimedeanAnalysis.supNorm c * ρ * ρ ^ N := by ring

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
