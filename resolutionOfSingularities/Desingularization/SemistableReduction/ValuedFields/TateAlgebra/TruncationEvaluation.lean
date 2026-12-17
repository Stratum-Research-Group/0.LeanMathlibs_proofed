import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralSubring
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {j : ℕ}

lemma integralSubring_hasBoundedCoeffs {f : MvPowerSeries σ Q} (hf : integralElements f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f := ⟨1, hf⟩

lemma eval_aeval {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {a : Fin j → MvPowerSeries σ Q}
    (ha : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (a i)) (p : MvPolynomial (Fin j) Q) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (MvPolynomial.aeval a p) ∧
      evalAt b (MvPolynomial.aeval a p) = MvPolynomial.aeval (fun i => evalAt b (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_powerSeries]
    exact ⟨hasBoundedCoeffs_C c, by rw [eval_C]; rfl⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨hasBoundedCoeffs_add hp.1 hq.1, by rw [eval_add hb hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨hasBoundedCoeffs_mul hp.1 (ha i), by rw [eval_mul hb hp.1 (ha i), hp.2]⟩

noncomputable def truncation (N : ℕ) (c : series j Q) : MvPolynomial (Fin j) Q :=
  ∑ I ∈ (finite_setOf_degree_le (σ := Fin j) N).toFinset, MvPolynomial.monomial I (coeff I c)

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_truncate (N : ℕ) (c : series j Q) (I : Fin j →₀ ℕ) :
    (truncation N c).coeff I = if I.degree ≤ N then coeff I c else 0 := by
  classical
  simp only [truncation, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Set.Finite.mem_toFinset]

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_remainder (N : ℕ) (c : series j Q) (I : Fin j →₀ ℕ) :
    coeff I (c - (truncation N c : series j Q)) = if I.degree ≤ N then 0 else coeff I c := by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncate]
  split_ifs <;> simp

lemma norm_evalAt_le_of_const {a : MvPowerSeries σ Q} (ha0 : constantCoeff a = 0) (ha1 : integralElements a)
    {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ ρ) : ‖evalAt b a‖ ≤ ρ := by
  have := norm_evalAt_tail hρ0 hρ1 hb zero_le_one ha1 (N := 1) fun I hI => by
    have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, ha0]
  simpa using this

theorem evalAt_subst {a : Fin j → MvPowerSeries σ Q} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha1 : ∀ i, integralElements (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {c : series j Q} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded c) :
    evalAt b (subst a c) = evalAt (fun i => evalAt b (a i)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.exists_radius hb
  have hz : ∀ i, ‖evalAt b (a i)‖ ≤ ρ := fun i =>
    norm_evalAt_le_of_const (ha0 i) (ha1 i) hρ0 hρ1.le hρ
  have hzD : ∀ i, ‖evalAt b (a i)‖ < 1 := fun i => lt_of_le_of_lt (hz i) hρ1
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_le_pow (A := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c * ρ) hρ0 hρ1 fun N => ?_
  set p := truncation N c
  set R := c - (p : series j Q) with hR
  have hcR : c = (p : series j Q) + R := by rw [hR]; abel
  have hRc : ∀ I, ‖coeff I R‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c := fun I => by
    rw [hR, coeff_remainder]; split_ifs
    · simp [supNorm_nonneg]
    · exact norm_coeff_le_supNorm hc I
  have hRz : ∀ I : Fin j →₀ ℕ, I.degree < N + 1 → coeff I R = 0 := fun I hI => by
    rw [hR, coeff_remainder, if_pos (by omega)]
  have hRb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded R := ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c, hRc⟩
  have hpb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (p : series j Q) := by
    have : (p : series j Q) = c - R := by rw [hR]; abel
    rw [this]; exact hasBoundedCoeffs_sub hc hRb
  have habd : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (a i) := fun i => integralSubring_hasBoundedCoeffs (ha1 i)
  have e1 : evalAt b (subst a c) = MvPolynomial.aeval (fun i => evalAt b (a i)) p +
      evalAt b (subst a R) := by
    rw [hcR, subst_add hs, subst_coe, eval_add hb (eval_aeval hb habd p).1
      (hasBoundedCoeffs_subst a ha0 ha1 hRb), (eval_aeval hb habd p).2]
  have e2 : evalAt (fun i => evalAt b (a i)) c = MvPolynomial.aeval (fun i => evalAt b (a i)) p +
      evalAt (fun i => evalAt b (a i)) R := by
    conv_lhs => rw [hcR]
    rw [eval_add hzD hpb hRb, evalAt_coe]
  rw [e1, e2, add_sub_add_left_eq_sub]
  have n1 := norm_evalAt_tail hρ0 hρ1.le hρ (supNorm_nonneg c)
    (norm_coeff_subst_le a ha0 ha1 (supNorm_nonneg c) hRc) (fun I hI => coeff_subst_eq_zero a ha0 hRz hI)
  have n2 := norm_evalAt_tail hρ0 hρ1.le hz (supNorm_nonneg c) hRc hRz
  calc _ ≤ max ‖evalAt b (subst a R)‖ ‖evalAt (fun i => evalAt b (a i)) R‖ := by
        have := IsUltrametricDist.norm_add_le_max (evalAt b (subst a R))
          (-evalAt (fun i => evalAt b (a i)) R)
        simpa [sub_eq_add_neg] using this
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c * ρ ^ (N + 1) := max_le n1 n2
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c * ρ * ρ ^ N := by ring

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
