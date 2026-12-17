import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FallingProducts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma comp_sub_of_admissible {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at h
  rw [h]
  ring

noncomputable def iteratedError (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (approxError (p := p) a π)^[n] F

lemma iteratedError_succ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    iteratedError (p := p) a π F (n + 1) = approxError (p := p) a π (iteratedError (p := p) a π F n) := by
  unfold iteratedError
  rw [Function.iterate_succ_apply']

lemma iteratedError_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : iteratedError (p := p) a π F 0 = F := rfl

lemma isBounded_iteratedError_and_supNorm_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (iteratedError (p := p) a π F n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (iteratedError (p := p) a π F n) ≤ ‖π‖ ^ n * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  induction n with
  | zero => exact ⟨hF, by simp [iteratedError_zero]⟩
  | succ n ih =>
    rw [iteratedError_succ]
    refine ⟨isBounded_approxError a π hπ.le ih.1,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)) (fun J => ?_)⟩
    refine le_trans (norm_coeff_approxError_le a π hπ.le ih.1 J) ?_
    rw [pow_succ, mul_comm (‖π‖ ^ n) ‖π‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)

noncomputable def limitCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => ∑' n, coeff I (exponentResiduePart (p := p) a m (iteratedError (p := p) a π F n))

lemma norm_coeff_exponentResiduePart_iteratedError_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m n : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (exponentResiduePart (p := p) a m (iteratedError (p := p) a π F n))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ n := by
  refine le_trans (norm_coeff_exponentResiduePart_le a (isBounded_iteratedError_and_supNorm_le a π hπ hF n).1 m I) ?_
  rw [mul_comm]
  exact (isBounded_iteratedError_and_supNorm_le a π hπ hF n).2

lemma summable_coeff_exponentResiduePart_iteratedError (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) (I : Fin j →₀ ℕ) :
    Summable fun n => coeff I (exponentResiduePart (p := p) a m (iteratedError (p := p) a π F n)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hπ).mul_left (Desingularization.NonarchimedeanAnalysis.supNorm F))
    (fun n => norm_coeff_exponentResiduePart_iteratedError_le a π hπ hF m n I)

lemma coeff_limitCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (I : Fin j →₀ ℕ) :
    coeff I (limitCoeff (p := p) a π F m) = ∑' n, coeff I (exponentResiduePart (p := p) a m (iteratedError (p := p) a π F n)) := rfl

lemma isBounded_limitCoeff (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (limitCoeff (p := p) a π F m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := Desingularization.NonarchimedeanAnalysis.supNorm F) fun I => by
    rw [coeff_limitCoeff]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (fun n => le_trans (norm_coeff_exponentResiduePart_iteratedError_le a π hπ hF m n I) ?_)
    exact mul_le_of_le_one_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (pow_le_one₀ (norm_nonneg _) hπ.le)

noncomputable def partialSumCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (N m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ n ∈ Finset.range N, exponentResiduePart (p := p) a m (iteratedError (p := p) a π F n)

lemma isBounded_partialSumCoeff (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (N m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (partialSumCoeff (p := p) a π F N m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun n _ => isBounded_exponentResiduePart a (isBounded_iteratedError_and_supNorm_le a π hπ hF n).1 m

lemma sum_comp_partialSumCoeff_eq_sub_iteratedError (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (N : ℕ) :
    ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (partialSumCoeff (p := p) a π F N m) * fallingProduct a π m =
      F - iteratedError (p := p) a π F N := by
  have hA := admissible_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le (π := π) hπ.le
  induction N with
  | zero => simp [partialSumCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, iteratedError_zero]
  | succ N ih =>
    have e : ∀ m, partialSumCoeff (p := p) a π F (N + 1) m =
        partialSumCoeff (p := p) a π F N m + exponentResiduePart (p := p) a m (iteratedError (p := p) a π F N) := fun m => by
      simp [partialSumCoeff, Finset.sum_range_succ]
    simp only [e]
    rw [iteratedError_succ]
    have h2 : ∀ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (partialSumCoeff (p := p) a π F N m +
        exponentResiduePart (p := p) a m (iteratedError (p := p) a π F N)) * fallingProduct a π m =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (partialSumCoeff (p := p) a π F N m) * fallingProduct a π m +
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m (iteratedError (p := p) a π F N)) * fallingProduct a π m :=
      fun m _ => by
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA le_rfl zero_lt_one (isBounded_partialSumCoeff a π hπ hF N m)
          (isBounded_exponentResiduePart a (isBounded_iteratedError_and_supNorm_le a π hπ hF N).1 m), add_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih, approxError]
    ring

end

lemma norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (x y : P) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma norm_coeff_limitCoeff_sub_partialSumCoeff_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m N : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (limitCoeff (p := p) a π F m - partialSumCoeff (p := p) a π F N m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := by
  have hs := summable_coeff_exponentResiduePart_iteratedError (p := p) a π hπ hF m I
  have e := hs.sum_add_tsum_nat_add N
  rw [map_sub, coeff_limitCoeff, partialSumCoeff, map_sum, ← e, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (pow_nonneg (norm_nonneg _) _)) (fun n => ?_)
  refine le_trans (norm_coeff_exponentResiduePart_iteratedError_le (p := p) a π hπ hF m (n + N) I) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hπ.le (by omega))
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)

theorem eq_sum_comp_artinSchreierSubst_mul_fallingProduct (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    F = ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * fallingProduct a π m := by
  have hA := admissible_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le (π := π) hπ.le
  set Ψ := ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * fallingProduct a π m
  have hC : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F
  have key : ∀ N, F - Ψ = iteratedError (p := p) a π F N - ∑ m ∈ Finset.range p,
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m - partialSumCoeff (p := p) a π F N m) * fallingProduct a π m := by
    intro N
    have h1 : ∀ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * fallingProduct a π m =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m - partialSumCoeff (p := p) a π F N m) * fallingProduct a π m +
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (partialSumCoeff (p := p) a π F N m) * fallingProduct a π m := fun m _ => by
      rw [comp_sub_of_admissible hA le_rfl zero_lt_one (isBounded_limitCoeff (p := p) a π hπ hF m)
        (isBounded_partialSumCoeff (p := p) a π hπ hF N m)]
      ring
    simp only [Ψ]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_comp_partialSumCoeff_eq_sub_iteratedError a π hπ hF N]
    ring
  ext J
  have hz : coeff J (F - Ψ) = 0 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm F) (norm_nonneg π) hπ (fun N => ?_)
    rw [key N]
    have hb : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := mul_nonneg hC (pow_nonneg (norm_nonneg _) _)
    rw [map_sub]
    refine le_trans (norm_sub_le_max _ _) (max_le ?_ ?_)
    · refine le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_iteratedError_and_supNorm_le a π hπ hF N).1 J) ?_
      rw [mul_comm]
      exact (isBounded_iteratedError_and_supNorm_le a π hπ hF N).2
    · refine norm_coeff_sum_le _ _ hb (fun m _ I => ?_) J
      have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (limitCoeff (p := p) a π F m - partialSumCoeff (p := p) a π F N m) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBounded_limitCoeff (p := p) a π hπ hF m) (isBounded_partialSumCoeff (p := p) a π hπ hF N m)
      have h1 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π)
          (limitCoeff (p := p) a π F m - partialSumCoeff (p := p) a π F N m))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := fun K =>
        le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hD) K)
          (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hD) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hb (norm_coeff_limitCoeff_sub_partialSumCoeff_le a π hπ hF m N)))
      have h3 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hb zero_le_one h1 (isIntegralPerturbation_fallingProduct a π hπ.le m).1 I
      rwa [mul_one] at h3
  rw [map_sub, sub_eq_zero] at hz
  exact hz

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
