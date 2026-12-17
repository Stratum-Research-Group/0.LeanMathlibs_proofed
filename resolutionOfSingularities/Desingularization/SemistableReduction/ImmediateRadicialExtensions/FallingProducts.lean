import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ExponentResidueParts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j) (π : P)

lemma norm_natCast_le_one (n : ℕ) : ‖(n : P)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) n

noncomputable def fallingProduct (m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := ∏ i ∈ Finset.range m, (X a - C ((i : P) * π))

lemma isIntegralPerturbation_fallingProduct (hπ : ‖π‖ ≤ 1) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation π (fallingProduct a π m) ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m) := by
  unfold fallingProduct
  rw [show (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m = ∏ _i ∈ Finset.range m, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) by simp]
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.prod hπ _ _ _ (fun i _ => ⟨?_, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X a, -C (i : P), ?_, ?_⟩)
  · rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X a) (fun I => ?_)
    rw [map_neg, norm_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_ I
    rw [norm_mul]
    nlinarith [norm_natCast_le_one (P := P) i, norm_nonneg (i : P), norm_nonneg π]
  · exact fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (norm_natCast_le_one i) I
  · rw [map_mul]; ring

lemma norm_coeff_sum_le {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ∀ I, ‖coeff I (f i)‖ ≤ C) (I : Fin j →₀ ℕ) : ‖coeff I (∑ i ∈ s, f i)‖ ≤ C := by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i hi => h i hi I)

variable [CompleteSpace P] [hp : Fact p.Prime]

noncomputable def approxError (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  F - ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m F) * fallingProduct a π m

lemma isBounded_approxError (hπ : ‖π‖ ≤ 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (approxError (p := p) a π F) := by
  unfold approxError
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ?_ ?_)
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (admissible_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le hπ) le_rfl zero_le_one (isBounded_exponentResiduePart a hF m)
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (isIntegralPerturbation_fallingProduct a π hπ m).1

lemma norm_coeff_approxError_le (hπ : ‖π‖ ≤ 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (J : Fin j →₀ ℕ) :
    ‖coeff J (approxError (p := p) a π F)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hC : 0 ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
  have hsort := eq_sum_X_pow_mul_exponentResiduePart (P := P) a hp1 F
  have e : approxError (p := p) a π F = ∑ m ∈ Finset.range p,
      (((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m - fallingProduct a π m) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F) +
        fallingProduct a π m * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F) -
          Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m F))) := by
    unfold approxError
    calc F - ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m F) * fallingProduct a π m
        = (∑ m ∈ Finset.range p, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F)) -
          ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m F) * fallingProduct a π m := by
          rw [← hsort]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [e]
  refine norm_coeff_sum_le _ _ hC (fun m _ I => ?_) J
  obtain ⟨hc, -, R, hR, hRe⟩ := isIntegralPerturbation_fallingProduct a π hπ m
  have hS := isBounded_exponentResiduePart (p := p) a hF m
  rw [map_add]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · have h1 : ∀ K, ‖coeff K ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m - fallingProduct a π m)‖ ≤ ‖π‖ := fun K => by
      rw [hRe, sub_add_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hR K) (norm_nonneg _)) (by rw [mul_one])
    have h2 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun K =>
      le_trans (norm_coeff_comp_powSubst_le a hp1 hS K) (supNorm_exponentResiduePart_le a hF m)
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) h1 h2 I
  · have h2 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F) -
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) (exponentResiduePart (p := p) a m F))‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := fun K => by
      rw [map_sub, norm_sub_rev]
      refine le_trans (norm_coeff_comp_artinSchreierSubst_sub_comp_powSubst_le a hp1 hπ hS K) ?_
      refine mul_le_mul ?_ (supNorm_exponentResiduePart_le a hF m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _)
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hπ (by have := hp.out.two_le; omega)
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hC hc h2 I
    rwa [one_mul] at this

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
