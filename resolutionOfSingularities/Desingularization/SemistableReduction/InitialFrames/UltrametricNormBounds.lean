import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.SemistableReduction.OrthonormalFrames.TotalDegreeTruncation
import Desingularization.SemistableReduction.LevelSubgroups.FiberCoefficientExpansion
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → Q) {M : ℝ} (hM : 0 < M)
    (h : ∀ i ∈ s, ‖f i‖ < M) : ‖∑ i ∈ s, f i‖ < M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

lemma norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → Q) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM h

lemma norm_add_eq_left_of_lt {x y : Q} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)).trans (max_eq_left h.le)

lemma norm_eq_of_norm_sub_lt {x y : Q} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + -(x - y) := by ring
  rw [e, norm_add_eq_left_of_lt (by rwa [norm_neg])]

lemma le_rpow_one_div_mul_of_pow_le_mul_pow {A B c : ℝ} {q : ℕ} (hq : q ≠ 0) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : A ^ q ≤ c * B ^ q) : A ≤ c ^ (1 / (q : ℝ)) * B := by
  have h1 : (c ^ (1 / (q : ℝ)) * B) ^ q = c * B ^ q := by
    rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hq), Real.rpow_one]
  exact le_of_pow_le_pow_left₀ hq (mul_nonneg (Real.rpow_nonneg hc _) hB) (h1 ▸ h)

lemma rpow_one_div_lt_one {c : ℝ} {q : ℕ} (hq : q ≠ 0) (hc : 0 ≤ c) (h1 : c < 1) :
    c ^ (1 / (q : ℝ)) < 1 :=
  Real.rpow_lt_one hc h1 (by positivity)

lemma rpow_one_div_nonneg {c : ℝ} {q : ℕ} (hc : 0 ≤ c) : 0 ≤ c ^ (1 / (q : ℝ)) :=
  Real.rpow_nonneg hc _

lemma charP_of_algebra {k : Type u} [Field k] {p : ℕ} [CharP k p] (R : Type u) [Field R]
    [Algebra k R] : CharP R p :=
  charP_of_injective_algebraMap (algebraMap k R).injective p
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [LinearOrder σ] [Finite σ]

lemma norm_evalAt_sub_constantCoeff_le {z : σ → Q} {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hz : ∀ m, ‖z m‖ ≤ ρ)
    (hB : 0 ≤ B) {F : MvPowerSeries σ Q} (hF : ∀ I, ‖coeff I F‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z F - constantCoeff F‖ ≤ ρ * B := by
  classical
  have hzl : ∀ m, ‖z m‖ < 1 := fun m => (hz m).trans_lt hρ1
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨B, hF⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C z (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzl hFb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hB) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    rw [show coeff 0 (F - C (constantCoeff F)) = 0 by
      simp [coeff_zero_eq_constantCoeff_apply], zero_mul, norm_zero]
    exact mul_nonneg hρ0 hB
  · rw [norm_mul]
    have h1 : ‖coeff I (F - C (constantCoeff F))‖ ≤ B := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]
      exact hF I
    have h2 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I‖ ≤ ρ := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hz I).trans ?_
      have hd : 1 ≤ I.degree :=
        Nat.one_le_iff_ne_zero.2 fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
        _ = ρ := pow_one ρ
    calc _ ≤ B * ρ := mul_le_mul h1 h2 (norm_nonneg _) hB
      _ = ρ * B := mul_comm _ _
end

end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
