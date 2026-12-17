import Desingularization.SemistableReduction.LevelSubgroups.RestrictedSeriesPointEvaluation
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.RestrictedSeriesEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_mul_sub_mul_le {A B A' B' : P} {ε : ℝ} (hA : ‖A - A'‖ ≤ ε) (hB : ‖B - B'‖ ≤ ε)
    (hB1 : ‖B‖ ≤ 1) (hA1 : ‖A'‖ ≤ 1) (hε : 0 ≤ ε) : ‖A * B - A' * B'‖ ≤ ε := by
  have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [hsplit]
  refine (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hB1).trans hA
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA1).trans hB

lemma norm_pow_sub_pow_le {u z : P} {ε : ℝ} (hε : 0 ≤ ε) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖u - z‖ ≤ ε) (n : ℕ) : ‖u ^ n - z ^ n‖ ≤ ε := by
  induction n with
  | zero => simpa using hε
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le ih h hu (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz) hε

lemma norm_monomial_sub_le {σ : Type} {u z : σ → P} {ε : ℝ} (hε : 0 ≤ ε) (hu : ∀ a, ‖u a‖ ≤ 1)
    (hz : ∀ a, ‖z a‖ ≤ 1) (h : ∀ a, ‖u a - z a‖ ≤ ε) (K : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K‖ ≤ ε := by
  classical
  induction K using Finsupp.induction with
  | zero => simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval] using hε
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    exact norm_mul_sub_mul_le (norm_pow_sub_pow_le hε (hu a) (hz a) (h a) b) ih
      (AffinoidPresentation.norm_mono_le_one u hu f)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz a)) hε

theorem exists_approx_of_isAffinoidPresentation [CompleteSpace P] {K' : Subfield P} {AA : Subring P} {M : ℕ} {x : Fin M → P}
    (haff : IsAffinoidPresentation K' AA x) (y : P) (hy : y ∈ AA) (hy1 : ‖y‖ ≤ 1) :
    ∃ Ψ : (Fin M → P) → P, ∀ x' : AA →+* P, IsBoundedCloseToInclusion K' AA x' → ∀ z : Fin M → P,
      (∀ a, ‖x' ⟨x a, (haff.1 a).1⟩ - z a‖ < 1) → ‖x' ⟨y, hy⟩ - Ψ z‖ < 1 := by
  classical
  obtain ⟨F, c, hc, hap⟩ := Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.exists_monomial_approx_of_isAffinoidPresentation K' AA x haff y hy (1 / 2) (by norm_num)
  refine ⟨fun z => ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K, fun x' hx' z hz => ?_⟩
  obtain ⟨c', hc'1, hc'⟩ := hx'.2
  obtain ⟨ε, hε0, hε1, hεz⟩ :=
    Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.exists_bound_lt_one_of_forall_lt_one_fin (fun a => ‖x' ⟨x a, (haff.1 a).1⟩ - z a‖) hz
  let xA : Fin M → AA := fun a => ⟨x a, (haff.1 a).1⟩
  let cA : (Fin M →₀ ℕ) → AA := fun K => ⟨c K, haff.2.2.1 (hc K).1⟩
  let u : Fin M → P := fun a => x' (xA a)
  have hu : ∀ a, ‖u a‖ ≤ 1 := fun a => (hx'.1 _).trans (haff.1 a).2
  have hz1 : ∀ a, ‖z a‖ ≤ 1 := fun a => by
    have hza : z a = u a - (u a - z a) := by ring
    rw [hza]
    exact (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_sub_le_max _ _).trans (max_le (hu a) (hz a).le)
  let yF : AA := ∑ K ∈ F, cA K * K.prod fun a e => xA a ^ e
  have hyF : (yF : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
    simp only [yF, cA, xA, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval,
      Finsupp.prod, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hxyF : x' yF = ∑ K ∈ F, x' (cA K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K := by
    simp only [yF, map_sum, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, u]
  set θ := max (1 / 2 : ℝ) (max (max c' 0) ε)
  have hθ : θ < 1 := max_lt (by norm_num) (max_lt (max_lt hc'1 one_pos) hε1)
  have hsplit : x' ⟨y, hy⟩ - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K = x' (⟨y, hy⟩ - yF) +
      ∑ K ∈ F, ((x' (cA K) - c K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K + c K * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K)) := by
    rw [map_sub, hxyF]
    simp only [Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine lt_of_le_of_lt ((Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)) hθ
  · refine (hx'.1 _).trans ?_
    show ‖y - (yF : P)‖ ≤ θ
    rw [hyF]
    exact hap.trans (le_max_left _ _)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
    refine (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (AffinoidPresentation.norm_mono_le_one u hu K)).trans ?_
      have h1 := hc' (cA K) (hc K).1
      have hcK : ‖c K‖ ≤ 1 := (hc K).2.trans hy1
      calc ‖x' (cA K) - c K‖ ≤ c' * ‖c K‖ := h1
        _ ≤ max c' 0 * ‖c K‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max c' 0 * 1 := mul_le_mul_of_nonneg_left hcK (le_max_right _ _)
        _ ≤ θ := by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [norm_mul]
      have hcK : ‖c K‖ ≤ 1 := (hc K).2.trans hy1
      refine (mul_le_of_le_one_left (norm_nonneg _) hcK).trans ?_
      exact (norm_monomial_sub_le hε0 hu hz1 hεz K).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end Desingularization.SemistableReduction.AnalyticFrames.RestrictedSeriesEvaluation
